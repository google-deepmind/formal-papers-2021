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

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Upper Bounds on Minimal Absent Word Changes under Right Extension

This module formalizes the upper bounds on minimal absent word (MAW) deletions and additions
when appending a character to the right of a sliding window, including the structural properties
and cardinality bounds for Types 1, 2, and 3 added MAWs and the Type 1/Type 2 collision bound,
from Akagi et al., *Combinatorics of minimal absent words for a sliding window*
(`arXiv:2105.08496`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08496.card_deletedMaws_eq_one`,
  `Papers.arxiv_2105_08496.card_sdiff_subword_succ_right`: appending one letter deletes
  exactly one MAW.
* `Papers.arxiv_2105_08496.replicate_of_mem_addedType1`,
  `Papers.arxiv_2105_08496.card_addedType1_le_one`: Type 1 added MAWs have the form `a^k` and
  number at most `1`.
* `Papers.arxiv_2105_08496.injOn_getLast_addedType2`,
  `Papers.arxiv_2105_08496.card_addedType2_le`,
  `Papers.arxiv_2105_08496.card_addedType2_subword_le`: Type 2 added MAWs have distinct last
  letters in `S` and number at most `σ_{i,j}`.
* `Papers.arxiv_2105_08496.addedType3EndPos`,
  `Papers.arxiv_2105_08496.injOn_addedType3EndPos`,
  `Papers.arxiv_2105_08496.card_addedType3_le`,
  `Papers.arxiv_2105_08496.card_addedType3_subword_le`: leftmost-prefix-occurrence injection
  on Type 3 added MAWs and upper bound `d - 1`.
* `Papers.arxiv_2105_08496.card_addedMaws_le`,
  `Papers.arxiv_2105_08496.card_symmDiff_append_le`,
  `Papers.arxiv_2105_08496.card_symmDiff_subword_succ_right_le`: total added bound
  `σ_{i,j} + d` and symmetric-difference bound `σ_{i,j} + d + 1`.
* `Papers.arxiv_2105_08496.windowAlphaCard_succ_right_eq_iff_mem`,
  `Papers.arxiv_2105_08496.card_addedType1_add_addedType2_le_of_mem`,
  `Papers.arxiv_2105_08496.card_symmDiff_append_le_succ_alpha`,
  `Papers.arxiv_2105_08496.card_symmDiff_subword_succ_right_le_next`,
  `Papers.arxiv_2105_08496.card_addedType3_le_sub_two_of_mem`,
  `Papers.arxiv_2105_08496.card_symmDiff_append_lt_succ_alpha_of_mem`: Type 1/Type 2 collision
  and `|ℳ₃| ≤ d - 2` refinement when `a ∈ S` (`σ_{i,j} = σ_{i,j+1}`), yielding `σ_{i,j+1} + d`
  and the strict inequality `< σ_{i,j+1} + d` whenever `d ≥ 2`.

## Source correspondence

Corresponds to `maw.tex` (§3.1):
* Lemma 1 (`maw.tex:21–24`):
  `card_deletedMaws_eq_one`, `card_sdiff_subword_succ_right`.
* Lemma 2 (`maw.tex:68–74`):
  `replicate_of_mem_addedType1`, `card_addedType1_le_one`,
  `replicate_of_mem_addedType1_subword`, `card_addedType1_subword_le_one`.
* Lemma 3 (`maw.tex:76–80`):
  `getLast_mem_of_mem_addedType2`, `dropLast_suffix_append_of_mem_addedType2`,
  `injOn_getLast_addedType2`, `card_addedType2_le`, `card_addedType2_subword_le`.
* Lemma 4 (`maw.tex:90–95`):
  `addedType3_nil`, `card_addedType3_eq_zero_of_nil`, `drop_one_suffix_append_of_mem_addedType3`,
  `getLast?_eq_some_of_mem_addedType3`, `addedType3EndPos`, `addedType3EndPos_def`,
  `addedType3EndPos_lt`, `dropLast_suffix_take_addedType3EndPos`,
  `not_dropLast_suffix_take_of_lt_addedType3EndPos`, `injOn_addedType3EndPos`,
  `card_addedType3_le`, `card_addedType3_subword_le`.
* Lemma 5 (`maw.tex:137–141`):
  `card_addedMaws_le`, `card_sdiff_subword_succ_right_inc`.
* Theorem 1 (`maw.tex:152–158`, upper bound):
  `card_symmDiff_append_le`, `card_symmDiff_subword_succ_right_le` (tightness proved in
  `Papers.arxiv_2105_08496.ExtensionTightness`).
* Lemma 6 (`maw.tex:216–219`):
  `windowAlphaCard_succ_right_eq_iff_mem`, `card_addedType1_add_addedType2_le_of_mem`,
  `card_addedType1_add_addedType2_subword_le` (generalized from `d ≥ 3` to all `d ≥ 1`).
* Corollary 1 (`maw.tex:265–269`):
  `card_symmDiff_append_le_succ_alpha`, `card_symmDiff_subword_succ_right_le_next`, together
  with the strict `a ∈ S`, `d ≥ 2` refinement `card_symmDiff_append_lt_succ_alpha_of_mem` and
  `card_symmDiff_subword_succ_right_lt_next_of_mem`.
-/

public section

namespace Papers.arxiv_2105_08496

open scoped symmDiff

section SuffixHelpers

private theorem suffix_append_singleton_of_infix_of_not_infix {α : Type*}
    {u S : List α} {a : α} (hin : u <:+: S ++ [a]) (hout : ¬ u <:+: S) :
    u <:+ S ++ [a] := by
  obtain ⟨l, r, hlr⟩ := hin
  cases r using List.reverseRecOn with
  | nil => exact ⟨l, by simpa using hlr⟩
  | append_singleton r' b =>
    exfalso
    apply hout
    have h1 : (l ++ u ++ r') ++ [b] = S ++ [a] := by simpa [List.append_assoc] using hlr
    exact ⟨l, r', List.append_inj_left' h1 rfl⟩

private theorem suffix_of_suffix_of_length_le {α : Type*} {u₁ u₂ L : List α}
    (h₁ : u₁ <:+ L) (h₂ : u₂ <:+ L) (hlen : u₁.length ≤ u₂.length) : u₁ <:+ u₂ := by
  have h1le : u₁.length ≤ L.length := h₁.length_le
  have h2le : u₂.length ≤ L.length := h₂.length_le
  rw [List.suffix_iff_eq_drop] at h₁ h₂ ⊢
  conv_lhs => rw [h₁]
  conv_rhs => rw [h₂, List.length_drop, List.drop_drop]
  congr 1
  omega

private theorem eq_of_suffix_of_length_eq {α : Type*} {u₁ u₂ L : List α}
    (h₁ : u₁ <:+ L) (h₂ : u₂ <:+ L) (hlen : u₁.length = u₂.length) : u₁ = u₂ := by
  rw [List.suffix_iff_eq_drop] at h₁ h₂
  rw [h₁, h₂, hlen]

private theorem dropLast_suffix_and_getLast_of_suffix_append {α : Type*}
    {u S : List α} {a : α} (hne : u ≠ []) (huf : u <:+ S ++ [a]) :
    u.dropLast <:+ S ∧ u.getLast hne = a := by
  obtain ⟨l, hl⟩ := huf
  cases u using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton u' b =>
    have h1 : (l ++ u') ++ [b] = S ++ [a] := by simpa [List.append_assoc] using hl
    rw [List.dropLast_concat, List.getLast_append_singleton]
    exact ⟨⟨l, List.append_inj_left' h1 rfl⟩, by simpa using List.append_inj_right' h1 rfl⟩

private theorem list_replicate_of_cons_dropLast_eq {α : Type*} :
    ∀ (xs : List α) (x : α), xs ≠ [] → x :: xs.dropLast = xs → xs = List.replicate xs.length x
  | [], _, hne, _ => (hne rfl).elim
  | [y], x, _, heq => by
    simp only [List.dropLast_singleton] at heq
    obtain rfl : x = y := by simpa using heq
    simp
  | y :: z :: zs, x, _, heq => by
    have hne' : z :: zs ≠ [] := List.cons_ne_nil z zs
    rw [List.dropLast_cons_of_ne_nil hne'] at heq
    obtain rfl : x = y := (List.cons.inj heq).1
    have ih := list_replicate_of_cons_dropLast_eq (z :: zs) x hne' (List.cons.inj heq).2
    conv_lhs => rw [ih]
    simp [List.replicate_succ]

private theorem length_eq_of_suffix_of_minimalAbsentWord {α : Type*} {w₁ w₂ L : List α}
    (hw₁ : ¬ w₁ <:+: L) (hw₂ : w₂.IsMinimalAbsentWord L) (hsuf : w₁ <:+ w₂) :
    w₁.length = w₂.length := by
  by_contra hne
  have hlt : w₁.length < w₂.length := Nat.lt_of_le_of_ne hsuf.length_le hne
  exact hw₁ (hw₂.infix_of_proper_infix hsuf.isInfix fun h ↦ by simp [h] at hlt)

private theorem eq_of_dropLast_suffix_of_getLast_eq {α : Type*} {S : List α} {a : α}
    {L u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (hmu : u.IsMinimalAbsentWord (S ++ [a])) (hmv : v.IsMinimalAbsentWord (S ++ [a]))
    (hudl : u.dropLast <:+ L) (hvdl : v.dropLast <:+ L)
    (hlast : u.getLast hu = v.getLast hv) : u = v := by
  have step : ∀ p q : List α, (hp : p ≠ []) → (hq : q ≠ []) →
      p.IsMinimalAbsentWord (S ++ [a]) → q.IsMinimalAbsentWord (S ++ [a]) →
      p.dropLast <:+ L → q.dropLast <:+ L →
      p.getLast hp = q.getLast hq → p.length ≤ q.length → p = q := by
    intro p q hp hq hmp hmq hpdl hqdl hpq hlen
    have hdl_suf : p.dropLast <:+ q.dropLast :=
      suffix_of_suffix_of_length_le hpdl hqdl (by simp only [List.length_dropLast]; omega)
    have hpsuf : p <:+ q := by
      rw [← List.dropLast_append_getLast hp, ← List.dropLast_append_getLast hq, hpq]
      obtain ⟨l, hl⟩ := hdl_suf
      exact ⟨l, by rw [← List.append_assoc, hl]⟩
    exact eq_of_suffix_of_length_eq hpsuf (List.suffix_refl q)
      (length_eq_of_suffix_of_minimalAbsentWord hmp.not_infix hmq hpsuf)
  rcases le_total u.length v.length with h | h
  · exact step u v hu hv hmu hmv hudl hvdl hlast h
  · exact (step v u hv hu hmv hmu hvdl hudl hlast.symm h).symm

end SuffixHelpers

section AlphaCard

variable {α : Type*} [DecidableEq α]

/-- For `1 ≤ i ≤ j < T.length`, `windowAlphaCard T i j = windowAlphaCard T i (j + 1)` if and only
if the newly appended character `T[j]` already occurs in `subword T i j`. -/
theorem windowAlphaCard_succ_right_eq_iff_mem (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length) :
    windowAlphaCard T i j = windowAlphaCard T i (j + 1) ↔ T[j] ∈ subword T i j := by
  rw [windowAlphaCard_def, windowAlphaCard_def, subword_succ_right hi hij hj]
  have hfin : (subword T i j ++ [T[j]]).toFinset = insert T[j] (subword T i j).toFinset := by
    ext x; simp [List.mem_toFinset]
  rw [hfin]
  by_cases hmem : T[j] ∈ subword T i j
  · simp [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hmem), hmem]
  · rw [Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using hmem)]
    exact ⟨fun h ↦ by omega, fun h ↦ (hmem h).elim⟩

end AlphaCard

section ExtensionUpperBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Deleted MAWs upon right extension -/

private theorem suffix_append_of_mem_deletedMaws {w S : List α} {a : α}
    (hw : w ∈ deletedMaws S a) : w <:+ S ++ [a] := by
  rw [mem_deletedMaws] at hw
  have hin : w <:+: S ++ [a] := by
    by_contra hnotin
    apply hw.2
    rw [List.isMinimalAbsentWord_iff_drop_dropLast]
    have hS : S <:+: S ++ [a] := (List.prefix_append S [a]).isInfix
    have hparts := (List.isMinimalAbsentWord_iff_drop_dropLast.mp hw.1).2
    exact ⟨hnotin, hparts.1.trans hS, hparts.2.trans hS⟩
  exact suffix_append_singleton_of_infix_of_not_infix hin hw.1.not_infix

/-- Appending a single character `a` to any finite word `S` deletes exactly one minimal absent
word. -/
theorem card_deletedMaws_eq_one (S : List α) (a : α) :
    (deletedMaws S a).card = 1 := by
  classical
  let suf := fun k : ℕ ↦ (S ++ [a]).drop ((S ++ [a]).length - k)
  have hex : ∃ k : ℕ, ¬ suf k <:+: S := ⟨(S ++ [a]).length, fun hin ↦ by
    have := hin.length_le; simp [suf] at this⟩
  let k₀ := Nat.find hex
  have hk₀_absent : ¬ suf k₀ <:+: S := Nat.find_spec hex
  have hk₀_le : k₀ ≤ (S ++ [a]).length := Nat.find_min' hex fun hin ↦ by
    have := hin.length_le; simp [suf] at this
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra hzero
    have hk0 : k₀ = 0 := by omega
    apply hk₀_absent
    simp [suf, hk0]
  let w := suf k₀
  have hw_suf : w <:+ S ++ [a] := List.drop_suffix _ _
  have hw_len : w.length = k₀ := by simp only [w, suf, List.length_drop]; omega
  have hw_ne : w ≠ [] := fun h ↦ by simp [h] at hw_len; omega
  have hw_drop_in : w.drop 1 <:+: S := by
    by_contra hdrop
    apply Nat.find_min hex (by omega : k₀ - 1 < k₀)
    have hdrop_eq : suf (k₀ - 1) = w.drop 1 := by simp only [w, suf, List.drop_drop]; congr 1; omega
    rwa [hdrop_eq]
  have hw_dl_in : w.dropLast <:+: S :=
    (dropLast_suffix_and_getLast_of_suffix_append hw_ne hw_suf).1.isInfix
  have hw_maw_S : w.IsMinimalAbsentWord S :=
    List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨hk₀_absent, hw_drop_in, hw_dl_in⟩
  have hw_mem : w ∈ deletedMaws S a :=
    mem_deletedMaws.mpr ⟨hw_maw_S, fun hmaw ↦ hmaw.not_infix hw_suf.isInfix⟩
  refine Finset.card_eq_one.mpr ⟨w, Finset.eq_singleton_iff_unique_mem.mpr ⟨hw_mem, ?_⟩⟩
  intro u hu
  have hu_suf : u <:+ S ++ [a] := suffix_append_of_mem_deletedMaws hu
  have hu_maw : u.IsMinimalAbsentWord S := (mem_deletedMaws.mp hu).1
  have hlen_eq : u.length = w.length := by
    rcases le_total w.length u.length with h | h
    · exact (length_eq_of_suffix_of_minimalAbsentWord hk₀_absent hu_maw
        (suffix_of_suffix_of_length_le hw_suf hu_suf h)).symm
    · exact length_eq_of_suffix_of_minimalAbsentWord hu_maw.not_infix hw_maw_S
        (suffix_of_suffix_of_length_le hu_suf hw_suf h)
  exact eq_of_suffix_of_length_eq hu_suf hw_suf hlen_eq

/-- Right-extending a `1`-based slice `T[i..j]` to `T[i..j+1]` deletes exactly one minimal
absent word. -/
theorem card_sdiff_subword_succ_right (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length) :
    ((subword T i j).minimalAbsentWords \ (subword T i (j + 1)).minimalAbsentWords).card = 1 := by
  rw [subword_succ_right hi hij hj, ← deletedMaws_def]
  exact card_deletedMaws_eq_one (subword T i j) T[j]

/-! ### Type 1 added MAWs -/

/-- Every Type 1 added minimal absent word for `S ++ [a]` has the form `List.replicate k a` for
some `k ≥ 2`. -/
theorem replicate_of_mem_addedType1 {S : List α} {a : α} {w : List α}
    (hw : w ∈ addedType1 S a) : ∃ k ≥ 2, w = List.replicate k a := by
  have hw_len : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType1.mp hw).1
  rw [mem_addedType1, mem_addedMaws] at hw
  have hparts := (List.isMinimalAbsentWord_iff_drop_dropLast.mp hw.1.1).2
  have hdrop_suf : w.drop 1 <:+ S ++ [a] :=
    suffix_append_singleton_of_infix_of_not_infix hparts.1 hw.2.1
  have hdl_suf : w.dropLast <:+ S ++ [a] :=
    suffix_append_singleton_of_infix_of_not_infix hparts.2 hw.2.2
  have hdrop_dl : w.drop 1 = w.dropLast :=
    eq_of_suffix_of_length_eq hdrop_suf hdl_suf (by simp)
  cases w with
  | nil => simp at hw_len
  | cons x xs =>
    have hxs_ne : xs ≠ [] := fun h ↦ by simp [h] at hw_len
    have hdl_cons : (x :: xs).dropLast = x :: xs.dropLast := List.dropLast_cons_of_ne_nil hxs_ne
    have hdrop_cons : (x :: xs).drop 1 = xs := rfl
    rw [hdrop_cons, hdl_cons] at hdrop_dl
    have hxs_rep := list_replicate_of_cons_dropLast_eq xs x hxs_ne hdrop_dl.symm
    have hxs_suf : xs <:+ S ++ [a] := by simpa [hdrop_cons] using hdrop_suf
    have hlast_eq : xs.getLast hxs_ne = a :=
      (dropLast_suffix_and_getLast_of_suffix_append hxs_ne hxs_suf).2
    have hmem : a ∈ List.replicate xs.length x := by
      simpa [hlast_eq, ← hxs_rep] using List.getLast_mem hxs_ne
    have hx_eq_a : x = a := (List.eq_of_mem_replicate hmem).symm
    refine ⟨xs.length + 1, by simp only [List.length_cons] at hw_len; omega, ?_⟩
    simpa [hx_eq_a, List.replicate_succ] using congrArg (x :: ·) hxs_rep

/-- There is at most one Type 1 added minimal absent word upon appending a character `a` to
`S`. -/
theorem card_addedType1_le_one (S : List α) (a : α) :
    (addedType1 S a).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  obtain ⟨k₁, _, rfl⟩ := replicate_of_mem_addedType1 hw₁
  obtain ⟨k₂, _, rfl⟩ := replicate_of_mem_addedType1 hw₂
  have hmaw₁ : (List.replicate k₁ a).IsMinimalAbsentWord (S ++ [a]) :=
    (mem_addedMaws.mp (mem_addedType1.mp hw₁).1).1
  have hmaw₂ : (List.replicate k₂ a).IsMinimalAbsentWord (S ++ [a]) :=
    (mem_addedMaws.mp (mem_addedType1.mp hw₂).1).1
  have hnot : ∀ m n : ℕ, (List.replicate m a).IsMinimalAbsentWord (S ++ [a]) →
      (List.replicate n a).IsMinimalAbsentWord (S ++ [a]) → ¬ m < n := by
    intro m n hm hn hmn
    have hinf : List.replicate m a <:+: List.replicate n a :=
      ⟨[], List.replicate (n - m) a,
        by simp only [List.nil_append, ← List.replicate_add]; congr 1; omega⟩
    exact hm.not_infix (hn.infix_of_proper_infix hinf fun h ↦ by
      have := congrArg List.length h; simp at this; omega)
  have h12 := hnot k₁ k₂ hmaw₁ hmaw₂
  have h21 := hnot k₂ k₁ hmaw₂ hmaw₁
  congr 1
  omega

/-- Slice version: every Type 1 added MAW upon extending `T[i..j]` by `T[j]` has the form
`List.replicate k T[j]` for some `k ≥ 2`. -/
theorem replicate_of_mem_addedType1_subword (T : List α) {i j : ℕ}
    (_hi : 1 ≤ i) (_hij : i ≤ j) (_hj : j < T.length) {w : List α}
    (hw : w ∈ addedType1 (subword T i j) T[j]) :
    ∃ k ≥ 2, w = List.replicate k T[j] :=
  replicate_of_mem_addedType1 hw

/-- Slice version: there is at most one Type 1 added MAW upon right-extending `T[i..j]`. -/
theorem card_addedType1_subword_le_one (T : List α) {i j : ℕ}
    (_hi : 1 ≤ i) (_hij : i ≤ j) (_hj : j < T.length) :
    (addedType1 (subword T i j) T[j]).card ≤ 1 :=
  card_addedType1_le_one (subword T i j) T[j]

/-! ### Type 2 added MAWs -/

/-- For every `w ∈ addedType2 S a`, `w.dropLast` is a suffix of `S ++ [a]`. -/
theorem dropLast_suffix_append_of_mem_addedType2 {w S : List α} {a : α}
    (hw : w ∈ addedType2 S a) : w.dropLast <:+ S ++ [a] := by
  have h := mem_addedType2.mp hw
  have hmaw := (mem_addedMaws.mp h.1).1
  exact suffix_append_singleton_of_infix_of_not_infix
    (List.isMinimalAbsentWord_iff_drop_dropLast.mp hmaw).2.2 h.2.2

/-- The last character of every `w ∈ addedType2 S a` occurs in `S`. -/
theorem getLast_mem_of_mem_addedType2 {w S : List α} {a : α}
    (hw : w ∈ addedType2 S a) : (w.getLast?).getD a ∈ S := by
  have hlen : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType2.mp hw).1
  have hne : w ≠ [] := fun h ↦ by simp [h] at hlen
  have hdrop_ne : w.drop 1 ≠ [] := fun h ↦ by have := congrArg List.length h; simp at this; omega
  rw [List.getLast?_eq_some_getLast hne, Option.getD_some, ← List.getLast_drop hdrop_ne]
  exact (mem_addedType2.mp hw).2.1.subset (List.getLast_mem hdrop_ne)

/-- Distinct Type 2 added minimal absent words in `addedType2 S a` have distinct last characters.
-/
theorem injOn_getLast_addedType2 (S : List α) (a : α) :
    Set.InjOn (fun w : List α ↦ (w.getLast?).getD a) (addedType2 S a) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h₁ := mem_addedType2.mp hw₁
  have h₂ := mem_addedType2.mp hw₂
  have hlen₁ : 2 ≤ w₁.length := two_le_length_of_mem_addedMaws h₁.1
  have hlen₂ : 2 ≤ w₂.length := two_le_length_of_mem_addedMaws h₂.1
  have hne₁ : w₁ ≠ [] := fun h ↦ by simp [h] at hlen₁
  have hne₂ : w₂ ≠ [] := fun h ↦ by simp [h] at hlen₂
  have hlast_eq : w₁.getLast hne₁ = w₂.getLast hne₂ := by
    simpa [List.getLast?_eq_some_getLast hne₁, List.getLast?_eq_some_getLast hne₂] using heq
  have hmaw₁ := (mem_addedMaws.mp h₁.1).1
  have hmaw₂ := (mem_addedMaws.mp h₂.1).1
  exact eq_of_dropLast_suffix_of_getLast_eq hne₁ hne₂ hmaw₁ hmaw₂
    (dropLast_suffix_append_of_mem_addedType2 hw₁)
    (dropLast_suffix_append_of_mem_addedType2 hw₂) hlast_eq

/-- The number of Type 2 added minimal absent words upon appending `a` to `S` is at most the
number of distinct letters occurring in `S`. -/
theorem card_addedType2_le (S : List α) (a : α) :
    (addedType2 S a).card ≤ S.toFinset.card := by
  refine Finset.card_le_card_of_injOn (fun w : List α ↦ (w.getLast?).getD a) ?_
    (injOn_getLast_addedType2 S a)
  intro w hw
  rw [Finset.mem_coe, List.mem_toFinset]
  exact getLast_mem_of_mem_addedType2 hw

/-- Slice version: the number of Type 2 added MAWs upon right-extending `T[i..j]` is at most
`windowAlphaCard T i j`. -/
theorem card_addedType2_subword_le (T : List α) {i j : ℕ}
    (_hi : 1 ≤ i) (_hij : i ≤ j) (_hj : j < T.length) :
    (addedType2 (subword T i j) T[j]).card ≤ windowAlphaCard T i j := by
  rw [windowAlphaCard_def]
  exact card_addedType2_le (subword T i j) T[j]

/-! ### Type 3 added MAWs -/

/-- No Type 3 added minimal absent word exists when appending to the empty word. -/
@[simp]
theorem addedType3_nil (a : α) : addedType3 ([] : List α) a = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have hlen : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
  have hdl_len := (mem_addedType3.mp hw).2.2.length_le
  simp only [List.length_dropLast, List.length_nil] at hdl_len
  omega

/-- When `S` is empty, there are zero Type 3 added minimal absent words. -/
theorem card_addedType3_eq_zero_of_nil {S : List α} (a : α) (hS : S = []) :
    (addedType3 S a).card = 0 := by
  rw [hS, addedType3_nil, Finset.card_empty]

/-- For every `w ∈ addedType3 S a`, `w.drop 1` is a suffix of `S ++ [a]`. -/
theorem drop_one_suffix_append_of_mem_addedType3 {S : List α} {a : α} {w : List α}
    (hw : w ∈ addedType3 S a) : w.drop 1 <:+ S ++ [a] := by
  have h := mem_addedType3.mp hw
  have hmaw := (mem_addedMaws.mp h.1).1
  exact suffix_append_singleton_of_infix_of_not_infix
    (List.isMinimalAbsentWord_iff_drop_dropLast.mp hmaw).2.1 h.2.1

/-- Every `w ∈ addedType3 S a` ends with the newly appended character `a`. -/
theorem getLast?_eq_some_of_mem_addedType3 {S : List α} {a : α} {w : List α}
    (hw : w ∈ addedType3 S a) : w.getLast? = some a := by
  have hlen : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
  have hne : w ≠ [] := fun h ↦ by simp [h] at hlen
  have hdrop_ne : w.drop 1 ≠ [] := fun h ↦ by have := congrArg List.length h; simp at this; omega
  have hlast_eq : w.getLast hne = a := by
    rw [← List.getLast_drop hdrop_ne]
    exact (dropLast_suffix_and_getLast_of_suffix_append hdrop_ne
      (drop_one_suffix_append_of_mem_addedType3 hw)).2
  rw [List.getLast?_eq_some_getLast hne, hlast_eq]

private theorem exists_dropLast_suffix_take_of_mem_addedType3 {S : List α} {a : α} {w : List α}
    (hw : w ∈ addedType3 S a) :
    ∃ p < S.length - 1, w.dropLast <:+ S.take (p + 1) := by
  have hlen : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
  have hne : w ≠ [] := fun h ↦ by simp [h] at hlen
  have hlast_some := getLast?_eq_some_of_mem_addedType3 hw
  rw [List.getLast?_eq_some_getLast hne] at hlast_some
  have hlast_eq : w.getLast hne = a := Option.some.inj hlast_some
  rw [mem_addedType3, mem_addedMaws] at hw
  have hw_eq : w = w.dropLast ++ [a] :=
    (List.dropLast_append_getLast hne).symm.trans (by rw [hlast_eq])
  have hdl_not_suf : ¬ w.dropLast <:+ S := fun ⟨l, hl⟩ ↦ hw.1.1.not_infix
    (by rw [hw_eq]; exact ⟨l, [], by simp [← List.append_assoc, hl]⟩)
  obtain ⟨l, r, hlr⟩ := hw.2.2
  have hr_ne : r ≠ [] := fun hnil ↦ hdl_not_suf ⟨l, by simpa [hnil] using hlr⟩
  have hdl_pos : 1 ≤ w.dropLast.length := by simp; omega
  have hr_pos : 1 ≤ r.length := List.length_pos_of_ne_nil hr_ne
  have hm_lt : (l ++ w.dropLast).length < S.length := by
    have := congrArg List.length hlr; simp at this ⊢; omega
  let p := (l ++ w.dropLast).length - 1
  have hp_eq : p + 1 = (l ++ w.dropLast).length := by simp [p]; omega
  have htake : S.take (p + 1) = l ++ w.dropLast := by rw [hp_eq, ← hlr]; exact List.take_left' rfl
  refine ⟨p, by omega, ?_⟩
  rw [htake]; exact List.suffix_append l w.dropLast

omit [Fintype α] in
/-- `0`-based ending position `p < S.length - 1` of the leftmost occurrence of `w.dropLast` in
`S` (`0` when no such occurrence exists). -/
def addedType3EndPos (S w : List α) : ℕ :=
  if h : ∃ p < S.length - 1, w.dropLast <:+ S.take (p + 1) then Nat.find h else 0

omit [Fintype α] in
/-- Definitional unfolding of `addedType3EndPos`. -/
theorem addedType3EndPos_def (S w : List α) :
    addedType3EndPos S w =
      if h : ∃ p < S.length - 1, w.dropLast <:+ S.take (p + 1) then Nat.find h else 0 := by
  rw [addedType3EndPos]

/-- For every `w ∈ addedType3 S a`, `addedType3EndPos S w < S.length - 1`. -/
theorem addedType3EndPos_lt {S : List α} {a : α} {w : List α} (hw : w ∈ addedType3 S a) :
    addedType3EndPos S w < S.length - 1 := by
  have hex := exists_dropLast_suffix_take_of_mem_addedType3 hw
  simp only [addedType3EndPos_def, hex, ↓reduceDIte]
  exact (Nat.find_spec hex).1

/-- For every `w ∈ addedType3 S a`, `w.dropLast` is a suffix of
`S.take (addedType3EndPos S w + 1)`. -/
theorem dropLast_suffix_take_addedType3EndPos {S : List α} {a : α} {w : List α}
    (hw : w ∈ addedType3 S a) :
    w.dropLast <:+ S.take (addedType3EndPos S w + 1) := by
  have hex := exists_dropLast_suffix_take_of_mem_addedType3 hw
  simp only [addedType3EndPos_def, hex, ↓reduceDIte]
  exact (Nat.find_spec hex).2

/-- Minimality of `addedType3EndPos S w`: no earlier prefix `S.take (q + 1)` with
`q < addedType3EndPos S w` has `w.dropLast` as a suffix. -/
theorem not_dropLast_suffix_take_of_lt_addedType3EndPos {S : List α} {a : α} {w : List α}
    (hw : w ∈ addedType3 S a) {q : ℕ} (hq : q < addedType3EndPos S w) :
    ¬ w.dropLast <:+ S.take (q + 1) := by
  have hex := exists_dropLast_suffix_take_of_mem_addedType3 hw
  simp only [addedType3EndPos_def, hex, ↓reduceDIte] at hq
  have hlt_len : q < S.length - 1 := hq.trans (Nat.find_spec hex).1
  intro hsuf
  exact Nat.find_min hex hq ⟨hlt_len, hsuf⟩

/-- The leftmost ending-position map `addedType3EndPos S` is injective on `addedType3 S a`. -/
theorem injOn_addedType3EndPos (S : List α) (a : α) :
    Set.InjOn (addedType3EndPos S) (addedType3 S a) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hdl₁ := dropLast_suffix_take_addedType3EndPos hw₁
  have hdl₂ := heq ▸ dropLast_suffix_take_addedType3EndPos hw₂
  have hlen₁ : 2 ≤ w₁.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw₁).1
  have hlen₂ : 2 ≤ w₂.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw₂).1
  have hne₁ : w₁ ≠ [] := fun h ↦ by simp [h] at hlen₁
  have hne₂ : w₂ ≠ [] := fun h ↦ by simp [h] at hlen₂
  have hlast : w₁.getLast hne₁ = w₂.getLast hne₂ := by
    have hg₁ : some (w₁.getLast hne₁) = some a := by
      rw [← List.getLast?_eq_some_getLast hne₁, getLast?_eq_some_of_mem_addedType3 hw₁]
    have hg₂ : some (w₂.getLast hne₂) = some a := by
      rw [← List.getLast?_eq_some_getLast hne₂, getLast?_eq_some_of_mem_addedType3 hw₂]
    exact (Option.some.inj hg₁).trans (Option.some.inj hg₂).symm
  exact eq_of_dropLast_suffix_of_getLast_eq hne₁ hne₂
    (mem_addedMaws.mp (mem_addedType3.mp hw₁).1).1
    (mem_addedMaws.mp (mem_addedType3.mp hw₂).1).1
    hdl₁ hdl₂ hlast

/-- For any nonempty word `S`, the number of Type 3 added minimal absent words upon appending `a`
to `S` is at most `S.length - 1`. -/
theorem card_addedType3_le (S : List α) (a : α) (_hS : 1 ≤ S.length) :
    (addedType3 S a).card ≤ S.length - 1 := by
  have hmaps : Set.MapsTo (addedType3EndPos S) (addedType3 S a) (Finset.range (S.length - 1)) :=
    fun _ hw ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (addedType3EndPos_lt hw))
  simpa [Finset.card_range] using
    Finset.card_le_card_of_injOn (addedType3EndPos S) hmaps (injOn_addedType3EndPos S a)

/-- Slice version: the number of Type 3 added MAWs upon right-extending `T[i..j]` is at most
`(j - i + 1) - 1`. -/
theorem card_addedType3_subword_le (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length) :
    (addedType3 (subword T i j) T[j]).card ≤ (j - i + 1) - 1 := by
  have hlen : (subword T i j).length = j - i + 1 := length_subword hi hij hj.le
  rw [← hlen]
  exact card_addedType3_le (subword T i j) T[j] (by omega)

/-! ### Total added and symmetric-difference bounds under right extension -/

/-- Appending a character `a` to any nonempty word `S` adds at most `S.toFinset.card + S.length`
minimal absent words. -/
theorem card_addedMaws_le (S : List α) (a : α) (hS : 1 ≤ S.length) :
    (addedMaws S a).card ≤ S.toFinset.card + S.length := by
  rw [card_addedMaws_eq_sum]
  have h1 := card_addedType1_le_one S a
  have h2 := card_addedType2_le S a
  have h3 := card_addedType3_le S a hS
  omega

/-- Slice version: extending `T[i..j]` to `T[i..j+1]` adds at most `windowAlphaCard T i j + d`
minimal absent words, where `d = j - i + 1`. -/
theorem card_sdiff_subword_succ_right_inc (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length) :
    ((subword T i (j + 1)).minimalAbsentWords \ (subword T i j).minimalAbsentWords).card ≤
      windowAlphaCard T i j + (j - i + 1) := by
  rw [subword_succ_right hi hij hj, ← addedMaws_def, windowAlphaCard_def]
  have hlen : (subword T i j).length = j - i + 1 := length_subword hi hij hj.le
  rw [← hlen]
  exact card_addedMaws_le (subword T i j) T[j] (by omega)

/-- For any nonempty word `S` and any letter `a`, the symmetric difference between
`S.minimalAbsentWords` and `(S ++ [a]).minimalAbsentWords` has cardinality at most
`S.toFinset.card + S.length + 1`. -/
theorem card_symmDiff_append_le (S : List α) (a : α) (hS : 1 ≤ S.length) :
    (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card ≤
      S.toFinset.card + S.length + 1 := by
  rw [card_symmDiff_append_eq, card_deletedMaws_eq_one]
  have hinc := card_addedMaws_le S a hS
  omega

/-- Slice version: for `1 ≤ i ≤ j < T.length`, the MAW symmetric difference between `T[i..j]`
and `T[i..j+1]` has size at most `windowAlphaCard T i j + (j - i + 1) + 1`. -/
theorem card_symmDiff_subword_succ_right_le (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length) :
    ((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords).card ≤
      windowAlphaCard T i j + (j - i + 1) + 1 := by
  rw [subword_succ_right hi hij hj, windowAlphaCard_def]
  have hlen : (subword T i j).length = j - i + 1 := length_subword hi hij hj.le
  rw [← hlen]
  exact card_symmDiff_append_le (subword T i j) T[j] (by omega)

/-! ### Collision between Type 1 and Type 2 added MAWs when the appended character already occurs -/

/-- Whenever the appended character `a` already occurs in `S`, Type 1 and Type 2 added MAWs
cannot simultaneously saturate `1` and `S.toFinset.card`: their sum is at most
`S.toFinset.card`. -/
theorem card_addedType1_add_addedType2_le_of_mem {S : List α} {a : α} (ha : a ∈ S) :
    (addedType1 S a).card + (addedType2 S a).card ≤ S.toFinset.card := by
  by_cases h1 : (addedType1 S a).Nonempty
  · obtain ⟨w₁, hw₁⟩ := h1
    obtain ⟨k, hk, hw₁_eq⟩ := replicate_of_mem_addedType1 hw₁
    have hw₁_maw : w₁.IsMinimalAbsentWord (S ++ [a]) :=
      (mem_addedMaws.mp (mem_addedType1.mp hw₁).1).1
    have hw₁_drop_not : ¬ w₁.drop 1 <:+: S := (mem_addedType1.mp hw₁).2.1
    have hw₁_drop_suf : List.replicate (k - 1) a <:+ S ++ [a] := by
      have hin := (List.isMinimalAbsentWord_iff_drop_dropLast.mp hw₁_maw).2.1
      have hdrop_eq : w₁.drop 1 = List.replicate (k - 1) a := by rw [hw₁_eq, List.drop_replicate]
      rw [hdrop_eq] at hin hw₁_drop_not
      exact suffix_append_singleton_of_infix_of_not_infix hin hw₁_drop_not
    have hnot_last_a : ∀ w₂ ∈ addedType2 S a, (w₂.getLast?).getD a ≠ a := by
      intro w₂ hw₂ hlast
      have hlen₂ : 2 ≤ w₂.length := two_le_length_of_mem_addedMaws (mem_addedType2.mp hw₂).1
      have hne₂ : w₂ ≠ [] := fun h ↦ by simp [h] at hlen₂
      have hw₂_last : w₂.getLast hne₂ = a := by
        simpa [List.getLast?_eq_some_getLast hne₂] using hlast
      have hw₂_eq : w₂ = w₂.dropLast ++ [a] :=
        (List.dropLast_append_getLast hne₂).symm.trans (by rw [hw₂_last])
      have hw₂_maw : w₂.IsMinimalAbsentWord (S ++ [a]) :=
        (mem_addedMaws.mp (mem_addedType2.mp hw₂).1).1
      have hw₂_dl_suf : w₂.dropLast <:+ S ++ [a] := dropLast_suffix_append_of_mem_addedType2 hw₂
      by_cases hcmp : k - 1 ≤ w₂.dropLast.length
      · have hw₁_ne : w₁ ≠ [] := hw₁_maw.ne_nil
        let x := w₁.getLast hw₁_ne
        have hmem₁ : x ∈ w₁ := List.getLast_mem hw₁_ne
        rw [hw₁_eq] at hmem₁
        have hw₁_last : w₁.getLast hw₁_ne = a := List.eq_of_mem_replicate hmem₁
        have hdl₁_suf : w₁.dropLast <:+ S ++ [a] := by
          have hdl_eq : w₁.dropLast = List.replicate (k - 1) a := by
            rw [hw₁_eq, List.dropLast_replicate]
          rwa [hdl_eq]
        have hw_eq := eq_of_dropLast_suffix_of_getLast_eq hw₁_ne hne₂ hw₁_maw hw₂_maw hdl₁_suf
          hw₂_dl_suf (hw₁_last.trans hw₂_last.symm)
        exact Finset.disjoint_left.mp (disjoint_addedType1_addedType2 S a) hw₁ (hw_eq ▸ hw₂)
      · have hlt : w₂.dropLast.length < k - 1 := by omega
        have hsuf_dl : w₂.dropLast <:+ List.replicate (k - 1) a :=
          suffix_of_suffix_of_length_le hw₂_dl_suf hw₁_drop_suf (by simpa using hlt.le)
        have hdl_rep : w₂.dropLast = List.replicate w₂.dropLast.length a :=
          List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ List.eq_of_mem_replicate (hsuf_dl.subset hb)⟩
        have hw₂_rep : w₂ = List.replicate (w₂.dropLast.length + 1) a := by
          conv_lhs => rw [hw₂_eq, hdl_rep]
          rw [← List.replicate_one, ← List.replicate_add]
        have hw₂_in_rep : w₂ <:+ List.replicate (k - 1) a := by
          rw [hw₂_rep]
          exact ⟨List.replicate ((k - 1) - (w₂.dropLast.length + 1)) a, by
            rw [← List.replicate_add]; congr 1; omega⟩
        exact hw₂_maw.not_infix (hw₂_in_rep.trans hw₁_drop_suf).isInfix
    have hmaps : Set.MapsTo (fun w : List α ↦ (w.getLast?).getD a)
        (addedType2 S a) (S.toFinset.erase a) := fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨hnot_last_a w hw, List.mem_toFinset.mpr (getLast_mem_of_mem_addedType2 hw)⟩)
    have h2 : (addedType2 S a).card ≤ (S.toFinset.erase a).card :=
      Finset.card_le_card_of_injOn _ hmaps (injOn_getLast_addedType2 S a)
    have herase : (S.toFinset.erase a).card = S.toFinset.card - 1 :=
      Finset.card_erase_of_mem (List.mem_toFinset.mpr ha)
    have hcard_pos : 1 ≤ S.toFinset.card := Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr ha⟩
    have h1_le := card_addedType1_le_one S a
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h1
    rw [h1, Finset.card_empty, zero_add]
    exact card_addedType2_le S a

/-- Slice version of the Type 1/Type 2 collision: whenever `1 ≤ i ≤ j < T.length` and
`windowAlphaCard T i j = windowAlphaCard T i (j + 1)`, the combined number of Type 1 and Type 2
added MAWs is at most `windowAlphaCard T i j` (holding for all window lengths `d ≥ 1`, and in
particular for `d ≥ 3`). -/
theorem card_addedType1_add_addedType2_subword_le (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length)
    (hαeq : windowAlphaCard T i j = windowAlphaCard T i (j + 1)) :
    (addedType1 (subword T i j) T[j]).card + (addedType2 (subword T i j) T[j]).card ≤
      windowAlphaCard T i j := by
  have ha := (windowAlphaCard_succ_right_eq_iff_mem T hi hij hj).mp hαeq
  rw [windowAlphaCard_def]
  exact card_addedType1_add_addedType2_le_of_mem ha

/-- Improved right-extension bound in terms of the extended alphabet count: for any nonempty word
`S` and any letter `a`,
`#(S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords) ≤ (S ++ [a]).toFinset.card + S.length`.
-/
theorem card_symmDiff_append_le_succ_alpha (S : List α) (a : α) (hS : 1 ≤ S.length) :
    (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card ≤
      (S ++ [a]).toFinset.card + S.length := by
  have hfin : (S ++ [a]).toFinset = insert a S.toFinset := by ext x; simp [List.mem_toFinset]
  by_cases ha : a ∈ S
  · rw [hfin, Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha), card_symmDiff_append_eq,
      card_deletedMaws_eq_one, card_addedMaws_eq_sum]
    have h12 := card_addedType1_add_addedType2_le_of_mem ha
    have h3 := card_addedType3_le S a hS
    omega
  · rw [hfin, Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using ha)]
    have h := card_symmDiff_append_le S a hS
    omega

/-- Slice version: for `1 ≤ i ≤ j < T.length`,
`#((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords)` is at most
`windowAlphaCard T i (j + 1) + (j - i + 1)`. -/
theorem card_symmDiff_subword_succ_right_le_next (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length) :
    ((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords).card ≤
      windowAlphaCard T i (j + 1) + (j - i + 1) := by
  rw [windowAlphaCard_def, subword_succ_right hi hij hj]
  have hlen : (subword T i j).length = j - i + 1 := length_subword hi hij hj.le
  rw [← hlen]
  exact card_symmDiff_append_le_succ_alpha (subword T i j) T[j] (by omega)

/-- When the appended character `a` already occurs in `S`, no length-`2` word can belong to
`addedType3 S a`: every Type 3 added MAW has length at least `3`. -/
theorem three_le_length_of_mem_addedType3_of_mem {S : List α} {a : α} (ha : a ∈ S)
    {w : List α} (hw : w ∈ addedType3 S a) : 3 ≤ w.length := by
  have h2 : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
  by_contra hlt
  have hlen : w.length = 2 := by omega
  have hne : w ≠ [] := fun h ↦ by simp [h] at hlen
  have hdrop_len : (w.drop 1).length = 1 := by simp [hlen]
  have hlast_some : w.getLast? = some a := getLast?_eq_some_of_mem_addedType3 hw
  have hdrop_ne : w.drop 1 ≠ [] := fun h ↦ by simp [h] at hdrop_len
  have hlast_drop : (w.drop 1).getLast hdrop_ne = a := by
    rw [List.getLast_drop hdrop_ne]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast_some)
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hdrop_len
  have hca : c = a := by simpa [hc] using hlast_drop
  have hdrop_eq : w.drop 1 = [a] := hc.trans (by rw [hca])
  have hnin : ¬ w.drop 1 <:+: S := (mem_addedType3.mp hw).2.1
  rw [hdrop_eq] at hnin
  exact hnin ((List.singleton_infix_iff a S).mpr ha)

/-- When `a ∈ S`, the leftmost occurrence of `w.dropLast` in `S` for any `w ∈ addedType3 S a`
cannot end at index `0`: `1 ≤ addedType3EndPos S w`. -/
theorem one_le_addedType3EndPos_of_mem {S : List α} {a : α} (ha : a ∈ S)
    {w : List α} (hw : w ∈ addedType3 S a) : 1 ≤ addedType3EndPos S w := by
  have h3 := three_le_length_of_mem_addedType3_of_mem ha hw
  have hsuf := dropLast_suffix_take_addedType3EndPos hw
  have hlen : w.dropLast.length ≤ (S.take (addedType3EndPos S w + 1)).length := hsuf.length_le
  have htake : (S.take (addedType3EndPos S w + 1)).length ≤ addedType3EndPos S w + 1 :=
    List.length_take_le (addedType3EndPos S w + 1) S
  simp only [List.length_dropLast] at hlen
  omega

/-- When `a ∈ S`, the number of Type 3 added MAWs upon appending `a` to `S` is at most
`S.length - 2`. -/
theorem card_addedType3_le_sub_two_of_mem {S : List α} {a : α} (ha : a ∈ S) :
    (addedType3 S a).card ≤ S.length - 2 := by
  have hmaps : Set.MapsTo (addedType3EndPos S) (addedType3 S a)
      (Finset.Ico 1 (S.length - 1)) := by
    intro w hw
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr
      ⟨one_le_addedType3EndPos_of_mem ha hw, addedType3EndPos_lt hw⟩)
  have hcard := Finset.card_le_card_of_injOn (addedType3EndPos S) hmaps
    (injOn_addedType3EndPos S a)
  rw [Nat.card_Ico] at hcard
  omega

/-- When `a ∈ S` and `2 ≤ S.length`, the Corollary 1 bound `(S ++ [a]).toFinset.card + S.length`
is never tight: `#(MAW(S) ∆ MAW(S ++ [a])) ≤ (S ++ [a]).toFinset.card + S.length - 1` and thus
strictly less than `(S ++ [a]).toFinset.card + S.length`. -/
theorem card_symmDiff_append_lt_succ_alpha_of_mem {S : List α} {a : α}
    (ha : a ∈ S) (hS : 2 ≤ S.length) :
    (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card ≤
        (S ++ [a]).toFinset.card + S.length - 1 ∧
      (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card <
        (S ++ [a]).toFinset.card + S.length := by
  have hfin : (S ++ [a]).toFinset = S.toFinset := by
    ext x
    simp [List.mem_toFinset, ha]
  rw [hfin, card_symmDiff_append_eq, card_deletedMaws_eq_one, card_addedMaws_eq_sum]
  have h12 := card_addedType1_add_addedType2_le_of_mem ha
  have h3 := card_addedType3_le_sub_two_of_mem ha
  have hpos : 1 ≤ S.toFinset.card := Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr ha⟩
  omega

/-- Slice version: when `1 ≤ i`, `i < j`, `j < T.length`, and `T[j] ∈ subword T i j`
(equivalently `windowAlphaCard T i j = windowAlphaCard T i (j + 1)`), the Corollary 1 bound
`windowAlphaCard T i (j + 1) + (j - i + 1)` is strictly greater than the symmetric-difference
cardinality. -/
theorem card_symmDiff_subword_succ_right_lt_next_of_mem (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j < T.length)
    (hαeq : windowAlphaCard T i j = windowAlphaCard T i (j + 1)) :
    ((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords).card ≤
        windowAlphaCard T i (j + 1) + (j - i + 1) - 1 ∧
      ((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords).card <
        windowAlphaCard T i (j + 1) + (j - i + 1) := by
  have ha := (windowAlphaCard_succ_right_eq_iff_mem T hi hij.le hj).mp hαeq
  rw [windowAlphaCard_def, subword_succ_right hi hij.le hj]
  have hlen : (subword T i j).length = j - i + 1 := length_subword hi hij.le hj.le
  rw [← hlen]
  exact card_symmDiff_append_lt_succ_alpha_of_mem ha (by omega)

end ExtensionUpperBounds

end Papers.arxiv_2105_08496
