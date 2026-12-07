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

public import Papers.arxiv_2105_08496.BinaryTypeBounds
public import Papers.arxiv_2105_08496.SlideBounds

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Tighter Minimal Absent Word Bounds for Binary Sliding Windows

This module completes the formalization of Section 4 of Akagi et al., *Combinatorics of minimal
absent words for a sliding window* (`arXiv:2105.08496`), together with the general-alphabet
binary-window bounds (`σ' ≤ 2`), under standard Lean axioms:

1. **Tight binary added-MAW bound (Lemma 15)**: exact Type-1/2/3
   added-MAW sets on `S' = [0, 0] ++ List.replicate (d - 2) 1` and the sharp bound
   `#(addedMaws S 0) ≤ d - 1` for every binary word `S` of length `d ≥ 3`.
2. **Total binary bounds and tightness (Theorem 4 and Corollary 4)**:
   `#(MAW(S) ∆ MAW(S ++ [0])) ≤ d` (attained on `S'`) for `d ≥ 3`, `≤ max 3 d` for all `d`
   (attained for every `d ≥ 1`), and extension to arbitrary `a : Fin 2`.
3. **General-alphabet and binary-alphabet window bounds (Equation (6))**: over
   any finite alphabet `α`, whenever `S ++ [a]` (or `a :: S`) uses at most `2` distinct letters,
   at most `max 3 |S|` MAWs change, with `subword` versions for both `windowAlphaCard ≤ 2` and
   `Fintype.card α ≤ 2`, and tightness when `2 ≤ Fintype.card α` or `Fintype.card α = 2`.

## Main declarations

* `Papers.arxiv_2105_08496.addedTypes_tight_binary_of_three_le`, `card_addedMaws_binary_le`, and
  `card_addedType1_add_addedType2_add_addedType3_binary_le`
* `Papers.arxiv_2105_08496.card_symmDiff_binary_le_of_three_le`,
  `card_symmDiff_tight_binary_of_three_le`, `exists_tight_binary_of_three_le`,
  `card_symmDiff_binary_le_max`, `exists_tight_binary_max`,
  `card_symmDiff_fin2_append_le_max`, and `card_symmDiff_fin2_cons_le_max`
* `Papers.arxiv_2105_08496.card_symmDiff_append_le_max_of_two_ge`,
  `card_symmDiff_cons_le_max_of_two_ge`, `card_symmDiff_subword_succ_right_le_max_of_two_ge`,
  `card_symmDiff_subword_pred_left_le_max_of_two_ge`, `exists_tight_append_max_of_two_le_card`,
  `exists_tight_cons_max_of_two_le_card`, `tight_subword_succ_right_max_of_two_le_card`, and
  `tight_subword_pred_left_max_of_two_le_card`
* `Papers.arxiv_2105_08496.card_symmDiff_subword_succ_right_le_max_of_card_le_two`,
  `Papers.arxiv_2105_08496.card_symmDiff_subword_pred_left_le_max_of_card_le_two`,
  `Papers.arxiv_2105_08496.tight_subword_succ_right_max_of_card_eq_two`, and
  `Papers.arxiv_2105_08496.tight_subword_pred_left_max_of_card_eq_two`
* `Papers.arxiv_2105_08496.isBigO_card_symmDiff_subword_succ_right`,
  `Papers.arxiv_2105_08496.isBigO_card_symmDiff_subword_pred_left`,
  `Papers.arxiv_2105_08496.exists_isTheta_extension_subword`, and
  `Papers.arxiv_2105_08496.exists_isTheta_reduction_subword`: `O(d)` and `Θ(d)` bounds for
  single right-extension and left-deletion (Equation (4)).

## Source correspondence

Corresponds to `binary_maw.tex` (§4, lines 1–18 and 265–353),
`introduction.tex` (lines 154–196, Equation (4) and Equation (6), formalized via both
`windowAlphaCard ≤ 2` in `card_symmDiff_subword_*_le_max_of_two_ge` /
`tight_subword_*_max_of_two_le_card` and `Fintype.card α ≤ 2` / `Fintype.card α = 2` in
`card_symmDiff_subword_*_le_max_of_card_le_two` / `tight_subword_*_max_of_card_eq_two`), and
`conclusions.tex` (lines 16–17), re-exporting `Papers.arxiv_2105_08496.BinaryTypeBounds`
(§4, lines 19–263).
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

private theorem eq_replicate_of_count_eq_length {α : Type*} [DecidableEq α] :
    ∀ {L : List α} {x : α}, L.count x = L.length → L = List.replicate L.length x
  | [], _, _ => rfl
  | y :: ys, x, h => by
    have hle : ys.count x ≤ ys.length := List.count_le_length
    rw [List.count_cons, List.length_cons] at h
    by_cases hyx : y = x
    · subst hyx; simp only [beq_self_eq_true, ↓reduceIte] at h
      have ih := eq_replicate_of_count_eq_length (L := ys) (x := y) (by omega)
      conv_lhs => rw [ih]
      simp [List.replicate_succ]
    · rw [beq_false_of_ne hyx] at h
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h; omega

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

private theorem addedType1_eq_empty_of_mem_zero_of_suffix_one {S : List (Fin 2)}
    (h0 : (0 : Fin 2) ∈ S) (hS1 : ([1] : List (Fin 2)) <:+ S) : addedType1 S 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
  obtain ⟨k, hk, rfl⟩ := replicate_of_mem_addedType1 hw
  have hmaw := (mem_addedMaws.mp (mem_addedType1.mp hw).1).1
  have hdl_not := (mem_addedType1.mp hw).2.2
  have hdl_in := (List.isMinimalAbsentWord_iff_drop_dropLast.mp hmaw).2.2
  rw [List.dropLast_replicate] at hdl_not hdl_in
  by_cases hk2 : k = 2
  · subst hk2; exact hdl_not ((List.singleton_infix_iff 0 S).mpr h0)
  · have hne_rep : List.replicate (k - 1) (0 : Fin 2) ≠ [] := by simp; omega
    have hsuf : List.replicate (k - 1) (0 : Fin 2) <:+ S ++ [0] := by
      obtain ⟨l, r, hlr⟩ := hdl_in
      cases r using List.reverseRecOn with
      | nil => exact ⟨l, by simpa using hlr⟩
      | append_singleton r' c =>
        have h1 : (l ++ List.replicate (k - 1) 0 ++ r') ++ [c] = S ++ [0] := by
          simpa [List.append_assoc] using hlr
        exact (hdl_not ⟨l, r', List.append_inj_left' h1 rfl⟩).elim
    have hsuf_S := (dropLast_suffix_and_getLast_of_suffix_append' hne_rep hsuf).1
    rw [List.dropLast_replicate] at hsuf_S
    have h0_suf : ([0] : List (Fin 2)) <:+ S := by
      have hrep : List.replicate (k - 1 - 1) (0 : Fin 2) = List.replicate (k - 3) 0 ++ [0] := by
        rw [show k - 1 - 1 = (k - 3) + 1 by omega, List.replicate_add, List.replicate_one]
      exact (List.suffix_append (List.replicate (k - 3) 0) [0]).trans (hrep ▸ hsuf_S)
    obtain ⟨l₀, hl₀⟩ := h0_suf
    obtain ⟨l₁, hl₁⟩ := hS1
    have h01 : (0 : Fin 2) = 1 := by simpa using List.append_inj_right' (hl₀.trans hl₁.symm) rfl
    exact absurd h01 (by decide)

end CombinatorialHelpers

section TightBinaryAddedBound

/-! ### Exact added MAWs on `001^{d-2}` and Lemma 15 (`binary_maw.tex:269–272`) -/

/-- Exact Type-1, Type-2, and Type-3 added-MAW sets for the extremal binary string
`S' = [0, 0] ++ List.replicate (d - 2) 1` (`d ≥ 3`) from lines 298–302 of `binary_maw.tex`. -/
theorem addedTypes_tight_binary_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    let S' : List (Fin 2) := [0, 0] ++ List.replicate (d - 2) 1
    addedType1 S' 0 = ∅ ∧
      addedType2 S' 0 = {[1, 0, 0], [1, 0, 1]} ∧
      addedType3 S' 0 =
        (Finset.Icc 1 (d - 3)).image (fun k ↦ 0 :: (List.replicate k 1 ++ [0])) := by
  intro S'
  have hlen : S'.length = d := by simp [S']; omega
  have h0_mem : (0 : Fin 2) ∈ S' := by simp [S']
  have hrep_d2 : List.replicate (d - 2) (1 : Fin 2) = List.replicate (d - 3) 1 ++ [1] := by
    rw [show d - 2 = (d - 3) + 1 by omega, List.replicate_add, List.replicate_one]
  have hS'_end1 : ([1] : List (Fin 2)) <:+ S' :=
    ⟨[0, 0] ++ List.replicate (d - 3) 1, by simp [S', hrep_d2]⟩
  have ht1 : addedType1 S' 0 = ∅ := addedType1_eq_empty_of_mem_zero_of_suffix_one h0_mem hS'_end1
  let W : List (Fin 2) := 0 :: List.replicate (d - 2) 1
  have hS'_eq : S' = 0 :: W := rfl
  have hnot_10 : ¬ ([1, 0] : List (Fin 2)) <:+: S' := by
    rintro ⟨_ | ⟨c, cs⟩, r, hlr⟩
    · simp only [hS'_eq, List.nil_append, List.cons_append, List.cons.injEq] at hlr
      exact absurd hlr.1 (by decide)
    · simp only [hS'_eq, List.cons_append, List.cons.injEq] at hlr
      exact not_one_zero_infix_zero_cons_replicate_one (d - 2) ⟨cs, r, hlr.2⟩
  have h10_in_S0 : ([1, 0] : List (Fin 2)) <:+: S' ++ [0] :=
    ⟨[0, 0] ++ List.replicate (d - 3) 1, [], by simp [S', hrep_d2, List.append_assoc]⟩
  have h100_t2 : ([1, 0, 0] : List (Fin 2)) ∈ addedType2 S' 0 := by
    have h00_in : ([0, 0] : List (Fin 2)) <:+: S' := ⟨[], List.replicate (d - 2) 1, rfl⟩
    rw [mem_addedType2, mem_addedMaws]
    refine ⟨⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨?_,
      h00_in.trans (List.prefix_append S' [0]).isInfix, h10_in_S0⟩,
      fun h ↦ hnot_10 (List.isMinimalAbsentWord_iff_drop_dropLast.mp h).2.2⟩, h00_in, hnot_10⟩
    rintro ⟨_ | ⟨c, cs⟩, r, hlr⟩
    · simp only [hS'_eq, List.nil_append, List.cons_append, List.cons.injEq] at hlr
      exact absurd hlr.1 (by decide)
    · change c :: (cs ++ [1, 0, 0] ++ r) = 0 :: (W ++ [0]) at hlr
      have heq := eq_of_infix_zero_replicate_one_zero_of_count (m := d - 2)
        ⟨cs, r, (List.cons.inj hlr).2⟩ (by decide)
      have h0 := congrArg (fun x : List (Fin 2) ↦ x[0]?) heq; simp at h0
  have h101_t2 : ([1, 0, 1] : List (Fin 2)) ∈ addedType2 S' 0 := by
    have h01_in : ([0, 1] : List (Fin 2)) <:+: S' := by
      have hrep : List.replicate (d - 2) (1 : Fin 2) = 1 :: List.replicate (d - 3) 1 := by
        rw [show d - 2 = (d - 3) + 1 by omega, List.replicate_succ]
      exact ⟨[0], List.replicate (d - 3) 1, by simp [S', hrep]⟩
    rw [mem_addedType2, mem_addedMaws]
    refine ⟨⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨?_,
      h01_in.trans (List.prefix_append S' [0]).isInfix, h10_in_S0⟩,
      fun h ↦ hnot_10 (List.isMinimalAbsentWord_iff_drop_dropLast.mp h).2.2⟩, h01_in, hnot_10⟩
    exact not_concat_infix_append_of_ne (u := [1, 0]) (by decide) fun hin ↦
      hnot_10 ((List.prefix_append [1, 0] [1]).isInfix.trans hin)
  have ht2_le : (addedType2 S' 0).card ≤ 2 := by
    have h12 := card_addedType1_add_addedType2_binary_le h0_mem
    rw [ht1, Finset.card_empty, zero_add] at h12; exact h12
  have ht2_sub : ({[1, 0, 0], [1, 0, 1]} : Finset (List (Fin 2))) ⊆ addedType2 S' 0 :=
    fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
  have ht2 : addedType2 S' 0 = {[1, 0, 0], [1, 0, 1]} :=
    (Finset.eq_of_subset_of_card_le ht2_sub (ht2_le.trans_eq (by decide))).symm
  have hmaps_Ico2 : Set.MapsTo (addedType3EndPos S') (addedType3 S' 0)
      (Finset.Ico 2 (d - 1)) := fun w hw ↦ by
    have hp1 : 1 ≤ addedType3EndPos S' w := one_le_addedType3EndPos_binary S' hw
    have hplt : addedType3EndPos S' w < d - 1 := hlen ▸ addedType3EndPos_lt hw
    have hp_ne1 : addedType3EndPos S' w ≠ 1 := fun hp_eq1 ↦ by
      have hdl_suf : w.dropLast <:+ [0, 0] := by
        simpa [hp_eq1, show S'.take 2 = [0, 0] from rfl] using
          dropLast_suffix_take_addedType3EndPos hw
      have hdl_not1 : ¬ w.dropLast <:+ [0] := by
        simpa [show S'.take 1 = [0] from rfl] using
          not_dropLast_suffix_take_of_lt_addedType3EndPos hw (q := 0) (by omega)
      have hlen_w : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
      have hpos_dl : 1 ≤ w.dropLast.length := by simp only [List.length_dropLast]; omega
      have hle_dl : w.dropLast.length ≤ 2 := by simpa using hdl_suf.length_le
      have hdl_len : w.dropLast.length = 2 := by
        by_contra hne2
        have h1 : w.dropLast.length = 1 := by omega
        rw [List.suffix_iff_eq_drop, h1] at hdl_suf
        exact hdl_not1 (hdl_suf ▸ List.suffix_refl [0])
      have hdl_eq : w.dropLast = [0, 0] := by
        rw [List.suffix_iff_eq_drop] at hdl_suf; simpa [hdl_len] using hdl_suf
      have hne_w : w ≠ [] := fun h ↦ by simp [h] at hlen_w
      have hlast := getLast?_eq_some_of_mem_addedType3 hw
      rw [List.getLast?_eq_some_getLast hne_w] at hlast
      have hw_eq : w = [0, 0, 0] :=
        (List.dropLast_append_getLast hne_w).symm.trans
          (by rw [hdl_eq, Option.some.inj hlast]; rfl)
      have h00_in : ([0, 0] : List (Fin 2)) <:+: S' := (List.prefix_append [0, 0] _).isInfix
      have hmaw000 : ([0, 0, 0] : List (Fin 2)).IsMinimalAbsentWord S' :=
        List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨fun hin ↦ by
          have hc := count_le_of_infix hin 0; simp [S', List.count_replicate] at hc,
          h00_in, h00_in⟩
      exact (mem_addedMaws.mp (mem_addedType3.mp hw).1).2 (hw_eq ▸ hmaw000)
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, hplt⟩)
  have ht3_le : (addedType3 S' 0).card ≤ d - 3 := by
    have hc := Finset.card_le_card_of_injOn (addedType3EndPos S') hmaps_Ico2
      (injOn_addedType3EndPos S' 0)
    rw [Nat.card_Ico] at hc; omega
  let v : ℕ → List (Fin 2) := fun k ↦ 0 :: (List.replicate k 1 ++ [0])
  have hv_sub : (Finset.Icc 1 (d - 3)).image v ⊆ addedType3 S' 0 := fun w hw ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    rw [Finset.mem_Icc] at hk
    have hnot_drop : ¬ (v k).drop 1 <:+: S' := fun hdrop ↦ by
      have hba : ([1, 0] : List (Fin 2)) <:+: (v k).drop 1 := ⟨List.replicate (k - 1) 1, [], by
        simp only [v, List.drop_succ_cons, List.drop_zero]
        conv_rhs => rw [show k = (k - 1) + 1 by omega, List.replicate_add, List.replicate_one]
        simp [List.append_assoc]⟩
      exact hnot_10 (hba.trans hdrop)
    have hdl_in : (v k).dropLast <:+: S' := by
      have hdl : (v k).dropLast = 0 :: List.replicate k 1 := by
        dsimp only [v]; rw [← List.cons_append, List.dropLast_concat]
      have hrep : List.replicate (d - 2) (1 : Fin 2) =
          List.replicate k 1 ++ List.replicate (d - 2 - k) 1 := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hdl]; exact ⟨[0], List.replicate (d - 2 - k) 1, by dsimp only [S']; rw [hrep]; simp⟩
    rw [mem_addedType3, mem_addedMaws]
    refine ⟨⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨?_, ?_,
      hdl_in.trans (List.prefix_append S' [0]).isInfix⟩,
      fun h ↦ hnot_drop (List.isMinimalAbsentWord_iff_drop_dropLast.mp h).2.1⟩, hnot_drop, hdl_in⟩
    · rintro ⟨_ | ⟨c, cs⟩, r, hlr⟩
      · have hvk : v k = 0 :: 1 :: (List.replicate (k - 1) 1 ++ [0]) := by
          dsimp only [v]
          conv_lhs => rw [show k = (k - 1) + 1 by omega, List.replicate_succ, List.cons_append]
        rw [hvk] at hlr
        simp only [S', List.nil_append, List.cons_append, List.cons.injEq] at hlr
        exact absurd hlr.2.1 (by decide)
      · change c :: (cs ++ v k ++ r) = 0 :: (W ++ [0]) at hlr
        have heq := eq_of_infix_zero_replicate_one_zero_of_count (m := d - 2)
          ⟨cs, r, (List.cons.inj hlr).2⟩ (by simp [v, List.count_replicate])
        have hlen_eq := congrArg List.length heq
        simp only [v, List.length_cons, List.length_append, List.length_replicate,
          List.length_nil] at hlen_eq; omega
    · have hrep : List.replicate (d - 2) (1 : Fin 2) =
          List.replicate (d - 2 - k) 1 ++ List.replicate k 1 := by
        rw [← List.replicate_add]; congr 1; omega
      refine ⟨[0, 0] ++ List.replicate (d - 2 - k) 1, [], ?_⟩
      dsimp only [v, S']; rw [hrep]
      simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
        List.append_nil, List.append_assoc]
  have hv_card : ((Finset.Icc 1 (d - 3)).image v).card = d - 3 := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
      simpa [v] using congrArg List.length h), Nat.card_Icc]; omega
  have ht3 : addedType3 S' 0 = (Finset.Icc 1 (d - 3)).image v :=
    (Finset.eq_of_subset_of_card_le hv_sub (ht3_le.trans_eq hv_card.symm)).symm
  exact ⟨ht1, ht2, ht3⟩

/-- Lemma 15 (`binary_maw.tex:269–272`): for every binary string `S : List (Fin 2)`
of length `d ≥ 3`, appending `0` adds at most `d - 1` minimal absent words. -/
theorem card_addedMaws_binary_le {S : List (Fin 2)} (hS : 3 ≤ S.length) :
    (addedMaws S 0).card ≤ S.length - 1 := by
  let d := S.length
  have hd_len : S.length = d := rfl
  by_cases h0 : (0 : Fin 2) ∈ S
  · by_contra hgt
    have hd_le : d ≤ (addedMaws S 0).card := by omega
    rw [card_addedMaws_eq_sum] at hd_le
    have h12_le := card_addedType1_add_addedType2_binary_le h0
    have h3_le := card_addedType3_binary_le S
    have h12_eq : (addedType1 S 0).card + (addedType2 S 0).card = 2 := by omega
    have h3_eq : (addedType3 S 0).card = d - 2 := by omega
    have hdrop2_eq : S.drop 2 = List.replicate (d - 2) 1 := by
      have hc1 := card_addedType3_binary_le_count_one S
      have hc2 : (S.drop 2).count 1 ≤ (S.drop 2).length := List.count_le_length
      have hce : (S.drop 2).count 1 = (S.drop 2).length := by simp [hd_len] at hc2 ⊢; omega
      simpa [hd_len] using eq_replicate_of_count_eq_length hce
    let T2 := S.take 2
    have hT2_len : T2.length = 2 := by simp [T2, hd_len]; omega
    have hS_split : S = T2 ++ List.replicate (d - 2) 1 := by
      conv_lhs => rw [← List.take_append_drop 2 S, hdrop2_eq]
    have hrep_d2 : List.replicate (d - 2) (1 : Fin 2) = List.replicate (d - 3) 1 ++ [1] := by
      rw [show d - 2 = (d - 3) + 1 by omega, List.replicate_add, List.replicate_one]
    have hS_end1 : ([1] : List (Fin 2)) <:+ S :=
      ⟨T2 ++ List.replicate (d - 3) 1, by rw [hS_split, hrep_d2, List.append_assoc]⟩
    have htype1_empty : addedType1 S 0 = ∅ :=
      addedType1_eq_empty_of_mem_zero_of_suffix_one h0 hS_end1
    have htype2_card : (addedType2 S 0).card = 2 := by
      rw [htype1_empty, Finset.card_empty, zero_add] at h12_eq; exact h12_eq
    have htake_eq : S.take (d - 1) = T2 ++ List.replicate (d - 3) 1 := by
      have hlen_pre : (T2 ++ List.replicate (d - 3) (1 : Fin 2)).length = d - 1 := by
        simp [hT2_len]; omega
      rw [← hlen_pre]
      conv_lhs => rw [hS_split, hrep_d2, ← List.append_assoc]
      exact List.take_left
    have htake2_eq : T2 = [0, 0] := by
      have hc := card_addedType2_binary_le_count_zero h0
      rw [hd_len, htype2_card, htake_eq, List.count_append] at hc
      have hc0 : (List.replicate (d - 3) (1 : Fin 2)).count 0 = 0 := by
        simp [List.count_replicate]
      have hle2 : T2.count 0 ≤ T2.length := List.count_le_length
      simpa [hT2_len] using eq_replicate_of_count_eq_length (L := T2) (x := 0) (by omega)
    have hS_exact : S = [0, 0] ++ List.replicate (d - 2) 1 := by rw [hS_split, htake2_eq]
    obtain ⟨_, _, ht3⟩ := addedTypes_tight_binary_of_three_le (d := d) hS
    rw [hS_exact] at h3_eq
    rw [ht3, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
      simpa using congrArg List.length h), Nat.card_Icc] at h3_eq
    omega
  · have hrep : S = List.replicate d 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
        (fin2_cases x).resolve_left fun hx0 ↦ h0 (hx0 ▸ hx)⟩
    rw [hd_len, hrep, addedMaws_binary_replicate_one (by omega),
      show ({[0, 0], [0, 1]} : Finset (List (Fin 2))).card = 2 by decide]
    omega

/-- Sum formulation of Lemma 15 (`binary_maw.tex:269–272`): for any binary word `S`
of length `d ≥ 3`, `#(addedType1 S 0) + #(addedType2 S 0) + #(addedType3 S 0) ≤ S.length - 1`. -/
theorem card_addedType1_add_addedType2_add_addedType3_binary_le {S : List (Fin 2)}
    (hS : 3 ≤ S.length) :
    (addedType1 S 0).card + (addedType2 S 0).card + (addedType3 S 0).card ≤ S.length - 1 := by
  rw [← card_addedMaws_eq_sum]; exact card_addedMaws_binary_le hS

end TightBinaryAddedBound

section BinaryTotalAndTightness

/-! ### Theorem 4 (`binary_maw.tex:324–331`) and `max 3 d` binary bounds -/

/-- Theorem 4 (`binary_maw.tex:324–331`, upper bound): for every binary string
`S : List (Fin 2)` of length `d ≥ 3`, appending `0` changes at most `d` minimal absent words. -/
theorem card_symmDiff_binary_le_of_three_le {S : List (Fin 2)} (hS : 3 ≤ S.length) :
    (S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords).card ≤ S.length := by
  rw [card_symmDiff_append_eq, card_deletedMaws_eq_one]
  have h := card_addedMaws_binary_le hS; omega

/-- Explicit tightness witness `S' = [0, 0] ++ List.replicate (d - 2) 1` for `d ≥ 3`, achieving
exact symmetric-difference cardinality `d` upon appending `0`. -/
theorem card_symmDiff_tight_binary_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    let S' : List (Fin 2) := [0, 0] ++ List.replicate (d - 2) 1
    S'.length = d ∧ (S'.minimalAbsentWords ∆ (S' ++ [0]).minimalAbsentWords).card = d := by
  intro S'
  obtain ⟨ht1, ht2, ht3⟩ := addedTypes_tight_binary_of_three_le hd
  refine ⟨by simp [S']; omega, ?_⟩
  rw [card_symmDiff_append_eq, card_deletedMaws_eq_one, card_addedMaws_eq_sum]
  dsimp only [S'] at ht1 ht2 ht3 ⊢
  rw [ht1, ht2, ht3, Finset.card_empty,
    show ({[1, 0, 0], [1, 0, 1]} : Finset (List (Fin 2))).card = 2 by decide,
    Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by simpa using congrArg List.length h),
    Nat.card_Icc]
  omega

/-- Theorem 4 (`binary_maw.tex:324–331`, tightness): for every `d ≥ 3`, there exists a binary
string `S : List (Fin 2)` of length `d` achieving
`#(S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords) = d`. -/
theorem exists_tight_binary_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ S : List (Fin 2), S.length = d ∧
      (S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords).card = d :=
  ⟨[0, 0] ++ List.replicate (d - 2) 1, card_symmDiff_tight_binary_of_three_le hd⟩

/-- Section 4 summary corollary (upper bound): for every binary string `S : List (Fin 2)`,
`#(S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords) ≤ max 3 S.length`. -/
theorem card_symmDiff_binary_le_max (S : List (Fin 2)) :
    (S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords).card ≤ max 3 S.length := by
  rcases (by omega : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ 3 ≤ S.length) with
    h0 | h1 | h2 | h3
  · rw [List.eq_nil_of_length_eq_zero h0, List.nil_append]
    have hc := card_symmDiff_binary_replicate_zero 0
    simp only [List.replicate] at hc; rw [hc]; decide
  · exact (card_symmDiff_binary_length_one h1).trans (by omega)
  · exact (card_symmDiff_binary_length_two h2).trans (by omega)
  · exact (card_symmDiff_binary_le_of_three_le h3).trans (le_max_right 3 S.length)

/-- Section 4 summary corollary (tightness): for every `d ≥ 1`, there exists a binary string
`S : List (Fin 2)` of length `d` with `(S ++ [0]).toFinset.card = 2` achieving
`#(S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords) = max 3 d`. -/
theorem exists_tight_binary_max {d : ℕ} (hd : 1 ≤ d) :
    ∃ S : List (Fin 2), S.length = d ∧ (S ++ [0]).toFinset.card = 2 ∧
      (S.minimalAbsentWords ∆ (S ++ [0]).minimalAbsentWords).card = max 3 d := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
  · exact ⟨[1], rfl, by decide, card_symmDiff_binary_one⟩
  · exact ⟨[1, 1], rfl, by decide, card_symmDiff_binary_one_one⟩
  · obtain ⟨hlen, hcard⟩ := card_symmDiff_tight_binary_of_three_le hd3
    let S' : List (Fin 2) := [0, 0] ++ List.replicate (d - 2) 1
    have hfin : (S' ++ [0]).toFinset = {0, 1} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
      refine ⟨fun _ ↦ fin2_cases x, ?_⟩
      rintro (rfl | rfl)
      · simp [S']
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    exact ⟨S', hlen, by rw [hfin]; decide, hcard.trans (max_eq_right hd3).symm⟩

/-- Appending any binary character `a : Fin 2` to `S : List (Fin 2)` changes at most
`max 3 S.length` minimal absent words. -/
theorem card_symmDiff_fin2_append_le_max (S : List (Fin 2)) (a : Fin 2) :
    (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card ≤ max 3 S.length := by
  rcases fin2_cases a with rfl | rfl
  · exact card_symmDiff_binary_le_max S
  · let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    have hS_map : (S.map e).map e = S := by
      rw [List.map_map]
      simp [show (e ∘ e : Fin 2 → Fin 2) = id from funext (Equiv.swap_apply_self 0 1)]
    have he1 : (S.map e ++ [0]).map e = S ++ [1] := by rw [List.map_append, hS_map]; simp [e]
    have hlhs : S.minimalAbsentWords ∆ (S ++ [1]).minimalAbsentWords =
        ((S.map e).map e).minimalAbsentWords ∆ ((S.map e ++ [0]).map e).minimalAbsentWords := by
      rw [hS_map, he1]
    rw [hlhs, List.card_symmDiff_minimalAbsentWords_map_of_injective e.injective]
    exact (card_symmDiff_binary_le_max (S.map e)).trans_eq (by simp)

/-- Prepending (or deleting from the left) any binary character `a : Fin 2` on `S : List (Fin 2)`
changes at most `max 3 S.length` minimal absent words. -/
theorem card_symmDiff_fin2_cons_le_max (a : Fin 2) (S : List (Fin 2)) :
    (S.minimalAbsentWords ∆ (a :: S).minimalAbsentWords).card ≤ max 3 S.length := by
  rw [← List.card_symmDiff_minimalAbsentWords_reverse, List.reverse_cons]
  exact (card_symmDiff_fin2_append_le_max S.reverse a).trans_eq (by simp)

end BinaryTotalAndTightness

section GeneralAlphabetBinaryWindow

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### General-alphabet transfer for binary windows (Equation (6)) -/

private theorem map_eq_self_of_forall {β : Type*} {h : β → β} :
    ∀ {L : List β}, (∀ c ∈ L, h c = c) → L.map h = L
  | [], _ => rfl
  | c :: cs, hc => by
    rw [List.map_cons, hc c List.mem_cons_self,
      map_eq_self_of_forall fun y hy ↦ hc y (List.mem_cons_of_mem c hy)]

/-- Over any finite alphabet `α`, whenever the extended word `S ++ [a]` contains at most `2`
distinct letters, `#(S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords) ≤ max 3 S.length`. -/
theorem card_symmDiff_append_le_max_of_two_ge {S : List α} {a : α}
    (hcard : (S ++ [a]).toFinset.card ≤ 2) :
    (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card ≤ max 3 S.length := by
  let A := (S ++ [a]).toFinset
  have haA : a ∈ A := List.mem_toFinset.mpr (by simp)
  by_cases h1 : A.card ≤ 1
  · have hrep : S = List.replicate S.length a :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
        Finset.card_le_one.mp h1 x (List.mem_toFinset.mpr (List.mem_append_left [a] hx)) a haA⟩
    conv_lhs => rw [hrep]
    rw [card_symmDiff_replicate_self S.length a]; omega
  · have h2 : A.card = 2 := by change A.card ≤ 2 at hcard; omega
    obtain ⟨x, y, hxy, hA⟩ := Finset.card_eq_two.mp h2
    let f : Fin 2 → α := fun i ↦ if i = 0 then x else y
    let g : α → Fin 2 := fun c ↦ if c = x then 0 else 1
    have hf : Function.Injective f := fun i₁ i₂ heq ↦ by
      rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
      · rfl
      · exact (hxy (by simpa [f] using heq)).elim
      · exact (hxy (by simpa [f] using heq.symm)).elim
      · rfl
    have hfg : ∀ c ∈ A, f (g c) = c := fun c hc ↦ by
      rw [hA, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp [f, g]
      · simp [f, g, hxy.symm]
    let S₀ : List (Fin 2) := S.map g
    let a₀ : Fin 2 := g a
    have hS_map : S₀.map f = S := by
      rw [List.map_map]
      exact map_eq_self_of_forall fun c hc ↦
        hfg c (List.mem_toFinset.mpr (List.mem_append_left [a] hc))
    have ha_map : (S₀ ++ [a₀]).map f = S ++ [a] := by
      rw [List.map_append, hS_map, List.map_singleton, hfg a haA]
    have hlhs : S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords =
        (S₀.map f).minimalAbsentWords ∆ ((S₀ ++ [a₀]).map f).minimalAbsentWords := by
      rw [hS_map, ha_map]
    rw [hlhs, List.card_symmDiff_minimalAbsentWords_map_of_injective hf]
    exact (card_symmDiff_fin2_append_le_max S₀ a₀).trans_eq (by simp [S₀])

/-- Left-extension/deletion counterpart over any finite alphabet `α`: whenever `(a :: S)` contains
at most `2` distinct letters,
`#(S.minimalAbsentWords ∆ (a :: S).minimalAbsentWords) ≤ max 3 S.length`. -/
theorem card_symmDiff_cons_le_max_of_two_ge {a : α} {S : List α}
    (hcard : (a :: S).toFinset.card ≤ 2) :
    (S.minimalAbsentWords ∆ (a :: S).minimalAbsentWords).card ≤ max 3 S.length := by
  rw [← List.card_symmDiff_minimalAbsentWords_reverse, List.reverse_cons]
  have hfin : (S.reverse ++ [a]).toFinset = (a :: S).toFinset := by ext; simp [List.mem_toFinset]
  exact (card_symmDiff_append_le_max_of_two_ge (hfin ▸ hcard)).trans_eq (by simp)

/-- Right-extension `subword` bound matching Equation (6): whenever
`1 ≤ i ≤ j < T.length` and `windowAlphaCard T i (j + 1) ≤ 2`,
`#((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords)` is at most
`max 3 (j - i + 1)`. -/
theorem card_symmDiff_subword_succ_right_le_max_of_two_ge (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length)
    (hα : windowAlphaCard T i (j + 1) ≤ 2) :
    ((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords).card ≤
      max 3 (j - i + 1) := by
  rw [windowAlphaCard_def] at hα
  rw [subword_succ_right hi hij hj] at hα ⊢
  exact (length_subword hi hij hj.le) ▸ card_symmDiff_append_le_max_of_two_ge hα

/-- Left-deletion `subword` bound matching Equation (6): whenever
`1 < i ≤ j ≤ T.length` and `windowAlphaCard T (i - 1) j ≤ 2`,
`#((subword T (i - 1) j).minimalAbsentWords ∆ (subword T i j).minimalAbsentWords)` is at most
`max 3 (j - i + 1)`. -/
theorem card_symmDiff_subword_pred_left_le_max_of_two_ge (T : List α) {i j : ℕ}
    (hi : 1 < i) (hij : i ≤ j) (hj : j ≤ T.length)
    (hα : windowAlphaCard T (i - 1) j ≤ 2) :
    ((subword T (i - 1) j).minimalAbsentWords ∆ (subword T i j).minimalAbsentWords).card ≤
      max 3 (j - i + 1) := by
  rw [windowAlphaCard_def, subword_pred_left hi hij hj] at hα
  rw [symmDiff_comm, subword_pred_left hi hij hj, ← length_subword (by omega) hij hj]
  exact card_symmDiff_cons_le_max_of_two_ge hα

/-- Tightness of the `max 3 d` right-extension bound over any finite alphabet `α` with
`2 ≤ Fintype.card α` and every window length `d ≥ 1`. -/
theorem exists_tight_append_max_of_two_le_card (hα : 2 ≤ Fintype.card α) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (S : List α) (a : α),
      S.length = d ∧ (S ++ [a]).toFinset.card = 2 ∧
      (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card = max 3 d := by
  obtain ⟨S₀, hlen, hfin, hsymm⟩ := exists_tight_binary_max hd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hα : Fintype.card (Fin 2) ≤ Fintype.card α)
  refine ⟨S₀.map f, f 0, by simpa using hlen, ?_, ?_⟩
  · have hmap : (S₀.map f ++ [f 0]).toFinset = (S₀ ++ [0]).toFinset.image f := by
      ext; simp [List.mem_toFinset]
    rw [hmap, Finset.card_image_of_injective _ f.injective, hfin]
  · rw [← List.map_singleton, ← List.map_append,
      List.card_symmDiff_minimalAbsentWords_map_of_injective f.injective, hsymm]

/-- Tightness of the `max 3 d` left-deletion bound over any finite alphabet `α` with
`2 ≤ Fintype.card α` and every window length `d ≥ 1`. -/
theorem exists_tight_cons_max_of_two_le_card (hα : 2 ≤ Fintype.card α) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (S : List α) (a : α),
      S.length = d ∧ (a :: S).toFinset.card = 2 ∧
      (S.minimalAbsentWords ∆ (a :: S).minimalAbsentWords).card = max 3 d := by
  obtain ⟨S, a, hlen, hfin, hsymm⟩ := exists_tight_append_max_of_two_le_card hα hd
  refine ⟨S.reverse, a, by simpa using hlen, ?_, ?_⟩
  · rwa [show (a :: S.reverse).toFinset = (S ++ [a]).toFinset by ext; simp [List.mem_toFinset]]
  · rwa [← List.card_symmDiff_minimalAbsentWords_reverse, List.reverse_reverse, List.reverse_cons,
      List.reverse_reverse]

/-- Slice tightness of the right-extension bound `max 3 d` in Equation (6)
for every `d ≥ 1` over any alphabet of size at least `2`. -/
theorem tight_subword_succ_right_max_of_two_le_card (hα : 2 ≤ Fintype.card α) {d : ℕ}
    (hd : 1 ≤ d) :
    ∃ T : List α, d < T.length ∧ windowAlphaCard T 1 (d + 1) = 2 ∧
      ((subword T 1 d).minimalAbsentWords ∆ (subword T 1 (d + 1)).minimalAbsentWords).card =
        max 3 d := by
  obtain ⟨S, a, hlen, hfin, hsymm⟩ := exists_tight_append_max_of_two_le_card hα hd
  have hsub1 : subword (S ++ [a]) 1 d = S := by
    rw [subword_of_le (S ++ [a]) (le_refl 1) hd, window_def, List.drop_zero,
      show d - 1 + 1 = S.length by omega, List.take_left]
  have hsub2 : subword (S ++ [a]) 1 (d + 1) = S ++ [a] := by
    rw [subword_of_le (S ++ [a]) (le_refl 1) (by omega), window_def, List.drop_zero,
      List.take_of_length_le (by simp [hlen])]
  refine ⟨S ++ [a], by simp [hlen], ?_, ?_⟩
  · rwa [windowAlphaCard_def, hsub2]
  · rwa [hsub1, hsub2]

/-- Slice tightness of the left-deletion bound `max 3 d` in Equation (6)
for every `d ≥ 1` over any alphabet of size at least `2`. -/
theorem tight_subword_pred_left_max_of_two_le_card (hα : 2 ≤ Fintype.card α) {d : ℕ}
    (hd : 1 ≤ d) :
    ∃ T : List α, d + 1 ≤ T.length ∧ windowAlphaCard T 1 (d + 1) = 2 ∧
      ((subword T 1 (d + 1)).minimalAbsentWords ∆ (subword T 2 (d + 1)).minimalAbsentWords).card =
        max 3 d := by
  obtain ⟨S, a, hlen, hfin, hsymm⟩ := exists_tight_cons_max_of_two_le_card hα hd
  have hsub1 : subword (a :: S) 1 (d + 1) = a :: S := by
    rw [subword_of_le (a :: S) (le_refl 1) (by omega), window_def, List.drop_zero,
      List.take_of_length_le (by simp [hlen])]
  have hsub2 : subword (a :: S) 2 (d + 1) = S := by
    rw [subword_of_le (a :: S) (by decide) (by omega), window_def,
      show d + 1 - 2 + 1 = S.length by omega]
    simp
  refine ⟨a :: S, by simp [hlen], ?_, ?_⟩
  · rwa [windowAlphaCard_def, hsub1]
  · rw [hsub1, hsub2, symmDiff_comm]; exact hsymm

/-- Right-extension `subword` bound for binary alphabets (`Fintype.card α ≤ 2`), matching
Equation (6): whenever `1 ≤ i ≤ j < T.length`,
`#((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords)` is at most
`max 3 (j - i + 1)`. -/
theorem card_symmDiff_subword_succ_right_le_max_of_card_le_two (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length) (hα : Fintype.card α ≤ 2) :
    ((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords).card ≤
      max 3 (j - i + 1) :=
  card_symmDiff_subword_succ_right_le_max_of_two_ge T hi hij hj
    ((windowAlphaCard_le_card T i (j + 1)).trans hα)

/-- Left-deletion `subword` bound for binary alphabets (`Fintype.card α ≤ 2`), matching
Equation (6): whenever `1 < i ≤ j ≤ T.length`,
`#((subword T (i - 1) j).minimalAbsentWords ∆ (subword T i j).minimalAbsentWords)` is at most
`max 3 (j - i + 1)`. -/
theorem card_symmDiff_subword_pred_left_le_max_of_card_le_two (T : List α) {i j : ℕ}
    (hi : 1 < i) (hij : i ≤ j) (hj : j ≤ T.length) (hα : Fintype.card α ≤ 2) :
    ((subword T (i - 1) j).minimalAbsentWords ∆ (subword T i j).minimalAbsentWords).card ≤
      max 3 (j - i + 1) :=
  card_symmDiff_subword_pred_left_le_max_of_two_ge T hi hij hj
    ((windowAlphaCard_le_card T (i - 1) j).trans hα)

/-- Slice tightness of the right-extension bound `max 3 d` in Equation (6)
for every `d ≥ 1` over any binary alphabet (`Fintype.card α = 2`). -/
theorem tight_subword_succ_right_max_of_card_eq_two (hα : Fintype.card α = 2) {d : ℕ}
    (hd : 1 ≤ d) :
    ∃ T : List α, d < T.length ∧ windowAlphaCard T 1 (d + 1) = 2 ∧
      ((subword T 1 d).minimalAbsentWords ∆ (subword T 1 (d + 1)).minimalAbsentWords).card =
        max 3 d :=
  tight_subword_succ_right_max_of_two_le_card hα.ge hd

/-- Slice tightness of the left-deletion bound `max 3 d` in Equation (6)
for every `d ≥ 1` over any binary alphabet (`Fintype.card α = 2`). -/
theorem tight_subword_pred_left_max_of_card_eq_two (hα : Fintype.card α = 2) {d : ℕ}
    (hd : 1 ≤ d) :
    ∃ T : List α, d + 1 ≤ T.length ∧ windowAlphaCard T 1 (d + 1) = 2 ∧
      ((subword T 1 (d + 1)).minimalAbsentWords ∆ (subword T 2 (d + 1)).minimalAbsentWords).card =
        max 3 d :=
  tight_subword_pred_left_max_of_two_le_card hα.ge hd

end GeneralAlphabetBinaryWindow

section SingleOperationAsymptotics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Asymptotic `O(d)` upper bound (Equation (4)) for right extension of
any valid family of windows `(T d)[i d .. j d]` of length `d = j d - i d + 1`. -/
theorem isBigO_card_symmDiff_subword_succ_right (T : ℕ → List α) (i j : ℕ → ℕ)
    (h : ∀ᶠ d in Filter.atTop,
      1 ≤ i d ∧ i d ≤ j d ∧ j d < (T d).length ∧ j d - i d + 1 = d) :
    (fun d : ℕ ↦
      (((subword (T d) (i d) (j d)).minimalAbsentWords ∆
        (subword (T d) (i d) (j d + 1)).minimalAbsentWords).card : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [h, Filter.eventually_ge_atTop 1] with d hd hd1
  have hle := card_symmDiff_subword_succ_right_le (T d) hd.1 hd.2.1 hd.2.2.1
  have halpha : windowAlphaCard (T d) (i d) (j d) ≤ j d - i d + 1 :=
    (windowAlphaCard_le_length _ _ _).trans_eq
      (length_subword hd.1 hd.2.1 hd.2.2.1.le)
  have hcard :
      ((subword (T d) (i d) (j d)).minimalAbsentWords ∆
        (subword (T d) (i d) (j d + 1)).minimalAbsentWords).card ≤ 3 * d := by
    omega
  have hleR :
      (((subword (T d) (i d) (j d)).minimalAbsentWords ∆
        (subword (T d) (i d) (j d + 1)).minimalAbsentWords).card : ℝ) ≤ 3 * (d : ℝ) := by
    exact_mod_cast hcard
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR

/-- Asymptotic `O(d)` upper bound (Equation (4)) for left deletion on
any valid family of windows `(T d)[i d .. j d]` of length `d = j d - i d + 1`. -/
theorem isBigO_card_symmDiff_subword_pred_left (T : ℕ → List α) (i j : ℕ → ℕ)
    (h : ∀ᶠ d in Filter.atTop,
      1 < i d ∧ i d ≤ j d ∧ j d ≤ (T d).length ∧ j d - i d + 1 = d) :
    (fun d : ℕ ↦
      (((subword (T d) (i d) (j d)).minimalAbsentWords ∆
        (subword (T d) (i d - 1) (j d)).minimalAbsentWords).card : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [h, Filter.eventually_ge_atTop 1] with d hd hd1
  have hle := card_symmDiff_subword_pred_left_le (T d) hd.1 hd.2.1 hd.2.2.1
  have halpha : windowAlphaCard (T d) (i d) (j d) ≤ j d - i d + 1 :=
    (windowAlphaCard_le_length _ _ _).trans_eq
      (length_subword (by omega) hd.2.1 hd.2.2.1)
  have hcard :
      ((subword (T d) (i d) (j d)).minimalAbsentWords ∆
        (subword (T d) (i d - 1) (j d)).minimalAbsentWords).card ≤ 3 * d := by
    omega
  have hleR :
      (((subword (T d) (i d) (j d)).minimalAbsentWords ∆
        (subword (T d) (i d - 1) (j d)).minimalAbsentWords).card : ℝ) ≤ 3 * (d : ℝ) := by
    exact_mod_cast hcard
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR

/-- Combined `Θ(d)` tightness (Equation (4)) for right extension over any
alphabet `α` of size at least `2`. -/
theorem exists_isTheta_extension_subword (hα : 2 ≤ Fintype.card α) :
    ∃ (T' : ℕ → List α) (i j : ℕ → ℕ),
      (∀ d : ℕ, 1 ≤ d → 1 ≤ i d ∧ i d ≤ j d ∧ j d < (T' d).length ∧ j d - i d + 1 = d) ∧
      (fun d : ℕ ↦
        (((subword (T' d) (i d) (j d)).minimalAbsentWords ∆
          (subword (T' d) (i d) (j d + 1)).minimalAbsentWords).card : ℝ)) =Θ[Filter.atTop]
        (fun d : ℕ ↦ (d : ℝ)) := by
  classical
  have hpick : ∀ d : ℕ, ∃ L : List α,
      (1 ≤ d → d < L.length ∧
        ((subword L 1 d).minimalAbsentWords ∆
          (subword L 1 (d + 1)).minimalAbsentWords).card = max 3 d) := by
    intro d
    by_cases hd : 1 ≤ d
    · obtain ⟨L, hlen, _, hcard⟩ := tight_subword_succ_right_max_of_two_le_card hα hd
      exact ⟨L, fun _ ↦ ⟨hlen, hcard⟩⟩
    · exact ⟨[], fun h ↦ (hd h).elim⟩
  let T' : ℕ → List α := fun d ↦ Classical.choose (hpick d)
  refine ⟨T', fun _ ↦ 1, id, fun d hd ↦
    ⟨le_refl 1, hd, (Classical.choose_spec (hpick d) hd).1, by dsimp; omega⟩, ?_⟩
  have hub := isBigO_card_symmDiff_subword_succ_right T' (fun _ ↦ 1) id
    (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦
      ⟨le_refl 1, hd, (Classical.choose_spec (hpick d) hd).1, by dsimp; omega⟩⟩)
  have hlb : (fun d : ℕ ↦ (d : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦
        (((subword (T' d) 1 d).minimalAbsentWords ∆
          (subword (T' d) 1 (d + 1)).minimalAbsentWords).card : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hcard := (Classical.choose_spec (hpick d) hd).2
    have hleR : (d : ℝ) ≤
        (((subword (T' d) 1 d).minimalAbsentWords ∆
          (subword (T' d) 1 (d + 1)).minimalAbsentWords).card : ℝ) := by
      exact_mod_cast (le_max_right 3 d).trans_eq hcard.symm
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR
  exact hub.antisymm hlb

/-- Combined `Θ(d)` tightness (Equation (4)) for left deletion over any
alphabet `α` of size at least `2`. -/
theorem exists_isTheta_reduction_subword (hα : 2 ≤ Fintype.card α) :
    ∃ (T' : ℕ → List α) (i j : ℕ → ℕ),
      (∀ d : ℕ, 1 ≤ d → 1 < i d ∧ i d ≤ j d ∧ j d ≤ (T' d).length ∧ j d - i d + 1 = d) ∧
      (fun d : ℕ ↦
        (((subword (T' d) (i d) (j d)).minimalAbsentWords ∆
          (subword (T' d) (i d - 1) (j d)).minimalAbsentWords).card : ℝ)) =Θ[Filter.atTop]
        (fun d : ℕ ↦ (d : ℝ)) := by
  classical
  have hpick : ∀ d : ℕ, ∃ L : List α,
      (1 ≤ d → d + 1 ≤ L.length ∧
        ((subword L 2 (d + 1)).minimalAbsentWords ∆
          (subword L 1 (d + 1)).minimalAbsentWords).card = max 3 d) := by
    intro d
    by_cases hd : 1 ≤ d
    · obtain ⟨L, hlen, _, hcard⟩ := tight_subword_pred_left_max_of_two_le_card hα hd
      exact ⟨L, fun _ ↦ ⟨hlen, by rw [symmDiff_comm]; exact hcard⟩⟩
    · exact ⟨[], fun h ↦ (hd h).elim⟩
  let T' : ℕ → List α := fun d ↦ Classical.choose (hpick d)
  refine ⟨T', fun _ ↦ 2, fun d ↦ d + 1, fun d hd ↦
    ⟨by dsimp; omega, by dsimp; omega, (Classical.choose_spec (hpick d) hd).1, by dsimp; omega⟩, ?_⟩
  have hub := isBigO_card_symmDiff_subword_pred_left T' (fun _ ↦ 2) (fun d ↦ d + 1)
    (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦
      ⟨by omega, by omega, (Classical.choose_spec (hpick d) hd).1, by omega⟩⟩)
  have hlb : (fun d : ℕ ↦ (d : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦
        (((subword (T' d) 2 (d + 1)).minimalAbsentWords ∆
          (subword (T' d) 1 (d + 1)).minimalAbsentWords).card : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hcard := (Classical.choose_spec (hpick d) hd).2
    have hleR : (d : ℝ) ≤
        (((subword (T' d) 2 (d + 1)).minimalAbsentWords ∆
          (subword (T' d) 1 (d + 1)).minimalAbsentWords).card : ℝ) := by
      exact_mod_cast (le_max_right 3 d).trans_eq hcard.symm
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR
  exact hub.antisymm hlb

end SingleOperationAsymptotics

end Papers.arxiv_2105_08496
