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

public import Papers.arxiv_2105_08496.SlideBounds

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Longest Repeating Suffix Telescoping and Window-Length Total Slide Bounds

This module formalizes the longest repeating suffix (`lrsLen`) / longest repeating prefix
(`lrpLen`) potential telescoping proof of Crochemore et al.'s `O(σ n)` total slide upper bound
(Lemma 7) and the `O(d(n - d))` window-length total slide bound
with tightness for `σ ≥ d + 1` (Lemma 9) from Akagi et al., *Combinatorics of
minimal absent words for a sliding window* (`arXiv:2105.08496`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08496.lrsLen`, `Papers.arxiv_2105_08496.lrpLen`: longest repeating suffix
  and prefix lengths (`lrsLen_append_le`, `lrsLen_le_cons`).
* `Papers.arxiv_2105_08496.card_addedType3_le_pred_card_mul_lrsLen_diff`,
  `Papers.arxiv_2105_08496.card_addedType3_le_card_mul_lrsLen_diff`,
  `Papers.arxiv_2105_08496.card_symmDiff_append_le_lrsLen`,
  `Papers.arxiv_2105_08496.card_symmDiff_cons_le_lrpLen`: Type-3 LRS and step bounds.
* `Papers.arxiv_2105_08496.totalSlideChanges_le_eight_mul_card_mul_length`,
  `Papers.arxiv_2105_08496.isBigO_totalSlideChanges_card_mul_length`,
  `Papers.arxiv_2105_08496.isBigO_totalSlideChanges_sigma_mul_length`: `𝒮(T, d) ∈ O(σ n)`.
* `Papers.arxiv_2105_08496.totalSlideChanges_le_mul_sub`,
  `Papers.arxiv_2105_08496.totalSlideChanges_le_six_mul_sub`,
  `Papers.arxiv_2105_08496.isBigO_totalSlideChanges_mul_sub`,
  `Papers.arxiv_2105_08496.exists_totalSlideChanges_ge_of_lt_card`,
  `Papers.arxiv_2105_08496.exists_isTheta_totalSlideChanges_of_lt_card`,
  `Papers.arxiv_2105_08496.exists_isTheta_totalSlideChanges_fin_of_lt_sigma`: `Θ(d(n - d))`.

## Source correspondence

Corresponds to `introduction.tex` (§1.1, Equations (1) and (2)) and
`maw.tex` (§3.3, Lemma 7 and Lemma 9).
-/

public section

namespace Papers.arxiv_2105_08496

open scoped symmDiff

section LongestRepeatingSuffix

variable {α : Type*} [DecidableEq α]

/-- Length of the longest repeating suffix of `X : List α`, i.e., the largest `k ≤ X.length` such
that the length-`k` suffix `X.drop (X.length - k)` also occurs in `X.dropLast`. -/
def lrsLen (X : List α) : ℕ :=
  ((Finset.range (X.length + 1)).filter fun k ↦ X.drop (X.length - k) <:+: X.dropLast).sup id

/-- Definitional unfolding of `lrsLen`. -/
theorem lrsLen_def (X : List α) :
    lrsLen X =
      ((Finset.range (X.length + 1)).filter
        fun k ↦ X.drop (X.length - k) <:+: X.dropLast).sup id := by
  rw [lrsLen]

/-- Length of the longest repeating prefix of `X : List α`, defined as `lrsLen X.reverse`. -/
def lrpLen (X : List α) : ℕ :=
  lrsLen X.reverse

/-- Definitional unfolding of `lrpLen`. -/
theorem lrpLen_def (X : List α) : lrpLen X = lrsLen X.reverse := by
  rw [lrpLen]

/-- For every word `X`, `lrsLen X ≤ X.length - 1`. -/
theorem lrsLen_le_pred_length (X : List α) : lrsLen X ≤ X.length - 1 := by
  rw [lrsLen_def]
  refine Finset.sup_le fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  have hlen := hk.2.length_le
  simp only [List.length_drop, List.length_dropLast] at hlen
  change k ≤ X.length - 1
  omega

/-- The longest repeating suffix of the empty word has length `0`. -/
@[simp]
theorem lrsLen_nil : lrsLen ([] : List α) = 0 :=
  Nat.eq_zero_of_le_zero (lrsLen_le_pred_length [])

/-- The longest repeating suffix of any single-character word has length `0`. -/
@[simp]
theorem lrsLen_singleton (a : α) : lrsLen [a] = 0 :=
  Nat.eq_zero_of_le_zero (lrsLen_le_pred_length [a])

/-- For every word `X`, `lrsLen X ≤ X.length`. -/
theorem lrsLen_le_length (X : List α) : lrsLen X ≤ X.length :=
  (lrsLen_le_pred_length X).trans (Nat.sub_le _ _)

/-- The suffix of `X` of length `lrsLen X` occurs as an infix of `X.dropLast`. -/
theorem drop_lrsLen_infix_dropLast (X : List α) :
    X.drop (X.length - lrsLen X) <:+: X.dropLast := by
  let S := (Finset.range (X.length + 1)).filter fun k ↦ X.drop (X.length - k) <:+: X.dropLast
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
  obtain ⟨k, hkS, hsup⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  rw [(lrsLen_def X).trans hsup]
  exact (Finset.mem_filter.mp hkS).2

/-- Every suffix of `X` of length `k ≤ lrsLen X` occurs as an infix of `X.dropLast`. -/
theorem drop_infix_dropLast_of_le_lrsLen {X : List α} {k : ℕ} (hk : k ≤ lrsLen X) :
    X.drop (X.length - k) <:+: X.dropLast := by
  have hlrs : lrsLen X ≤ X.length := lrsLen_le_length X
  have hdrop : X.drop (X.length - k) = (X.drop (X.length - lrsLen X)).drop (lrsLen X - k) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrop]
  exact (List.drop_suffix _ _).isInfix.trans (drop_lrsLen_infix_dropLast X)

/-- Any suffix `u` of `X` that also occurs in `X.dropLast` has length at most `lrsLen X`. -/
theorem le_lrsLen_of_suffix_of_infix_dropLast {u X : List α}
    (hsuf : u <:+ X) (hinf : u <:+: X.dropLast) : u.length ≤ lrsLen X := by
  have hlen : u.length ≤ X.length := hsuf.length_le
  have heq : X.drop (X.length - u.length) = u := (List.suffix_iff_eq_drop.mp hsuf).symm
  rw [lrsLen_def]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [heq]⟩)

omit [DecidableEq α] in
private theorem dropLast_suffix_and_getLast_of_suffix_append_aux
    {u S : List α} {a : α} (hne : u ≠ []) (huf : u <:+ S ++ [a]) :
    u.dropLast <:+ S ∧ u.getLast hne = a := by
  obtain ⟨l, hl⟩ := huf
  cases u using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton u' b =>
    have h1 : (l ++ u') ++ [b] = S ++ [a] := by simpa [List.append_assoc] using hl
    rw [List.dropLast_concat, List.getLast_append_singleton]
    exact ⟨⟨l, List.append_inj_left' h1 rfl⟩, by simpa using List.append_inj_right' h1 rfl⟩

/-- Appending one character increases `lrsLen` by at most `1`. -/
theorem lrsLen_append_le (S : List α) (a : α) : lrsLen (S ++ [a]) ≤ lrsLen S + 1 := by
  set k := lrsLen (S ++ [a])
  by_cases hk0 : k = 0
  · omega
  · have hk_le : k ≤ S.length := by
      have h := lrsLen_le_pred_length (S ++ [a])
      simp only [List.length_append, List.length_cons, List.length_nil] at h; omega
    let v := (S ++ [a]).drop ((S ++ [a]).length - k)
    have hv_len : v.length = k := by
      simp only [v, List.length_drop, List.length_append, List.length_cons, List.length_nil]
      omega
    have hv_ne : v ≠ [] := fun h ↦ by simp [h] at hv_len; omega
    obtain ⟨hdl_suf, hlast⟩ :=
      dropLast_suffix_and_getLast_of_suffix_append_aux hv_ne (List.drop_suffix _ _)
    have hv_inf : v.dropLast ++ [a] <:+: S := by
      have h := drop_lrsLen_infix_dropLast (S ++ [a])
      have hv_eq : v = v.dropLast ++ [a] :=
        (List.dropLast_append_getLast hv_ne).symm.trans (by rw [hlast])
      rw [← hv_eq]
      simpa [v, k, List.dropLast_concat] using h
    obtain ⟨l, r, hlr⟩ := hv_inf
    have hlr' : (l ++ v.dropLast) ++ ([a] ++ r) = S := by simpa [List.append_assoc] using hlr
    have hdl_S : S.dropLast = (l ++ v.dropLast) ++ ([a] ++ r).dropLast := by
      rw [← hlr', List.dropLast_append_of_ne_nil (by simp)]
    have hdl_le := le_lrsLen_of_suffix_of_infix_dropLast hdl_suf
      ⟨l, ([a] ++ r).dropLast, by rw [hdl_S, List.append_assoc]⟩
    simp only [List.length_dropLast, hv_len] at hdl_le
    omega

/-- Prepending one character on the left never decreases `lrsLen`. -/
theorem lrsLen_le_cons (b : α) (W : List α) : lrsLen W ≤ lrsLen (b :: W) := by
  by_cases hW : W = []
  · simp [hW]
  · set k := lrsLen W
    have hk_le : k ≤ W.length - 1 := lrsLen_le_pred_length W
    have hW_pos : 1 ≤ W.length := List.length_pos_of_ne_nil hW
    let u := W.drop (W.length - k)
    have hu_len : u.length = k := by simp only [u, List.length_drop]; omega
    have hu_suf : u <:+ b :: W := (List.drop_suffix _ _).trans (List.suffix_cons b W)
    have hu_inf : u <:+: (b :: W).dropLast := by
      rw [List.dropLast_cons_of_ne_nil hW]
      exact (drop_lrsLen_infix_dropLast W).trans (List.suffix_cons b W.dropLast).isInfix
    have hle := le_lrsLen_of_suffix_of_infix_dropLast hu_suf hu_inf
    rwa [hu_len] at hle

end LongestRepeatingSuffix

section CrochemoreSlideBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Sharpened Type-3 LRS bound: appending `a` to `S` creates at most
`(Fintype.card α - 1) * (lrsLen S + 1 - lrsLen (S ++ [a]))` Type-3 minimal absent words. -/
theorem card_addedType3_le_pred_card_mul_lrsLen_diff (S : List α) (a : α) :
    (addedType3 S a).card ≤ (Fintype.card α - 1) * (lrsLen S + 1 - lrsLen (S ++ [a])) := by
  by_cases hS : S = []
  · simp [hS]
  · have hS_pos : 1 ≤ S.length := List.length_pos_of_ne_nil hS
    let f : List α → α × ℕ := fun w ↦ ((w.head?).getD a, w.length - 2)
    let target : Finset (α × ℕ) :=
      (Finset.Ico (lrsLen (S ++ [a])) (lrsLen S + 1)).biUnion fun m ↦
        (Finset.univ.erase ((S[S.length - 1 - m]?).getD a)) ×ˢ ({m} : Finset ℕ)
    have hdecomp : ∀ w ∈ addedType3 S a,
        w = (w.head?).getD a :: (S.drop (S.length - (w.length - 2)) ++ [a]) := by
      intro w hw
      have hlen : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
      rcases w with _ | ⟨c, xs⟩
      · simp at hlen
      · have hxs_ne : xs ≠ [] := fun h ↦ by simp [h] at hlen
        obtain ⟨hdl_suf, hlast⟩ := dropLast_suffix_and_getLast_of_suffix_append_aux hxs_ne
          (drop_one_suffix_append_of_mem_addedType3 hw)
        have hdl_eq : xs.dropLast = S.drop (S.length - (xs.length - 1)) := by
          simpa using List.suffix_iff_eq_drop.mp hdl_suf
        have hxs_eq : xs = xs.dropLast ++ [a] :=
          (List.dropLast_append_getLast hxs_ne).symm.trans (by rw [hlast])
        have hlen_xs : (c :: xs).length - 2 = xs.length - 1 := by simp
        simp only [List.head?_cons, Option.getD_some, hlen_xs]
        rw [← hdl_eq, ← hxs_eq]
    have hinj : Set.InjOn f (addedType3 S a) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have hc : (w₁.head?).getD a = (w₂.head?).getD a := congrArg Prod.fst heq
      have hm : w₁.length - 2 = w₂.length - 2 := congrArg Prod.snd heq
      rw [hdecomp w₁ hw₁, hdecomp w₂ hw₂, hc, hm]
    have hmaps : Set.MapsTo f (addedType3 S a) target := by
      intro w hw
      have hlen : 2 ≤ w.length := two_le_length_of_mem_addedMaws (mem_addedType3.mp hw).1
      set m := w.length - 2
      set c := (w.head?).getD a
      set u := S.drop (S.length - m)
      have hw_eq : w = c :: (u ++ [a]) := hdecomp w hw
      have hmaw := (mem_addedMaws.mp (mem_addedType3.mp hw).1).1
      have hnot_drop : ¬ w.drop 1 <:+: S := (mem_addedType3.mp hw).2.1
      have hdl_in : w.dropLast <:+: S := (mem_addedType3.mp hw).2.2
      have hm_lb : lrsLen (S ++ [a]) ≤ m := by
        by_contra hlt
        have hinf := drop_infix_dropLast_of_le_lrsLen (X := S ++ [a]) (by omega : m + 1 ≤ _)
        rw [List.dropLast_concat] at hinf
        have hdrop_eq := List.suffix_iff_eq_drop.mp (drop_one_suffix_append_of_mem_addedType3 hw)
        have hdrop_len : (w.drop 1).length = m + 1 := by simp [m]; omega
        rw [hdrop_len] at hdrop_eq
        exact hnot_drop (hdrop_eq.symm ▸ hinf)
      have hdl_eq : w.dropLast = c :: u := by
        rw [hw_eq]; exact List.dropLast_concat (l₁ := c :: u) (b := a)
      have hnot_dl_suf : ¬ (c :: u) <:+ S := by
        rintro ⟨l, hl⟩
        exact hmaw.not_infix ⟨l, [], by rw [hw_eq, List.append_nil]; simp [← hl]⟩
      have hm_ub : m ≤ lrsLen S := by
        have hm_le_S : m ≤ S.length := by
          have h := hdl_in.length_le; simp only [List.length_dropLast] at h; omega
        have hu_len : u.length = m := by simp only [u, List.length_drop]; omega
        rw [hdl_eq] at hdl_in
        obtain ⟨l, r, hlr⟩ := hdl_in
        have hr_ne : r ≠ [] := fun hr0 ↦ hnot_dl_suf ⟨l, by simpa [hr0] using hlr⟩
        have hS_dl : S.dropLast = (l ++ (c :: u)) ++ r.dropLast := by
          rw [← hlr, List.dropLast_append_of_ne_nil hr_ne]
        have hu_inf : u <:+: S.dropLast :=
          ⟨l ++ [c], r.dropLast, by rw [hS_dl]; simp [List.append_assoc]⟩
        have hle := le_lrsLen_of_suffix_of_infix_dropLast (List.drop_suffix _ _) hu_inf
        rwa [hu_len] at hle
      have hidx : S.length - 1 - m < S.length := by have := lrsLen_le_pred_length S; omega
      have hc_ne : c ≠ (S[S.length - 1 - m]?).getD a := by
        rw [List.getElem?_eq_getElem hidx, Option.getD_some]
        intro hceq
        apply hnot_dl_suf
        have hcons := List.drop_eq_getElem_cons hidx
        have hidx_succ : S.length - 1 - m + 1 = S.length - m := by
          have := lrsLen_le_pred_length S; omega
        rw [hidx_succ, ← hceq] at hcons
        exact hcons ▸ List.drop_suffix (S.length - 1 - m) S
      rw [Finset.mem_coe]
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm_lb, by omega⟩,
        Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ c⟩,
          Finset.mem_singleton_self m⟩⟩
    refine (Finset.card_le_card_of_injOn f hmaps hinj).trans (Finset.card_biUnion_le.trans ?_)
    have hfib : ∀ m : ℕ,
        ((Finset.univ.erase ((S[S.length - 1 - m]?).getD a)) ×ˢ ({m} : Finset ℕ)).card =
          Fintype.card α - 1 := fun m ↦ by
      rw [Finset.card_product, Finset.card_singleton, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp only [hfib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
    exact le_rfl

/-- Type-3 LRS bound with factor `Fintype.card α`:
`#(addedType3 S a) ≤ Fintype.card α * (lrsLen S + 1 - lrsLen (S ++ [a]))`. -/
theorem card_addedType3_le_card_mul_lrsLen_diff (S : List α) (a : α) :
    (addedType3 S a).card ≤ Fintype.card α * (lrsLen S + 1 - lrsLen (S ++ [a])) :=
  (card_addedType3_le_pred_card_mul_lrsLen_diff S a).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- Single-step right-extension LRS bound (Crochemore et al.):
`#(MAW(S) ∆ MAW(S ++ [a])) ≤ (lrsLen S + 1 - lrsLen (S ++ [a])) * (σ - 1) + σ + 1`. -/
theorem card_symmDiff_append_le_lrsLen (S : List α) (a : α) :
    (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card ≤
      (lrsLen S + 1 - lrsLen (S ++ [a])) * (Fintype.card α - 1) + Fintype.card α + 1 := by
  rw [card_symmDiff_append_eq, card_deletedMaws_eq_one, card_addedMaws_eq_sum]
  have hcard_pos : 1 ≤ Fintype.card α := Finset.card_pos.mpr ⟨a, Finset.mem_univ a⟩
  have h12 : (addedType1 S a).card + (addedType2 S a).card ≤ Fintype.card α := by
    by_cases ha : a ∈ S
    · exact (card_addedType1_add_addedType2_le_of_mem ha).trans (Finset.card_le_univ _)
    · have hsub : S.toFinset ⊆ Finset.univ.erase a := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxa ↦ ha (hxa ▸ List.mem_toFinset.mp hx), Finset.mem_univ x⟩
      have h2 : (addedType2 S a).card ≤ Fintype.card α - 1 :=
        (card_addedType2_le S a).trans ((Finset.card_le_card hsub).trans_eq
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]))
      have h1 := card_addedType1_le_one S a
      omega
  have h3 := card_addedType3_le_pred_card_mul_lrsLen_diff S a
  rw [mul_comm] at h3
  omega

/-- Dual single-step left-deletion LRP bound via word reversal:
`#(MAW(S) ∆ MAW(a :: S)) ≤ (lrpLen S + 1 - lrpLen (a :: S)) * (σ - 1) + σ + 1`. -/
theorem card_symmDiff_cons_le_lrpLen (a : α) (S : List α) :
    (S.minimalAbsentWords ∆ (a :: S).minimalAbsentWords).card ≤
      (lrpLen S + 1 - lrpLen (a :: S)) * (Fintype.card α - 1) + Fintype.card α + 1 := by
  rw [← List.card_symmDiff_minimalAbsentWords_reverse, List.reverse_cons, lrpLen_def, lrpLen_def,
    List.reverse_cons]
  exact card_symmDiff_append_le_lrsLen S.reverse a

private theorem isBigO_of_nat_bound {S B : ℕ → ℕ} (C : ℕ) (h : ∀ k : ℕ, S k ≤ C * B k) :
    (fun k : ℕ ↦ (S k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ (B k : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun k ↦ ?_)
  have hleR : (S k : ℝ) ≤ C * (B k : ℝ) := by exact_mod_cast h k
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR

private theorem telescope_sum_succ_sub (f : ℕ → ℕ) :
    ∀ m : ℕ, (∀ i < m, f (i + 1) ≤ f i + 1) →
      f m ≤ m + f 0 ∧ ∑ i ∈ Finset.range m, (f i + 1 - f (i + 1)) = m + f 0 - f m
  | 0, _ => ⟨by simp, by simp⟩
  | m + 1, hstep => by
    obtain ⟨hle, hsum⟩ := telescope_sum_succ_sub f m fun i hi ↦ hstep i (by omega)
    have hm := hstep m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ, hsum]
    exact ⟨by omega, by omega⟩

private theorem telescope_sum_rev_succ_sub (g : ℕ → ℕ) :
    ∀ m : ℕ, (∀ i < m, g i ≤ g (i + 1) + 1) →
      g 0 ≤ m + g m ∧ ∑ i ∈ Finset.range m, (g (i + 1) + 1 - g i) = m + g m - g 0
  | 0, _ => ⟨by simp, by simp⟩
  | m + 1, hstep => by
    obtain ⟨hle, hsum⟩ := telescope_sum_rev_succ_sub g m fun i hi ↦ hstep i (by omega)
    have hm := hstep m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ, hsum]
    exact ⟨by omega, by omega⟩

/-- Concrete LRS/LRP telescoping upper bound (Lemma 7): for every
word `T : List α` and window length `d : ℕ`,
`totalSlideChanges T d ≤ 8 * Fintype.card α * T.length`. -/
theorem totalSlideChanges_le_eight_mul_card_mul_length (T : List α) (d : ℕ) :
    totalSlideChanges T d ≤ 8 * Fintype.card α * T.length := by
  by_cases hlen : T.length ≤ d
  · have hsub : T.length - d = 0 := by omega
    simp [totalSlideChanges_def, hsub]
  · have hσ_pos : 1 ≤ Fintype.card α :=
      Finset.card_pos.mpr ⟨T[0]'(by omega), Finset.mem_univ _⟩
    set m := T.length - d
    let f : ℕ → ℕ := fun i ↦ lrsLen (window T i d)
    let g : ℕ → ℕ := fun i ↦ lrpLen (window T i d)
    have hf_step : ∀ i < m, f (i + 1) ≤ f i + 1 := by
      intro i hi
      have h1 : f (i + 1) ≤ lrsLen (window T i (d + 1)) := by
        simpa [f, window_succ_left (by omega : i < T.length)] using
          lrsLen_le_cons T[i] (window T (i + 1) d)
      have h2 : lrsLen (window T i (d + 1)) ≤ f i + 1 := by
        simpa [f, window_succ_right (by omega : i + d < T.length)] using
          lrsLen_append_le (window T i d) T[i + d]
      exact h1.trans h2
    have hg_step : ∀ i < m, g i ≤ g (i + 1) + 1 := by
      intro i hi
      have h1 : g i ≤ lrpLen (window T i (d + 1)) := by
        dsimp only [g]
        rw [lrpLen_def, lrpLen_def, window_succ_right (by omega : i + d < T.length),
          List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact lrsLen_le_cons T[i + d] (window T i d).reverse
      have h2 : lrpLen (window T i (d + 1)) ≤ g (i + 1) + 1 := by
        dsimp only [g]
        rw [lrpLen_def, lrpLen_def, window_succ_left (by omega : i < T.length), List.reverse_cons]
        exact lrsLen_append_le (window T (i + 1) d).reverse T[i]
      exact h1.trans h2
    have hext_le :
        (∑ i ∈ Finset.range m,
          ((window T i d).minimalAbsentWords ∆
            (window T i (d + 1)).minimalAbsentWords).card) ≤
        4 * Fintype.card α * T.length := by
      have hterm : ∀ i ∈ Finset.range m,
          ((window T i d).minimalAbsentWords ∆
            (window T i (d + 1)).minimalAbsentWords).card ≤
          (f i + 1 - f (i + 1)) * (Fintype.card α - 1) + (Fintype.card α + 1) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hstep := card_symmDiff_append_le_lrsLen (window T i d) T[i + d]
        rw [← window_succ_right (by omega : i + d < T.length)] at hstep
        have hlrs_ge : f (i + 1) ≤ lrsLen (window T i (d + 1)) := by
          simpa [f, window_succ_left (by omega : i < T.length)] using
            lrsLen_le_cons T[i] (window T (i + 1) d)
        exact (hstep.trans (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hlrs_ge (f i + 1))) _) 1)).trans_eq
          (Nat.add_assoc _ _ _)
      have hsum := (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
          smul_eq_mul])
      rw [(telescope_sum_succ_sub f m hf_step).2] at hsum
      have hf0 : f 0 ≤ d := (lrsLen_le_length _).trans (by simp [length_window])
      have h1 : (m + f 0 - f m) * (Fintype.card α - 1) ≤ T.length * Fintype.card α :=
        Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
      have h2 : m * (Fintype.card α + 1) ≤ T.length * (2 * Fintype.card α) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      nlinarith
    have hred_le :
        (∑ i ∈ Finset.range m,
          ((window T i (d + 1)).minimalAbsentWords ∆
            (window T (i + 1) d).minimalAbsentWords).card) ≤
        4 * Fintype.card α * T.length := by
      have hterm : ∀ i ∈ Finset.range m,
          ((window T i (d + 1)).minimalAbsentWords ∆
            (window T (i + 1) d).minimalAbsentWords).card ≤
          (g (i + 1) + 1 - g i) * (Fintype.card α - 1) + (Fintype.card α + 1) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hstep := card_symmDiff_cons_le_lrpLen T[i] (window T (i + 1) d)
        rw [symmDiff_comm, ← window_succ_left (by omega : i < T.length)] at hstep
        have hlrp_ge : g i ≤ lrpLen (window T i (d + 1)) := by
          dsimp only [g]
          rw [lrpLen_def, lrpLen_def, window_succ_right (by omega : i + d < T.length),
            List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact lrsLen_le_cons T[i + d] (window T i d).reverse
        exact (hstep.trans (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hlrp_ge (g (i + 1) + 1))) _) 1)).trans_eq
          (Nat.add_assoc _ _ _)
      have hsum := (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
          smul_eq_mul])
      rw [(telescope_sum_rev_succ_sub g m hg_step).2] at hsum
      have hgm : g m ≤ d := (lrsLen_le_length _).trans (by simp [length_window])
      have h1 : (m + g m - g 0) * (Fintype.card α - 1) ≤ T.length * Fintype.card α :=
        Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
      have h2 : m * (Fintype.card α + 1) ≤ T.length * (2 * Fintype.card α) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      nlinarith
    exact (totalSlideChanges_le_sum_ext_red T d).trans
      ((Nat.add_le_add hext_le hred_le).trans_eq (by ring))

/-- Asymptotic `O(σ n)` upper bound (Lemma 7) over a fixed finite
alphabet `α`. -/
theorem isBigO_totalSlideChanges_card_mul_length (T : ℕ → List α) (d : ℕ → ℕ) :
    (fun k : ℕ ↦ (totalSlideChanges (T k) (d k) : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((Fintype.card α * (T k).length : ℕ) : ℝ)) :=
  isBigO_of_nat_bound 8 fun k ↦ by
    simpa [mul_assoc] using totalSlideChanges_le_eight_mul_card_mul_length (T k) (d k)

/-- Uniform variable-alphabet `O(σ n)` upper bound (Lemma 7) for
any family of strings `T k : List (Fin (σ k))` over alphabets of varying size `σ k`. -/
theorem isBigO_totalSlideChanges_sigma_mul_length (σ : ℕ → ℕ)
    (T : ∀ k : ℕ, List (Fin (σ k))) (d : ℕ → ℕ) :
    (fun k : ℕ ↦ (totalSlideChanges (T k) (d k) : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((σ k * (T k).length : ℕ) : ℝ)) :=
  isBigO_of_nat_bound 8 fun k ↦ by
    simpa [mul_assoc, Fintype.card_fin] using
      totalSlideChanges_le_eight_mul_card_mul_length (T k) (d k)

end CrochemoreSlideBound

section WindowLengthSlideBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Alphabet-embedding invariance of `totalSlideChanges`: mapping a string `T` through any
injective letter map `f : α → β` preserves `totalSlideChanges`. -/
theorem totalSlideChanges_map_of_injective {β : Type*} [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (T : List α) (d : ℕ) :
    totalSlideChanges (T.map f) d = totalSlideChanges T d := by
  rw [totalSlideChanges_def, totalSlideChanges_def, List.length_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw : ∀ j : ℕ, window (T.map f) j d = (window T j d).map f := fun j ↦ by
    simp [window_def, List.map_drop, List.map_take]
  rw [hw i, hw (i + 1), List.card_symmDiff_minimalAbsentWords_map_of_injective hf]

/-- Concrete upper bound (Lemma 9): for every word `T : List α` and window
length `d : ℕ`, `totalSlideChanges T d ≤ (4 * d + 2) * (T.length - d)`. -/
theorem totalSlideChanges_le_mul_sub (T : List α) (d : ℕ) :
    totalSlideChanges T d ≤ (4 * d + 2) * (T.length - d) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [totalSlideChanges_def]
  · rw [totalSlideChanges_def, mul_comm]
    have hle : ∀ i ∈ Finset.range (T.length - d),
        ((window T i d).minimalAbsentWords ∆ (window T (i + 1) d).minimalAbsentWords).card ≤
          4 * d + 2 := fun i hi ↦
      card_symmDiff_slide_window_le T (by omega) (by rw [Finset.mem_range] at hi; omega)
    simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using Finset.sum_le_sum hle

/-- Linear-factor upper bound `totalSlideChanges T d ≤ 6 * d * (T.length - d)` for all `T` and
`d`. -/
theorem totalSlideChanges_le_six_mul_sub (T : List α) (d : ℕ) :
    totalSlideChanges T d ≤ 6 * d * (T.length - d) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [totalSlideChanges_def]
  · exact (totalSlideChanges_le_mul_sub T d).trans (Nat.mul_le_mul_right _ (by omega))

/-- Asymptotic `O(d(n - d))` upper bound (Lemma 9) over a fixed finite alphabet
`α`. -/
theorem isBigO_totalSlideChanges_mul_sub (T : ℕ → List α) (d : ℕ → ℕ) :
    (fun k : ℕ ↦ (totalSlideChanges (T k) (d k) : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((d k * ((T k).length - d k) : ℕ) : ℝ)) :=
  isBigO_of_nat_bound 6 fun k ↦ by
    simpa [mul_assoc] using totalSlideChanges_le_six_mul_sub (T k) (d k)

/-- Uniform variable-alphabet `O(d(n - d))` upper bound (Lemma 9) for any family
`T k : List (Fin (σ k))`. -/
theorem isBigO_totalSlideChanges_fin_mul_sub (σ : ℕ → ℕ)
    (T : ∀ k : ℕ, List (Fin (σ k))) (d : ℕ → ℕ) :
    (fun k : ℕ ↦ (totalSlideChanges (T k) (d k) : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((d k * ((T k).length - d k) : ℕ) : ℝ)) :=
  isBigO_of_nat_bound 6 fun k ↦ by
    simpa [mul_assoc] using totalSlideChanges_le_six_mul_sub (T k) (d k)

private theorem infix_two_ofFn_shift {d off : ℕ} (hoff : off ≤ 1) {x y : Fin (d + 1)}
    (h : [x, y] <:+: List.ofFn fun idx : Fin d ↦ (⟨idx.1 + off, by omega⟩ : Fin (d + 1))) :
    y.1 = x.1 + 1 := by
  let W : List (Fin (d + 1)) := List.ofFn fun idx : Fin d ↦ ⟨idx.1 + off, by omega⟩
  obtain ⟨l, r, hlr⟩ := h
  have hlen : l.length + 2 + r.length = d := by
    have := congrArg List.length hlr; simp at this; omega
  have hlr' : l ++ (x :: y :: r) = W := by simpa [List.append_assoc] using hlr
  have hx : W[l.length]'(by simp [W]; omega) = x := by
    simp only [← hlr', List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  have hy : W[l.length + 1]'(by simp [W]; omega) = y := by
    have hsub : l.length + 1 - l.length = 1 := by omega
    simp only [← hlr', List.getElem_append_right (by omega : l.length ≤ l.length + 1), hsub,
      List.getElem_cons_succ, List.getElem_cons_zero]
  have hx' := congrArg Fin.val hx
  have hy' := congrArg Fin.val hy
  simp only [W, List.getElem_ofFn] at hx' hy'
  omega

private theorem card_symmDiff_canonical_distinct_slide {d : ℕ} (hd : 1 ≤ d) :
    let W₀ : List (Fin (d + 1)) := List.ofFn fun idx : Fin d ↦ ⟨idx.1, by omega⟩
    let W'₀ : List (Fin (d + 1)) := List.ofFn fun idx : Fin d ↦ ⟨idx.1 + 1, by omega⟩
    4 * d - 2 ≤ (W₀.minimalAbsentWords ∆ W'₀.minimalAbsentWords).card := by
  let W₀ : List (Fin (d + 1)) := List.ofFn fun idx : Fin d ↦ ⟨idx.1, by omega⟩
  let W'₀ : List (Fin (d + 1)) := List.ofFn fun idx : Fin d ↦ ⟨idx.1 + 1, by omega⟩
  have hmem_W₀ : ∀ x : Fin (d + 1), x ∈ W₀ ↔ x.1 < d := fun x ↦ by
    simp only [W₀, List.mem_ofFn]
    exact ⟨fun ⟨idx, h⟩ ↦ h ▸ idx.2, fun hx ↦ ⟨⟨x.1, hx⟩, by ext; rfl⟩⟩
  have hmem_W'₀ : ∀ x : Fin (d + 1), x ∈ W'₀ ↔ 1 ≤ x.1 := fun x ↦ by
    simp only [W'₀, List.mem_ofFn]
    exact ⟨fun ⟨idx, h⟩ ↦ by rw [← h]; simp, fun hx ↦ ⟨⟨x.1 - 1, by omega⟩, by ext; simp; omega⟩⟩
  have hinf_W₀ : ∀ x y : Fin (d + 1), [x, y] <:+: W₀ → y.1 = x.1 + 1 := fun x y h ↦
    infix_two_ofFn_shift (Nat.zero_le 1) (by simpa [W₀] using h)
  have hinf_W'₀ : ∀ x y : Fin (d + 1), [x, y] <:+: W'₀ → y.1 = x.1 + 1 := fun x y h ↦
    infix_two_ofFn_shift (le_refl 1) h
  let c₀ : Fin (d + 1) := ⟨0, by omega⟩
  let c_d : Fin (d + 1) := ⟨d, by omega⟩
  have htwo_W₀ : ∀ x y : Fin (d + 1), x.1 < d → y.1 < d → y.1 ≠ x.1 + 1 → (x = c₀ ∨ y = c₀) →
      [x, y] ∈ W₀.minimalAbsentWords ∆ W'₀.minimalAbsentWords := by
    intro x y hx hy hne hzero
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
    refine Or.inl ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr
      ⟨fun hin ↦ hne (hinf_W₀ x y hin),
        (List.singleton_infix_iff y W₀).mpr ((hmem_W₀ y).mpr hy),
        (List.singleton_infix_iff x W₀).mpr ((hmem_W₀ x).mpr hx)⟩, fun hmaw ↦ ?_⟩
    have hc₀_in : c₀ ∈ W'₀ := by
      rcases hzero with rfl | rfl <;> exact hmaw.mem_of_mem_of_two_le (by simp) (by simp)
    have h1 := (hmem_W'₀ c₀).mp hc₀_in; simp [c₀] at h1
  have htwo_W'₀ : ∀ x y : Fin (d + 1), 1 ≤ x.1 → 1 ≤ y.1 → y.1 ≠ x.1 + 1 → (x = c_d ∨ y = c_d) →
      [x, y] ∈ W₀.minimalAbsentWords ∆ W'₀.minimalAbsentWords := by
    intro x y hx hy hne hd_eq
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
    refine Or.inr ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr
      ⟨fun hin ↦ hne (hinf_W'₀ x y hin),
        (List.singleton_infix_iff y W'₀).mpr ((hmem_W'₀ y).mpr hy),
        (List.singleton_infix_iff x W'₀).mpr ((hmem_W'₀ x).mpr hx)⟩, fun hmaw ↦ ?_⟩
    have hcd_in : c_d ∈ W₀ := by
      rcases hd_eq with rfl | rfl <;> exact hmaw.mem_of_mem_of_two_le (by simp) (by simp)
    have h1 := (hmem_W₀ c_d).mp hcd_in; simp [c_d] at h1
  let A₁ : Finset (Fin (d + 1) × Fin (d + 1)) :=
    Finset.univ.image fun i : Fin d ↦ (⟨i.1, by omega⟩, c₀)
  let A₂ : Finset (Fin (d + 1) × Fin (d + 1)) :=
    Finset.univ.image fun i : Fin (d - 2) ↦ (c₀, ⟨i.1 + 2, by omega⟩)
  let B₁ : Finset (Fin (d + 1) × Fin (d + 1)) :=
    Finset.univ.image fun i : Fin d ↦ (c_d, ⟨i.1 + 1, by omega⟩)
  let B₂ : Finset (Fin (d + 1) × Fin (d + 1)) :=
    Finset.univ.image fun i : Fin (d - 2) ↦ (⟨i.1 + 1, by omega⟩, c_d)
  let S₁ : Finset (List (Fin (d + 1))) := {[c_d], [c₀]}
  let pairToList : Fin (d + 1) × Fin (d + 1) → List (Fin (d + 1)) := fun p ↦ [p.1, p.2]
  have hpair_inj : Function.Injective pairToList := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (List.cons.inj h).1 (List.cons.inj (List.cons.inj h).2).1
  let S₂ := (A₁ ∪ A₂ ∪ (B₁ ∪ B₂)).image pairToList
  have hdA : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
    have h2 := congrArg (fun q : Fin (d + 1) × Fin (d + 1) ↦ q.2.1) heq; simp [c₀] at h2
  have hdB : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
    have h1 := congrArg (fun q : Fin (d + 1) × Fin (d + 1) ↦ q.1.1) heq
    simp only [c_d] at h1; omega
  have hdAB : Disjoint (A₁ ∪ A₂) (B₁ ∪ B₂) := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
    have hz : p.1.1 = 0 ∨ p.2.1 = 0 := by
      simp only [A₁, A₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hpA
      rcases hpA with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [c₀]
    have hpos : 1 ≤ p.1.1 ∧ 1 ≤ p.2.1 := by
      simp only [B₁, B₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hpB
      rcases hpB with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp only [c_d] <;> omega
    omega
  have hdS : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw2
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with h | h <;> { have := congrArg List.length h; simp [pairToList] at this }
  have hsub : S₁ ∪ S₂ ⊆ W₀.minimalAbsentWords ∆ W'₀.minimalAbsentWords := by
    intro w hw
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hw
    rcases hw with (rfl | rfl) | ⟨p, hp, rfl⟩
    · rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
        List.isMinimalAbsentWord_singleton_iff, List.isMinimalAbsentWord_singleton_iff]
      exact Or.inl ⟨by simp [hmem_W₀, c_d], by simp [hmem_W'₀, c_d, hd]⟩
    · rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
        List.isMinimalAbsentWord_singleton_iff, List.isMinimalAbsentWord_singleton_iff]
      exact Or.inr ⟨by simp [hmem_W'₀, c₀], by simp [hmem_W₀, c₀]; omega⟩
    · simp only [A₁, A₂, B₁, B₂, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact htwo_W₀ _ c₀ i.2 (by simp [c₀]; omega) (by simp [c₀]) (Or.inr rfl)
      · exact htwo_W₀ c₀ _ (by simp [c₀]; omega) (by simp; omega) (by simp [c₀]) (Or.inl rfl)
      · exact htwo_W'₀ c_d _ hd (by simp) (by simp [c_d]; omega) (Or.inl rfl)
      · exact htwo_W'₀ _ c_d (by simp) hd (by simp [c_d]; omega) (Or.inr rfl)
  have hcA₁ : A₁.card = d := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext
      (congrArg (fun q : Fin (d + 1) × Fin (d + 1) ↦ q.1.1) h)), Finset.card_univ,
      Fintype.card_fin]
  have hcA₂ : A₂.card = d - 2 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (by
      have h2 := congrArg (fun q : Fin (d + 1) × Fin (d + 1) ↦ q.2.1) h
      simp only at h2; omega)), Finset.card_univ, Fintype.card_fin]
  have hcB₁ : B₁.card = d := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (by
      have h2 := congrArg (fun q : Fin (d + 1) × Fin (d + 1) ↦ q.2.1) h
      simp only at h2; omega)), Finset.card_univ, Fintype.card_fin]
  have hcB₂ : B₂.card = d - 2 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (by
      have h1 := congrArg (fun q : Fin (d + 1) × Fin (d + 1) ↦ q.1.1) h
      simp only at h1; omega)), Finset.card_univ, Fintype.card_fin]
  have hcS₁ : S₁.card = 2 := by
    have hne : ([c_d] : List (Fin (d + 1))) ≠ [c₀] := fun h ↦ by
      have hv := congrArg Fin.val (List.cons.inj h).1; simp only [c_d, c₀] at hv; omega
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have hc_all : 4 * d - 2 ≤ (S₁ ∪ S₂).card := by
    rw [Finset.card_union_of_disjoint hdS, hcS₁]
    simp only [S₂]
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_union_of_disjoint hdAB,
      Finset.card_union_of_disjoint hdA, Finset.card_union_of_disjoint hdB, hcA₁, hcA₂,
      hcB₁, hcB₂]
    omega
  exact hc_all.trans (Finset.card_le_card hsub)

private theorem exists_totalSlideChanges_fin_ge_of_lt {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    ∃ T₀ : List (Fin (d + 1)), T₀.length = n ∧
      (4 * d - 2) * (n - d) ≤ totalSlideChanges T₀ d := by
  let T₀ : List (Fin (d + 1)) :=
    List.ofFn fun t : Fin n ↦ ⟨t.1 % (d + 1), Nat.mod_lt _ (by omega)⟩
  have hT₀_len : T₀.length = n := by simp [T₀]
  let W₀ : List (Fin (d + 1)) := List.ofFn fun idx : Fin d ↦ ⟨idx.1, by omega⟩
  let W'₀ : List (Fin (d + 1)) := List.ofFn fun idx : Fin d ↦ ⟨idx.1 + 1, by omega⟩
  have hslide : ∀ i ∈ Finset.range (n - d),
      4 * d - 2 ≤
        ((window T₀ i d).minimalAbsentWords ∆ (window T₀ (i + 1) d).minimalAbsentWords).card := by
    intro i hi
    rw [Finset.mem_range] at hi
    let c : Fin (d + 1) → Fin (d + 1) := fun x ↦ ⟨(i + x.1) % (d + 1), Nat.mod_lt _ (by omega)⟩
    have hc_inj : Function.Injective c := by
      intro x y hxy
      have hmod : i + x.1 ≡ i + y.1 [MOD d + 1] := congrArg Fin.val hxy
      exact Fin.ext ((Nat.ModEq.add_left_cancel' i hmod).eq_of_lt_of_lt x.2 y.2)
    have hW : window T₀ i d = W₀.map c := by
      apply List.ext_getElem (by simp [length_window_of_le (by omega : i + d ≤ T₀.length), W₀])
      intro idx h1 h2; simp [window_def, T₀, W₀, c]
    have hW' : window T₀ (i + 1) d = W'₀.map c := by
      apply List.ext_getElem
        (by simp [length_window_of_le (by omega : (i + 1) + d ≤ T₀.length), W'₀])
      intro idx h1 h2
      simp only [window_def, List.getElem_take, List.getElem_drop, T₀, List.getElem_ofFn,
        List.getElem_map, W'₀, c]
      congr 2; omega
    rw [hW, hW', List.card_symmDiff_minimalAbsentWords_map_of_injective hc_inj]
    exact card_symmDiff_canonical_distinct_slide hd
  refine ⟨T₀, hT₀_len, ?_⟩
  rw [totalSlideChanges_def, hT₀_len, mul_comm]
  simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using Finset.sum_le_sum hslide

/-- Matching lower bound (Lemma 9): when `1 ≤ d < n` and
`d + 1 ≤ Fintype.card α`, there exists a string `T' : List α` of length `n` with
`(4 * d - 2) * (n - d) ≤ totalSlideChanges T' d`. -/
theorem exists_totalSlideChanges_ge_of_lt_card {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (hα : d + 1 ≤ Fintype.card α) :
    ∃ T' : List α, T'.length = n ∧ (4 * d - 2) * (n - d) ≤ totalSlideChanges T' d := by
  obtain ⟨T₀, hlen₀, hlb₀⟩ := exists_totalSlideChanges_fin_ge_of_lt hd hdn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hα :
    Fintype.card (Fin (d + 1)) ≤ Fintype.card α)
  refine ⟨T₀.map f, by simpa using hlen₀, ?_⟩
  rwa [totalSlideChanges_map_of_injective f.injective]

private theorem isTheta_of_nat_bounds {S B : ℕ → ℕ} {C : ℕ}
    (h : ∀ᶠ k in Filter.atTop, S k ≤ C * B k ∧ B k ≤ S k) :
    (fun k : ℕ ↦ (S k : ℝ)) =Θ[Filter.atTop] (fun k : ℕ ↦ (B k : ℝ)) := by
  refine (Asymptotics.IsBigO.of_bound C ?_).antisymm (Asymptotics.IsBigO.of_bound 1 ?_)
  · filter_upwards [h] with k hk
    have hR : (S k : ℝ) ≤ C * (B k : ℝ) := by exact_mod_cast hk.1
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hR
  · filter_upwards [h] with k hk
    have hR : (B k : ℝ) ≤ (S k : ℝ) := by exact_mod_cast hk.2
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hR

omit [Fintype α] [DecidableEq α] in
private theorem exists_isTheta_mul_sub_of_witness {β : ℕ → Type*} [∀ k, Fintype (β k)]
    [∀ k, DecidableEq (β k)] {P : ℕ → Prop} {d n : ℕ → ℕ}
    (hP : ∀ᶠ k in Filter.atTop, 1 ≤ d k ∧ P k)
    (hwit : ∀ k, P k → ∃ L : List (β k),
      L.length = n k ∧ (4 * d k - 2) * (n k - d k) ≤ totalSlideChanges L (d k)) :
    ∃ T' : ∀ k, List (β k), (∀ k, P k → (T' k).length = n k) ∧
      (fun k : ℕ ↦ (totalSlideChanges (T' k) (d k) : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ ((d k * (n k - d k) : ℕ) : ℝ)) := by
  classical
  have hpick : ∀ k, ∃ L : List (β k), P k →
      L.length = n k ∧ (4 * d k - 2) * (n k - d k) ≤ totalSlideChanges L (d k) := fun k ↦
    if hk : P k then let ⟨L, h1, h2⟩ := hwit k hk; ⟨L, fun _ ↦ ⟨h1, h2⟩⟩
    else ⟨[], fun h ↦ (hk h).elim⟩
  let T' : ∀ k, List (β k) := fun k ↦ Classical.choose (hpick k)
  have hspec := fun k ↦ Classical.choose_spec (hpick k)
  refine ⟨T', fun k hk ↦ (hspec k hk).1, isTheta_of_nat_bounds (C := 6) ?_⟩
  filter_upwards [hP] with k ⟨hd1, hk⟩
  refine ⟨?_, (Nat.mul_le_mul_right _ (by omega)).trans (hspec k hk).2⟩
  have h0 := totalSlideChanges_le_six_mul_sub (T' k) (d k)
  rw [(hspec k hk).1] at h0; simpa [mul_assoc] using h0

/-- Tight `Θ(d(n - d))` characterization (Lemma 9) over a fixed alphabet `α`
when `1 ≤ d k < n k` and `d k + 1 ≤ Fintype.card α` eventually. -/
theorem exists_isTheta_totalSlideChanges_of_lt_card {d n : ℕ → ℕ}
    (h : ∀ᶠ k in Filter.atTop, 1 ≤ d k ∧ d k < n k ∧ d k + 1 ≤ Fintype.card α) :
    ∃ T' : ℕ → List α,
      (∀ k : ℕ, 1 ≤ d k → d k < n k → d k + 1 ≤ Fintype.card α → (T' k).length = n k) ∧
      (fun k : ℕ ↦ (totalSlideChanges (T' k) (d k) : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ ((d k * (n k - d k) : ℕ) : ℝ)) := by
  obtain ⟨T', hlen, hΘ⟩ := exists_isTheta_mul_sub_of_witness (β := fun _ ↦ α)
    (P := fun k ↦ 1 ≤ d k ∧ d k < n k ∧ d k + 1 ≤ Fintype.card α)
    (by filter_upwards [h] with k hk; exact ⟨hk.1, hk⟩)
    (fun k hk ↦ exists_totalSlideChanges_ge_of_lt_card hk.1 hk.2.1 hk.2.2)
  exact ⟨T', fun k h1 h2 h3 ↦ hlen k ⟨h1, h2, h3⟩, hΘ⟩

/-- Uniform variable-alphabet `Θ(d(n - d))` tightness (Lemma 9) for growing
window lengths `d k` and alphabet sizes `σ k` satisfying `1 ≤ d k < n k` and `d k + 1 ≤ σ k`. -/
theorem exists_isTheta_totalSlideChanges_fin_of_lt_sigma {σ d n : ℕ → ℕ}
    (h : ∀ᶠ k in Filter.atTop, 1 ≤ d k ∧ d k < n k ∧ d k + 1 ≤ σ k) :
    ∃ T' : ∀ k : ℕ, List (Fin (σ k)),
      (∀ k : ℕ, 1 ≤ d k → d k < n k → d k + 1 ≤ σ k → (T' k).length = n k) ∧
      (fun k : ℕ ↦ (totalSlideChanges (T' k) (d k) : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ ((d k * (n k - d k) : ℕ) : ℝ)) := by
  obtain ⟨T', hlen, hΘ⟩ := exists_isTheta_mul_sub_of_witness (β := fun k ↦ Fin (σ k))
    (P := fun k ↦ 1 ≤ d k ∧ d k < n k ∧ d k + 1 ≤ σ k)
    (by filter_upwards [h] with k hk; exact ⟨hk.1, hk⟩)
    (fun k hk ↦ exists_totalSlideChanges_ge_of_lt_card (α := Fin (σ k)) hk.1 hk.2.1
      (by simpa [Fintype.card_fin] using hk.2.2))
  exact ⟨T', fun k h1 h2 h3 ↦ hlen k ⟨h1, h2, h3⟩, hΘ⟩

end WindowLengthSlideBound

end Papers.arxiv_2105_08496
