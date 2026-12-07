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
# Tightness Constructions for Right Extension of Minimal Absent Words

This module formalizes the matching lower-bound families showing tightness of the
`σ_{i,j} + d + 1` right-extension upper bound on minimal absent word changes over alphabets of
size at least `3` from Akagi et al., *Combinatorics of minimal absent words for a sliding window*
(`arXiv:2105.08496`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08496.exists_tight_extension_of_two_le`: parameterized witness attaining
  `#(Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords) = σ' + d + 1` whenever `2 ≤ σ' ≤ d`
  and `σ' + 1 ≤ Fintype.card α`.
* `Papers.arxiv_2105_08496.exists_tight_extension_length_one`: length-`1` witness (`σ' = 1`,
  `d = 1`) attaining cardinality `3` whenever `2 ≤ Fintype.card α`.
* `Papers.arxiv_2105_08496.tight_extension_of_three_le_card`,
  `Papers.arxiv_2105_08496.tight_extension_subword_of_three_le_card`: tightness of the
  `σ_{i,j} + d + 1` bound for all `d ≥ 1` when `3 ≤ Fintype.card α` and
  `σ_{i,j} + 1 ≤ Fintype.card α`.
* `Papers.arxiv_2105_08496.tight_extension_subword_of_two_le`,
  `Papers.arxiv_2105_08496.tight_extension_subword_length_one`: full-alphabet slice witnesses
  attaining `T.toFinset.card = Fintype.card α` together with the `σ' + d + 1` bound.
* `Papers.arxiv_2105_08496.tight_extension_witness_fin3`: concrete joint-hypothesis
  non-vacuity witness instantiating `tight_extension_subword_of_three_le_card` on `Fin 3` with
  `d = 2`.
* `Papers.arxiv_2105_08496.tight_extension_succ_alpha_of_three_le_card`,
  `Papers.arxiv_2105_08496.tight_extension_subword_succ_right_next_of_three_le_card`:
  tightness of the `σ_{i,j+1} + d` bound in the fresh-letter regime (`a ∉ Z`,
  `σ_{i,j+1} = σ_{i,j} + 1`).

## Source correspondence

Corresponds to `maw.tex` (§3.1):
* Theorem 1 (`maw.tex:152–158`, tightness):
  `exists_tight_extension_of_two_le`, `exists_tight_extension_length_one`,
  `tight_extension_of_three_le_card`, `tight_extension_subword_of_three_le_card`.
* Corollary 1 (`maw.tex:265–269`, tightness in the fresh-letter regime
  `σ_{i,j+1} = σ_{i,j} + 1`):
  `tight_extension_succ_alpha_of_three_le_card`,
  `tight_extension_subword_succ_right_next_of_three_le_card`.

## Formalization notes

* In the proof of Theorem 1 (`maw.tex`, lines 166–188),
  the proof's parameterized witness construction states `1 ≤ σ_{1,d} ≤ d`, whereas for
  `σ_{1,d} = 1` and `d ≥ 2` the prefix-character term `a_{σ_{1,d}-1}` is out of range and every
  unary word of length `d` achieves at most `3 < 1 + d + 1` (see
  `Papers.arxiv_2105_08496.Errata`). Requiring `2 ≤ σ'` in `exists_tight_extension_of_two_le`
  repairs the parameterized witness, while `tight_extension_of_three_le_card` and
  `tight_extension_subword_of_three_le_card` establish the theorem's stated tightness for all
  `d ≥ 1` whenever `3 ≤ Fintype.card α`.
-/

public section

namespace Papers.arxiv_2105_08496

open scoped symmDiff

section TightnessHelpers

private theorem suffix_append_singleton_of_infix_of_not_infix' {α : Type*}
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

private theorem dropLast_suffix_of_suffix_append {α : Type*}
    {u S : List α} {a : α} (hne : u ≠ []) (huf : u <:+ S ++ [a]) :
    u.dropLast <:+ S := by
  obtain ⟨l, hl⟩ := huf
  cases u using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton u' b =>
    have h1 : (l ++ u') ++ [b] = S ++ [a] := by simpa [List.append_assoc] using hl
    rw [List.dropLast_concat]
    exact ⟨l, List.append_inj_left' h1 rfl⟩

private theorem eq_of_suffix_of_length_eq' {α : Type*} {u₁ u₂ L : List α}
    (h₁ : u₁ <:+ L) (h₂ : u₂ <:+ L) (hlen : u₁.length = u₂.length) : u₁ = u₂ := by
  rw [List.suffix_iff_eq_drop] at h₁ h₂
  rw [h₁, h₂, hlen]

private theorem not_infix_of_head_notMem {α : Type*} {a₀ : α} {Z₀ w' : List α}
    (ha₀ : a₀ ∉ Z₀) (hw' : w' ≠ []) : ¬ (a₀ :: w') <:+: Z₀ ++ [a₀] := by
  intro hin
  have hsuf : (a₀ :: w') <:+ Z₀ ++ [a₀] :=
    suffix_append_singleton_of_infix_of_not_infix' hin fun hZ ↦ ha₀ (hZ.subset (by simp))
  obtain ⟨l, hl⟩ := hsuf
  cases w' using List.reverseRecOn with
  | nil => exact hw' rfl
  | append_singleton u b =>
    have h1 : (l ++ [a₀] ++ u) ++ [b] = Z₀ ++ [a₀] := by simpa [List.append_assoc] using hl
    have h2 : l ++ [a₀] ++ u = Z₀ := List.append_inj_left' h1 rfl
    exact ha₀ (h2 ▸ by simp)

end TightnessHelpers

section ExtensionTightness

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem tight_extension_fin_two_le (σ' d : ℕ) (hσ' : 2 ≤ σ') (hσ'd : σ' ≤ d) :
    ∃ (Z : List (Fin (σ' + 1))) (a : Fin (σ' + 1)),
      Z.length = d ∧ Z.toFinset.card = σ' ∧
      (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card = σ' + d + 1 := by
  let a₀ : Fin (σ' + 1) := ⟨σ', Nat.lt_succ_self σ'⟩
  let c : Fin σ' → Fin (σ' + 1) := Fin.castSucc
  let Z : List (Fin (σ' + 1)) :=
    (List.ofFn fun i : Fin (σ' - 1) ↦ ⟨i.1, by omega⟩) ++
      List.replicate (d - σ' + 1) ⟨σ' - 1, by omega⟩
  have hZ_len : Z.length = d := by simp [Z]; omega
  have ha₀_notMem : a₀ ∉ Z := by
    simp only [Z, List.mem_append, List.mem_ofFn, List.mem_replicate]
    rintro (⟨i, hi⟩ | ⟨_, h⟩)
    · have := congrArg Fin.val hi; simp [a₀] at this; omega
    · have := congrArg Fin.val h; simp [a₀] at this; omega
  have hZ_finset : Z.toFinset = Finset.univ.image c := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      simp only [Z, List.mem_append, List.mem_ofFn, List.mem_replicate] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨⟨i.1, by omega⟩, rfl⟩
      · exact ⟨⟨σ' - 1, by omega⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      by_cases hy : y.1 < σ' - 1
      · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨y.1, hy⟩, by ext; rfl⟩)
      · exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, by ext; simp [c]; omega⟩)
  have hZ_card : Z.toFinset.card = σ' := by
    rw [hZ_finset, Finset.card_image_of_injective _ (Fin.castSucc_injective σ'),
      Finset.card_univ, Fintype.card_fin]
  have hc_mem_Z : ∀ y : Fin σ', c y ∈ Z := fun y ↦
    List.mem_toFinset.mp (hZ_finset ▸ Finset.mem_image_of_mem c (Finset.mem_univ y))
  have hlast_Z : Z.getLast (fun h ↦ by simp [h] at hZ_len; omega) = ⟨σ' - 1, by omega⟩ := by
    rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_replicate]
  let S_del : Finset (List (Fin (σ' + 1))) := {[a₀]}
  let S_t1 : Finset (List (Fin (σ' + 1))) := {[a₀, a₀]}
  let S_t2 : Finset (List (Fin (σ' + 1))) := Finset.univ.image fun y : Fin σ' ↦ [a₀, c y]
  let S_t3a : Finset (List (Fin (σ' + 1))) :=
    Finset.univ.image fun i : Fin (σ' - 1) ↦ [⟨i.1, by omega⟩, a₀]
  let S_t3b : Finset (List (Fin (σ' + 1))) :=
    (Finset.Icc 1 (d - σ')).image fun e ↦
      ⟨σ' - 2, by omega⟩ :: (List.replicate e ⟨σ' - 1, by omega⟩ ++ [a₀])
  have hadded_mem : ∀ w : List (Fin (σ' + 1)), 2 ≤ w.length → a₀ ∈ w →
      ¬ w <:+: Z ++ [a₀] → w.drop 1 <:+: Z ++ [a₀] → w.dropLast <:+: Z ++ [a₀] →
      w ∈ Z.minimalAbsentWords ∆ (Z ++ [a₀]).minimalAbsentWords := by
    intro w hwlen hwa₀ hnotin hdrop hdl
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
    exact Or.inr ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨hnotin, hdrop, hdl⟩,
      fun hmaw ↦ ha₀_notMem (hmaw.mem_of_mem_of_two_le hwlen hwa₀)⟩
  have hS_sub : S_del ∪ S_t1 ∪ S_t2 ∪ S_t3a ∪ S_t3b ⊆
      Z.minimalAbsentWords ∆ (Z ++ [a₀]).minimalAbsentWords := by
    intro w hw
    simp only [Finset.mem_union, S_del, S_t1, S_t2, S_t3a, S_t3b, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc] at hw
    rcases hw with (((rfl | rfl) | ⟨y, rfl⟩) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩
    · rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
      exact Or.inl ⟨List.isMinimalAbsentWord_singleton_iff.mpr ha₀_notMem,
        by simp [List.isMinimalAbsentWord_singleton_iff]⟩
    · exact hadded_mem [a₀, a₀] (by simp) (by simp)
        (not_infix_of_head_notMem ha₀_notMem (by simp)) ⟨Z, [], by simp⟩ ⟨Z, [], by simp⟩
    · exact hadded_mem [a₀, c y] (by simp) (by simp)
        (not_infix_of_head_notMem ha₀_notMem (by simp))
        (((List.singleton_infix_iff (c y) Z).mpr (hc_mem_Z y)).trans
          (List.prefix_append Z [a₀]).isInfix) ⟨Z, [], by simp⟩
    · refine hadded_mem _ (by simp) (by simp) ?_ ⟨Z, [], by simp⟩
        (((List.singleton_infix_iff _ Z).mpr (hc_mem_Z ⟨i.1, by omega⟩)).trans
          (List.prefix_append Z [a₀]).isInfix)
      intro hin
      have hsuf := suffix_append_singleton_of_infix_of_not_infix' hin
        fun hZ ↦ ha₀_notMem (hZ.subset (by simp))
      obtain ⟨l, hl⟩ := dropLast_suffix_of_suffix_append (by simp) hsuf
      have hlast' : Z.getLast (fun h ↦ by simp [h] at hZ_len; omega) = ⟨i.1, by omega⟩ := by
        have h' : Z = l ++ [⟨i.1, by omega⟩] := hl.symm; simp [h']
      rw [hlast_Z] at hlast'
      have := congrArg Fin.val hlast'; simp at this; omega
    · let x₂ : Fin (σ' + 1) := ⟨σ' - 2, by omega⟩
      let x₁ : Fin (σ' + 1) := ⟨σ' - 1, by omega⟩
      let rep := List.replicate e x₁
      refine hadded_mem (x₂ :: (rep ++ [a₀])) (by simp) (by simp) ?_ ?_ ?_
      · intro hin
        have hsuf := suffix_append_singleton_of_infix_of_not_infix' hin
          fun hZ ↦ ha₀_notMem (hZ.subset (by simp))
        have hdl : (x₂ :: rep) <:+ Z := by
          have h := dropLast_suffix_of_suffix_append (by simp) hsuf
          have hdl_eq : (x₂ :: (rep ++ [a₀])).dropLast = x₂ :: rep := by
            change ((x₂ :: rep) ++ [a₀]).dropLast = x₂ :: rep; exact List.dropLast_concat
          rwa [hdl_eq] at h
        have hrep_suf1 : List.replicate (e + 1) x₁ <:+ List.replicate (d - σ' + 1) x₁ :=
          ⟨List.replicate ((d - σ' + 1) - (e + 1)) x₁, by
            rw [← List.replicate_add]; congr 1; omega⟩
        have hrep_suf : List.replicate (e + 1) x₁ <:+ Z :=
          hrep_suf1.trans (List.suffix_append _ _)
        have heq_suf := eq_of_suffix_of_length_eq' hdl hrep_suf (by simp [rep])
        have hhead := congrArg (fun l : List (Fin (σ' + 1)) ↦ l[0]?) heq_suf
        simp only [List.replicate_succ, List.getElem?_cons_zero, Option.some.injEq] at hhead
        have := congrArg Fin.val hhead; simp [x₂, x₁] at this; omega
      · have hrep_suf1 : rep <:+ List.replicate (d - σ' + 1) x₁ :=
          ⟨List.replicate ((d - σ' + 1) - e) x₁, by
            simp only [rep, ← List.replicate_add]; congr 1; omega⟩
        have hrep_suf : rep <:+ Z := hrep_suf1.trans (List.suffix_append _ _)
        obtain ⟨l, hl⟩ := hrep_suf
        have hd1 : (x₂ :: (rep ++ [a₀])).drop 1 = rep ++ [a₀] := rfl
        rw [hd1]
        exact ⟨l, [], by simp [← List.append_assoc, hl]⟩
      · have hdl_eq : (x₂ :: (rep ++ [a₀])).dropLast = x₂ :: rep := by
          change ((x₂ :: rep) ++ [a₀]).dropLast = x₂ :: rep; exact List.dropLast_concat
        rw [hdl_eq]
        have hofFn : (List.ofFn fun i : Fin (σ' - 1) ↦ (⟨i.1, by omega⟩ : Fin (σ' + 1))) =
            (List.ofFn fun i : Fin (σ' - 2) ↦ (⟨i.1, by omega⟩ : Fin (σ' + 1))) ++ [x₂] := by
          apply List.ext_getElem (by simp; omega)
          intro idx h1 h2
          simp only [List.length_ofFn] at h1
          by_cases hidx : idx < σ' - 2
          · rw [List.getElem_append_left (by simpa using hidx)]; simp
          · obtain rfl : idx = σ' - 2 := by omega
            rw [List.getElem_append_right (by simp)]; simp [x₂]
        have hrep_split : List.replicate (d - σ' + 1) x₁ =
            rep ++ List.replicate (d - σ' + 1 - e) x₁ := by
          simp only [rep, ← List.replicate_add]; congr 1; omega
        have hinZ : x₂ :: rep <:+: Z := by
          refine ⟨List.ofFn fun i : Fin (σ' - 2) ↦ ⟨i.1, by omega⟩,
            List.replicate (d - σ' + 1 - e) x₁, ?_⟩
          simp only [Z]; rw [hofFn, hrep_split]; simp [List.append_assoc]
        exact hinZ.trans (List.prefix_append Z [a₀]).isInfix
  have hd_del_t1 : Disjoint S_del S_t1 := by
    rw [Finset.disjoint_left]
    intro w h1 h2; simp only [S_del, S_t1, Finset.mem_singleton] at h1 h2; subst h1; simp at h2
  have hd_1_t2 : Disjoint (S_del ∪ S_t1) S_t2 := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h2
    simp only [S_del, S_t1, Finset.mem_union, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · have := congrArg List.length h1; simp at this
    · have h2nd := congrArg (fun l : List (Fin (σ' + 1)) ↦ l[1]?) h1
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2nd
      have := congrArg Fin.val h2nd; simp [a₀, c] at this; omega
  have hd_2_t3a : Disjoint (S_del ∪ S_t1 ∪ S_t2) S_t3a := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
    simp only [S_del, S_t1, S_t2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at h1
    rcases h1 with (h1 | h1) | ⟨y, hy⟩
    · have := congrArg List.length h1; simp at this
    · have h0 := congrArg (fun l : List (Fin (σ' + 1)) ↦ l[0]?) h1
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      have := congrArg Fin.val h0; simp [a₀] at this; omega
    · have h0 := congrArg (fun l : List (Fin (σ' + 1)) ↦ l[0]?) hy
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      have := congrArg Fin.val h0; simp [a₀] at this; omega
  have hd_3a_t3b : Disjoint (S_del ∪ S_t1 ∪ S_t2 ∪ S_t3a) S_t3b := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_Icc] at he
    have hlen_ge : 3 ≤ ((⟨σ' - 2, by omega⟩ : Fin (σ' + 1)) ::
        (List.replicate e ⟨σ' - 1, by omega⟩ ++ [a₀])).length := by simp; omega
    simp only [S_del, S_t1, S_t2, S_t3a, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at h1
    rcases h1 with ((h1 | h1) | ⟨y, hy⟩) | ⟨i, hi⟩
    · rw [h1] at hlen_ge; simp at hlen_ge
    · rw [h1] at hlen_ge; simp at hlen_ge
    · rw [← hy] at hlen_ge; simp at hlen_ge
    · rw [← hi] at hlen_ge; simp at hlen_ge
  have hcard_t2 : S_t2.card = σ' := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by
      apply Fin.castSucc_injective σ'
      have h1 := congrArg (fun l : List (Fin (σ' + 1)) ↦ l[1]?) h
      simpa [c] using h1), Finset.card_univ, Fintype.card_fin]
  have hcard_t3a : S_t3a.card = σ' - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by
      ext; simpa using congrArg Fin.val (by simpa using h :
        (⟨x.1, by omega⟩ : Fin (σ' + 1)) = ⟨y.1, by omega⟩)), Finset.card_univ, Fintype.card_fin]
  have hcard_t3b : S_t3b.card = d - σ' := by
    rw [Finset.card_image_of_injective _ (fun e₁ e₂ h ↦ by
      simpa using congrArg List.length h), Nat.card_Icc]
    omega
  have hcard_union : (S_del ∪ S_t1 ∪ S_t2 ∪ S_t3a ∪ S_t3b).card = σ' + d + 1 := by
    rw [Finset.card_union_of_disjoint hd_3a_t3b, Finset.card_union_of_disjoint hd_2_t3a,
      Finset.card_union_of_disjoint hd_1_t2, Finset.card_union_of_disjoint hd_del_t1]
    simp only [S_del, S_t1, Finset.card_singleton, hcard_t2, hcard_t3a, hcard_t3b]
    omega
  have hlb : σ' + d + 1 ≤ (Z.minimalAbsentWords ∆ (Z ++ [a₀]).minimalAbsentWords).card :=
    hcard_union ▸ Finset.card_le_card hS_sub
  have hub : (Z.minimalAbsentWords ∆ (Z ++ [a₀]).minimalAbsentWords).card ≤ σ' + d + 1 := by
    have h := card_symmDiff_append_le Z a₀ (by omega); rwa [hZ_card, hZ_len] at h
  exact ⟨Z, a₀, hZ_len, hZ_card, le_antisymm hub hlb⟩

/-- Parameterized tightness construction for right extension when `2 ≤ σ' ≤ d` and
`σ' + 1 ≤ Fintype.card α`. -/
theorem exists_tight_extension_of_two_le (σ' d : ℕ) (hσ' : 2 ≤ σ') (hσ'd : σ' ≤ d)
    (hα : σ' + 1 ≤ Fintype.card α) :
    ∃ (Z : List α) (a : α),
      Z.length = d ∧ Z.toFinset.card = σ' ∧
      (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card = σ' + d + 1 := by
  obtain ⟨Z₀, a₀, hlen, hcard, hsymm⟩ := tight_extension_fin_two_le σ' d hσ' hσ'd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hα :
    Fintype.card (Fin (σ' + 1)) ≤ Fintype.card α)
  refine ⟨Z₀.map f, f a₀, by simpa using hlen, ?_, ?_⟩
  · have hmap : (Z₀.map f).toFinset = Z₀.toFinset.image f := by ext b; simp [List.mem_toFinset]
    rw [hmap, Finset.card_image_of_injective _ f.injective, hcard]
  · rw [← List.map_singleton, ← List.map_append,
      List.card_symmDiff_minimalAbsentWords_map_of_injective f.injective, hsymm]

/-- Tightness construction for length `1` (`σ' = 1`, `d = 1`) whenever `2 ≤ Fintype.card α`. -/
theorem exists_tight_extension_length_one (hα : 2 ≤ Fintype.card α) :
    ∃ (Z : List α) (a : α),
      Z.length = 1 ∧ Z.toFinset.card = 1 ∧
      (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card = 3 := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
  refine ⟨[a], b, rfl, by simp, ?_⟩
  have h1 : [b] ∈ ([a] : List α).minimalAbsentWords ∆ ([a, b] : List α).minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
    exact Or.inl ⟨List.isMinimalAbsentWord_singleton_iff.mpr (by simp [hab.symm]),
      fun h ↦ (List.isMinimalAbsentWord_singleton_iff.mp h) (by simp)⟩
  have h2 : [b, b] ∈ ([a] : List α).minimalAbsentWords ∆ ([a, b] : List α).minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
    refine Or.inr ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨?_, ⟨[a], [], rfl⟩,
      ⟨[a], [], rfl⟩⟩, fun h ↦ ?_⟩
    · rintro ⟨l, r, hlr⟩
      have hlen := congrArg List.length hlr
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl0; subst hr0
      simp only [List.nil_append, List.append_nil, List.cons.injEq] at hlr
      exact hab hlr.1.symm
    · have hb_in : b ∈ ([a] : List α) := h.mem_of_mem_of_two_le (by simp) (x := b) (by simp)
      simp [hab.symm] at hb_in
  have h3 : [b, a] ∈ ([a] : List α).minimalAbsentWords ∆ ([a, b] : List α).minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
    refine Or.inr ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨?_, ⟨[], [b], rfl⟩,
      ⟨[a], [], rfl⟩⟩, fun h ↦ ?_⟩
    · rintro ⟨l, r, hlr⟩
      have hlen := congrArg List.length hlr
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl0; subst hr0
      simp only [List.nil_append, List.append_nil, List.cons.injEq] at hlr
      exact hab hlr.1.symm
    · have hb_in : b ∈ ([a] : List α) := h.mem_of_mem_of_two_le (by simp) (x := b) (by simp)
      simp [hab.symm] at hb_in
  let S : Finset (List α) := {[b], [b, b], [b, a]}
  have hsub : S ⊆ ([a] : List α).minimalAbsentWords ∆ ([a, b] : List α).minimalAbsentWords := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcardS : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp [hab.symm]), Finset.card_singleton]
  have hlb : 3 ≤ (([a] : List α).minimalAbsentWords ∆ ([a, b] : List α).minimalAbsentWords).card :=
    hcardS ▸ Finset.card_le_card hsub
  have hub := card_symmDiff_append_le [a] b (by simp)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.card_singleton,
    List.length_cons, List.length_nil] at hub
  exact le_antisymm hub hlb

/-- Tightness of the `σ_{i,j} + d + 1` right-extension bound for every window length `1 ≤ d`
over any alphabet of size at least `3` (`σ_{i,j} + 1 ≤ Fintype.card α`). -/
theorem tight_extension_of_three_le_card (hα : 3 ≤ Fintype.card α) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (Z : List α) (a : α),
      Z.length = d ∧ Z.toFinset.card + 1 ≤ Fintype.card α ∧
      (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card = Z.toFinset.card + d + 1 := by
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨Z, a, hlen, hcard, hsymm⟩ :=
      exists_tight_extension_length_one (by omega : 2 ≤ Fintype.card α)
    exact ⟨Z, a, hlen, by omega, by omega⟩
  · obtain ⟨Z, a, hlen, hcard, hsymm⟩ :=
      exists_tight_extension_of_two_le 2 d (le_refl 2) (by omega) hα
    exact ⟨Z, a, hlen, by omega, by omega⟩

/-- Slice version of right-extension tightness for every length `1 ≤ d` over alphabets of size at
least `3`. -/
theorem tight_extension_subword_of_three_le_card (hα : 3 ≤ Fintype.card α) {d : ℕ} (hd : 1 ≤ d) :
    ∃ T : List α, d < T.length ∧ windowAlphaCard T 1 d + 1 ≤ Fintype.card α ∧
      ((subword T 1 d).minimalAbsentWords ∆ (subword T 1 (d + 1)).minimalAbsentWords).card =
        windowAlphaCard T 1 d + d + 1 := by
  obtain ⟨Z, a, hlen, hcard, hsymm⟩ := tight_extension_of_three_le_card hα hd
  have hsub1 : subword (Z ++ [a]) 1 d = Z := by
    rw [subword_of_le (Z ++ [a]) (le_refl 1) hd, window_def, List.drop_zero]
    have hd_sub : d - 1 + 1 = Z.length := by omega
    rw [hd_sub, List.take_left' rfl]
  have hsub2 : subword (Z ++ [a]) 1 (d + 1) = Z ++ [a] := by
    rw [subword_of_le (Z ++ [a]) (le_refl 1) (by omega), window_def, List.drop_zero,
      List.take_of_length_le (by simp [hlen])]
  refine ⟨Z ++ [a], by simp [hlen], ?_, ?_⟩
  · rwa [windowAlphaCard_def, hsub1]
  · rwa [windowAlphaCard_def, hsub1, hsub2]

/-- Full-alphabet slice witness for right-extension tightness when `2 ≤ σ' ≤ d` and
`σ' + 1 ≤ Fintype.card α`. -/
theorem tight_extension_subword_of_two_le (σ' d : ℕ) (hσ' : 2 ≤ σ') (hσ'd : σ' ≤ d)
    (hα : σ' + 1 ≤ Fintype.card α) :
    ∃ T : List α, d < T.length ∧ T.toFinset.card = Fintype.card α ∧
      windowAlphaCard T 1 d = σ' ∧
      ((subword T 1 d).minimalAbsentWords ∆ (subword T 1 (d + 1)).minimalAbsentWords).card =
        σ' + d + 1 := by
  obtain ⟨Z, a, hlen, hcard, hsymm⟩ := exists_tight_extension_of_two_le σ' d hσ' hσ'd hα
  let T : List α := (Z ++ [a]) ++ Finset.univ.toList
  have hd : 1 ≤ d := by omega
  have hsub1 : subword T 1 d = Z := by
    rw [subword_of_le T (le_refl 1) hd, window_def, List.drop_zero]
    simp only [T, List.append_assoc]
    have hd_sub : d - 1 + 1 = Z.length := by omega
    rw [hd_sub, List.take_left' rfl]
  have hsub2 : subword T 1 (d + 1) = Z ++ [a] := by
    rw [subword_of_le T (le_refl 1) (by omega), window_def, List.drop_zero]
    have hd_sub : d + 1 - 1 + 1 = (Z ++ [a]).length := by simp [hlen]
    rw [hd_sub, List.take_left' rfl]
  have hT_finset : T.toFinset = Finset.univ := by
    ext x
    simp [T]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · simp only [T, List.length_append, List.length_singleton, hlen]
    omega
  · rw [hT_finset, Finset.card_univ]
  · rw [windowAlphaCard_def, hsub1, hcard]
  · rw [hsub1, hsub2, hsymm]

/-- Full-alphabet slice witness for right-extension tightness of length `1` (`σ' = 1`, `d = 1`)
whenever `2 ≤ Fintype.card α`. -/
theorem tight_extension_subword_length_one (hα : 2 ≤ Fintype.card α) :
    ∃ T : List α, 1 < T.length ∧ T.toFinset.card = Fintype.card α ∧
      windowAlphaCard T 1 1 = 1 ∧
      ((subword T 1 1).minimalAbsentWords ∆ (subword T 1 2).minimalAbsentWords).card = 3 := by
  obtain ⟨Z, a, hlen, hcard, hsymm⟩ := exists_tight_extension_length_one hα
  let T : List α := (Z ++ [a]) ++ Finset.univ.toList
  have hsub1 : subword T 1 1 = Z := by
    rw [subword_of_le T (le_refl 1) (le_refl 1), window_def, List.drop_zero]
    simp only [T, List.append_assoc]
    have hd_sub : 1 - 1 + 1 = Z.length := by omega
    rw [hd_sub, List.take_left' rfl]
  have hsub2 : subword T 1 2 = Z ++ [a] := by
    rw [subword_of_le T (le_refl 1) (by omega), window_def, List.drop_zero]
    have hd_sub : 2 - 1 + 1 = (Z ++ [a]).length := by simp [hlen]
    rw [hd_sub, List.take_left' rfl]
  have hT_finset : T.toFinset = Finset.univ := by
    ext x
    simp [T]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · simp only [T, List.length_append, List.length_singleton, hlen]
    omega
  · rw [hT_finset, Finset.card_univ]
  · rw [windowAlphaCard_def, hsub1, hcard]
  · rw [hsub1, hsub2, hsymm]

/-- Concrete joint-hypothesis non-vacuity witness instantiating
`tight_extension_subword_of_three_le_card` on `Fin 3` with `d = 2`. -/
theorem tight_extension_witness_fin3 :
    ∃ T : List (Fin 3), 2 < T.length ∧ windowAlphaCard T 1 2 + 1 ≤ Fintype.card (Fin 3) ∧
      ((subword T 1 2).minimalAbsentWords ∆ (subword T 1 3).minimalAbsentWords).card =
        windowAlphaCard T 1 2 + 2 + 1 :=
  tight_extension_subword_of_three_le_card (α := Fin 3) (by decide) (by decide)

/-- Tightness of Corollary 1's `σ_{i,j+1} + d` bound in the fresh-letter regime (`a ∉ Z`, so
`(Z ++ [a]).toFinset.card = Z.toFinset.card + 1`) for every `d ≥ 1` and `3 ≤ Fintype.card α`. -/
theorem tight_extension_succ_alpha_of_three_le_card (hα : 3 ≤ Fintype.card α) {d : ℕ}
    (hd : 1 ≤ d) :
    ∃ (Z : List α) (a : α),
      Z.length = d ∧ a ∉ Z ∧
      (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card =
        (Z ++ [a]).toFinset.card + d := by
  obtain ⟨Z, a, hlen, _, hsymm⟩ := tight_extension_of_three_le_card hα hd
  have hle := card_symmDiff_append_le_succ_alpha Z a (by omega)
  have hfin : (Z ++ [a]).toFinset = insert a Z.toFinset := by
    ext x
    simp [List.mem_toFinset]
  have ha : a ∉ Z := by
    intro hmem
    rw [hfin, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hmem), hlen] at hle
    omega
  refine ⟨Z, a, hlen, ha, ?_⟩
  rw [hfin, Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using ha)]
  omega

/-- Slice version of Corollary 1 tightness in the fresh-letter regime
(`windowAlphaCard T 1 (d + 1) = windowAlphaCard T 1 d + 1`) for every `d ≥ 1` when
`3 ≤ Fintype.card α`. -/
theorem tight_extension_subword_succ_right_next_of_three_le_card (hα : 3 ≤ Fintype.card α)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ T : List α, d < T.length ∧
      windowAlphaCard T 1 (d + 1) = windowAlphaCard T 1 d + 1 ∧
      ((subword T 1 d).minimalAbsentWords ∆ (subword T 1 (d + 1)).minimalAbsentWords).card =
        windowAlphaCard T 1 (d + 1) + d := by
  obtain ⟨Z, a, hlen, ha, hsymm⟩ := tight_extension_succ_alpha_of_three_le_card hα hd
  have hsub1 : subword (Z ++ [a]) 1 d = Z := by
    rw [subword_of_le (Z ++ [a]) (le_refl 1) hd, window_def, List.drop_zero]
    have hd_sub : d - 1 + 1 = Z.length := by omega
    rw [hd_sub, List.take_left' rfl]
  have hsub2 : subword (Z ++ [a]) 1 (d + 1) = Z ++ [a] := by
    rw [subword_of_le (Z ++ [a]) (le_refl 1) (by omega), window_def, List.drop_zero,
      List.take_of_length_le (by simp [hlen])]
  have hfin : (Z ++ [a]).toFinset = insert a Z.toFinset := by
    ext x
    simp [List.mem_toFinset]
  refine ⟨Z ++ [a], by simp [hlen], ?_, ?_⟩
  · rw [windowAlphaCard_def, windowAlphaCard_def, hsub1, hsub2, hfin,
      Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using ha)]
  · rw [windowAlphaCard_def, hsub1, hsub2, hsymm]

end ExtensionTightness

end Papers.arxiv_2105_08496
