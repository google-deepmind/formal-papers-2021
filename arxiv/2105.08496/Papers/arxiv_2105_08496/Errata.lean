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
import Papers.arxiv_2105_08496.ExtensionBounds

/-!
# Formalization Note Counterexamples for Minimal Absent Words in a Sliding Window

This module formalizes counterexamples to two parameter/tightness claims in Akagi et al.,
*Combinatorics of minimal absent words for a sliding window* (`arXiv:2105.08496`), under standard
Lean axioms:

* **Counterexample to the proof witness in Theorem 1 (`maw.tex:166–188`)**:
  The proof of Theorem 1 (`maw.tex:152–188`) asserts that for every `1 ≤ σ_{1,d} ≤ d`
  with `σ_{1,d} + 1 ≤ σ`, there exist a string `Z` of length `d` over `σ_{1,d}` distinct letters
  and a character `a` attaining `|MAW(Z) ∆ MAW(Z ++ [a])| = σ_{1,d} + d + 1`. When
  `σ_{1,d} = 1` and `d ≥ 2` (in particular for `σ = 3`, `d = 2`), every unary string `Z` of
  length `d` and every character `a` satisfy `|MAW(Z) ∆ MAW(Z ++ [a])| ≤ 3 < 1 + d + 1`.
* **Counterexample to full-alphabet tightness in Corollary 1 (`maw.tex:265–269`,
  commented out in `v2`)**:
  Earlier versions of Corollary 1 asserted that `|MAW(S) ∆ MAW(S ++ [a])| ≤ σ_{i,j+1} + d` is
  tight when `σ ≥ 3` and `σ_{i,j} = σ`. Whenever `a ∈ S` and `d ≥ 2` (in particular whenever
  `σ ≥ 3` and `σ_{i,j} = σ`), no length-`2` word belongs to `addedType3 S a`, forcing
  `|MAW(S) ∆ MAW(S ++ [a])| ≤ σ_{i,j+1} + d - 1 < σ_{i,j+1} + d`.

## Main declarations

* `Papers.arxiv_2105_08496.erratum_extension_total_unary_counterexample`: general refutation of
  the `σ_{1,d} = 1`, `d ≥ 2` tightness witness claim in the proof of
  Theorem 1.
* `Papers.arxiv_2105_08496.erratum_extension_total_fin3_d2`: concrete `Fin 3`, `d = 2`
  refutation of the `σ_{1,d} = 1` witness claim.
* `Papers.arxiv_2105_08496.erratum_extension_total_fin3_d2_witness`: explicit non-vacuity
  witness (`Z = [0, 0]`, `a = 1`) attaining cardinality `3 < 4`.
* `Papers.arxiv_2105_08496.erratum_col_extension_total_full_alpha_refutation`,
  `Papers.arxiv_2105_08496.erratum_col_extension_total_subword_refutation`: general refutation
  showing strict inequality `< σ_{i,j+1} + d` whenever `σ ≥ 3` and `σ_{i,j} = σ`.
* `Papers.arxiv_2105_08496.erratum_col_extension_total_fin3_witness`: concrete `Fin 3` witness
  (`S = [0, 1, 2]`, `a = 0`) satisfying `S.toFinset.card = 3` and strict inequality `< 6`.

## Source correspondence

Documents the proof-boundary parameter claim in `maw.tex`
(proof of Theorem 1, lines 166–188) and the full-alphabet tightness claim
associated with Corollary 1 (`maw.tex`, lines 265–269, commented out in `v2`).
-/

public section

namespace Papers.arxiv_2105_08496

open scoped symmDiff

section ExtensionTotalCounterexample

private theorem not_mem_dropLast_of_infix_replicate_append {α : Type*} {a b : α} (hab : a ≠ b)
    {d : ℕ} {v : List α} (hv : v <:+: List.replicate d b ++ [a]) : a ∉ v.dropLast := by
  intro ha
  obtain ⟨l, r, hlr⟩ := hv
  cases v using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton v' z =>
    simp only [List.dropLast_concat] at ha
    obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem ha
    have heq : (l ++ v₁) ++ a :: (v₂ ++ z :: r) = List.replicate d b ++ [a] := by
      simpa [List.append_assoc] using hlr
    have hlen : (l ++ v₁).length + 1 + (v₂ ++ z :: r).length = d + 1 := by
      have h := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate] at h ⊢
      omega
    have hi : (l ++ v₁).length < d := by
      have hpos : 0 < (v₂ ++ z :: r).length := by simp
      simp only [List.length_append, List.length_cons] at hlen hpos ⊢
      omega
    have hget := congrArg (fun xs : List α ↦ xs[(l ++ v₁).length]?) heq
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
    rw [List.getElem?_append_left (by simpa [List.length_replicate] using hi)] at hget
    rw [List.getElem?_eq_getElem (by simpa [List.length_replicate] using hi)] at hget
    rw [List.getElem_replicate] at hget
    exact hab (Option.some.inj hget)

private theorem infix_replicate_append_of_le {α : Type*} (a b : α) {k d : ℕ} (hkd : k ≤ d) :
    List.replicate k b ++ [a] <:+: List.replicate d b ++ [a] := by
  have hrep : List.replicate d b = List.replicate (d - k) b ++ List.replicate k b := by
    rw [← List.replicate_add, Nat.sub_add_cancel hkd]
  rw [hrep, List.append_assoc]
  exact (List.suffix_append _ _).isInfix

private theorem infix_of_infix_append_singleton_of_not_mem {α : Type*} {S v : List α} {a : α}
    (hv : v <:+: S ++ [a]) (ha : a ∉ v) : v <:+: S := by
  obtain ⟨l, r, hlr⟩ := hv
  cases r using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil] at hlr
    cases v using List.reverseRecOn with
    | nil => exact List.nil_infix
    | append_singleton v' c =>
      have hrev := congrArg List.reverse hlr
      simp only [← List.append_assoc, List.reverse_append, List.reverse_singleton,
        List.singleton_append] at hrev
      have hca : c = a := (List.cons.inj hrev).1
      exact absurd (by simp [hca]) ha
  | append_singleton r' c =>
    have hdrop := congrArg List.dropLast hlr
    simp only [← List.append_assoc, List.dropLast_concat] at hdrop
    exact ⟨l, r', hdrop⟩

private theorem eq_replicate_of_toFinset_card_eq_one {α : Type*} [DecidableEq α] {Z : List α}
    (hcard : Z.toFinset.card = 1) : ∃ b : α, Z = List.replicate Z.length b := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  refine ⟨b, List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩⟩
  have hxb : x ∈ Z.toFinset := List.mem_toFinset.mpr hx
  rw [hb, Finset.mem_singleton] at hxb
  exact hxb

private theorem card_symmDiff_replicate_self {α : Type*} [Fintype α] [DecidableEq α]
    (d : ℕ) (b : α) :
    ((List.replicate d b).minimalAbsentWords ∆
      (List.replicate d b ++ [b]).minimalAbsentWords).card ≤ 2 := by
  let S := List.replicate d b
  have hdel : deletedMaws S b ⊆ {List.replicate (d + 1) b} := by
    intro w hw
    rw [mem_deletedMaws] at hw
    have hdrop : w.drop 1 <:+: S ++ [b] :=
      (List.isMinimalAbsentWord_iff_drop_dropLast.mp hw.1).2.1.trans
        (List.prefix_append S [b]).isInfix
    have hdl : w.dropLast <:+: S ++ [b] :=
      (List.isMinimalAbsentWord_iff_drop_dropLast.mp hw.1).2.2.trans
        (List.prefix_append S [b]).isInfix
    have hwin : w <:+: S ++ [b] := by
      by_contra hnot
      exact hw.2 (List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨hnot, hdrop, hdl⟩)
    have hmem_b : ∀ x ∈ w, x = b := by
      intro x hx
      have hx_in : x ∈ S ++ [b] := hwin.subset hx
      simp only [S, List.mem_append, List.mem_replicate, List.mem_singleton] at hx_in
      rcases hx_in with ⟨_, rfl⟩ | rfl <;> rfl
    have hlen_le : w.length ≤ d + 1 := by
      have hle := hwin.length_le
      simpa [S, List.length_replicate] using hle
    have hlen_gt : d < w.length := by
      by_contra hle
      have hle' : w.length ≤ d := Nat.le_of_not_lt hle
      have hw_rep : w = List.replicate w.length b := List.eq_replicate_iff.mpr ⟨rfl, hmem_b⟩
      have hw_in : w <:+: S := by
        rw [hw_rep]
        have hrep : List.replicate d b =
            List.replicate w.length b ++ List.replicate (d - w.length) b := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle']
        exact ⟨[], List.replicate (d - w.length) b, by simp [S, hrep]⟩
      exact hw.1.not_infix hw_in
    have hlen_eq : w.length = d + 1 := by omega
    rw [Finset.mem_singleton]
    exact List.eq_replicate_iff.mpr ⟨hlen_eq, hmem_b⟩
  have hadd : addedMaws S b ⊆ {List.replicate (d + 2) b} := by
    intro w hw
    have htwo := two_le_length_of_mem_addedMaws hw
    rw [mem_addedMaws] at hw
    have hmem_b : ∀ x ∈ w, x = b := by
      intro x hx
      have hx_in := hw.1.mem_of_mem_of_two_le htwo hx
      simp only [S, List.mem_append, List.mem_replicate, List.mem_singleton] at hx_in
      rcases hx_in with ⟨_, rfl⟩ | rfl <;> rfl
    have hrep_S : S ++ [b] = List.replicate (d + 1) b := by
      simpa [S] using (List.replicate_succ' (n := d) (a := b)).symm
    have hlen_gt : d + 1 < w.length := by
      by_contra hle
      have hle' : w.length ≤ d + 1 := Nat.le_of_not_lt hle
      have hw_rep : w = List.replicate w.length b := List.eq_replicate_iff.mpr ⟨rfl, hmem_b⟩
      have hw_in : w <:+: S ++ [b] := by
        rw [hw_rep, hrep_S]
        have hrep : List.replicate (d + 1) b =
            List.replicate w.length b ++ List.replicate (d + 1 - w.length) b := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle']
        exact ⟨[], List.replicate (d + 1 - w.length) b, by simp [hrep]⟩
      exact hw.1.not_infix hw_in
    have hlen_le : w.length ≤ d + 2 := by
      have hle := hw.1.length_le_succ
      simpa [S, List.length_replicate] using hle
    have hlen_eq : w.length = d + 2 := by omega
    rw [Finset.mem_singleton]
    exact List.eq_replicate_iff.mpr ⟨hlen_eq, hmem_b⟩
  rw [card_symmDiff_append_eq]
  have h1 : (deletedMaws S b).card ≤ 1 := (Finset.card_le_card hdel).trans (by simp)
  have h2 : (addedMaws S b).card ≤ 1 := (Finset.card_le_card hadd).trans (by simp)
  dsimp only [S] at h1 h2
  omega

private theorem card_symmDiff_replicate_ne {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} (hd : 1 ≤ d) {a b : α} (hab : a ≠ b) :
    ((List.replicate d b).minimalAbsentWords ∆
      (List.replicate d b ++ [a]).minimalAbsentWords).card ≤ 3 := by
  let S := List.replicate d b
  have hdel : deletedMaws S a ⊆ {[a]} := by
    intro w hw
    rw [mem_deletedMaws] at hw
    have hdrop : w.drop 1 <:+: S ++ [a] :=
      (List.isMinimalAbsentWord_iff_drop_dropLast.mp hw.1).2.1.trans
        (List.prefix_append S [a]).isInfix
    have hdl : w.dropLast <:+: S ++ [a] :=
      (List.isMinimalAbsentWord_iff_drop_dropLast.mp hw.1).2.2.trans
        (List.prefix_append S [a]).isInfix
    have hwin : w <:+: S ++ [a] := by
      by_contra hnot
      exact hw.2 (List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨hnot, hdrop, hdl⟩)
    have hlen_lt : w.length < 2 := by
      by_contra htwo
      have htwo' : 2 ≤ w.length := Nat.le_of_not_lt htwo
      have ha_notin : a ∉ w := by
        intro ha
        have haS := hw.1.mem_of_mem_of_two_le htwo' ha
        exact hab (List.mem_replicate.mp haS).2
      exact hw.1.not_infix (infix_of_infix_append_singleton_of_not_mem hwin ha_notin)
    have hpos := hw.1.length_pos
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (by omega : w.length = 1)
    have hc_in : c ∈ S ++ [a] := hwin.subset (by simp)
    have hc_notin : c ∉ S := (List.isMinimalAbsentWord_singleton_iff.mp hw.1)
    simp only [S, List.mem_append, List.mem_replicate, List.mem_singleton] at hc_in
    rcases hc_in with ⟨_, rfl⟩ | rfl
    · exact absurd (List.mem_replicate.mpr ⟨by omega, rfl⟩) hc_notin
    · simp
  have hadd : addedMaws S a ⊆ {[a, a], [a, b]} := by
    intro w hw
    have htwo := two_le_length_of_mem_addedMaws hw
    rw [mem_addedMaws] at hw
    obtain ⟨x, y, u, rfl, huy, hxu⟩ := hw.1.exists_cons_append_of_two_le htwo
    have hnot_both : ¬ (u ++ [y] <:+: S ∧ x :: u <:+: S) := by
      rintro ⟨h1, h2⟩
      have hnin : ¬ (x :: (u ++ [y])) <:+: S :=
        fun hin ↦ hw.1.not_infix (hin.trans (List.prefix_append S [a]).isInfix)
      exact hw.2 (List.isMinimalAbsentWord_cons_append_iff.mpr ⟨hnin, h1, h2⟩)
    have hu_nil : u = [] := by
      by_contra hu_ne
      have ha_notin_u : a ∉ u := by
        have h := not_mem_dropLast_of_infix_replicate_append hab huy
        simpa using h
      have hu_in_S : u <:+: S :=
        infix_of_infix_append_singleton_of_not_mem
          ((List.prefix_append u [y]).isInfix.trans huy) ha_notin_u
      have hu_b : ∀ c ∈ u, c = b := fun c hc ↦ (List.mem_replicate.mp (hu_in_S.subset hc)).2
      have hx_ne_a : x ≠ a := by
        have h := not_mem_dropLast_of_infix_replicate_append hab hxu
        intro hxa
        apply h
        cases u using List.reverseRecOn with
        | nil => exact absurd rfl hu_ne
        | append_singleton u' z =>
          have hdl : (x :: (u' ++ [z])).dropLast = x :: u' := by
            rw [← List.cons_append, List.dropLast_concat]
          rw [hdl, hxa]
          simp
      have hx_in : x ∈ S ++ [a] := hxu.subset (by simp)
      simp only [S, List.mem_append, List.mem_replicate, List.mem_singleton] at hx_in
      have hx_b : x = b := by
        rcases hx_in with ⟨_, rfl⟩ | rfl
        · rfl
        · exact absurd rfl hx_ne_a
      have hxu_b : ∀ c ∈ x :: u, c = b := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hcu
        · exact hx_b
        · exact hu_b c hcu
      have hxu_in_S : x :: u <:+: S :=
        infix_of_infix_append_singleton_of_not_mem hxu fun ha ↦ hab (hxu_b a ha)
      have hnot_uy : ¬ (u ++ [y] <:+: S) := fun h ↦ hnot_both ⟨h, hxu_in_S⟩
      have ha_in_uy : a ∈ u ++ [y] := by
        by_contra ha_notin
        exact hnot_uy (infix_of_infix_append_singleton_of_not_mem huy ha_notin)
      have hy_a : y = a := by
        rcases List.mem_append.mp ha_in_uy with ha_u | ha_y
        · exact absurd ha_u ha_notin_u
        · exact (List.mem_singleton.mp ha_y).symm
      have hlen_le : u.length + 1 ≤ d := by
        have hle := hxu_in_S.length_le
        simpa [S, List.length_replicate] using hle
      have hxu_rep : x :: u = List.replicate (u.length + 1) b :=
        List.eq_replicate_iff.mpr ⟨by simp, hxu_b⟩
      have hw_eq : x :: (u ++ [y]) = List.replicate (u.length + 1) b ++ [a] := by
        rw [← List.cons_append, hxu_rep, hy_a]
      have hw_in : x :: (u ++ [y]) <:+: S ++ [a] := by
        rw [hw_eq]
        exact infix_replicate_append_of_le a b hlen_le
      exact hw.1.not_infix hw_in
    subst hu_nil
    simp only [List.nil_append] at huy hxu hw
    have hy_in : y ∈ S ++ [a] := huy.subset (by simp)
    have hx_in : x ∈ S ++ [a] := hxu.subset (by simp)
    simp only [S, List.mem_append, List.mem_replicate, List.mem_singleton] at hx_in hy_in
    have hb_in_S : b ∈ S := List.mem_replicate.mpr ⟨by omega, rfl⟩
    have hx_a : x = a := by
      rcases hx_in with ⟨_, hxb⟩ | hxa
      · rw [hxb] at hw hnot_both
        rcases hy_in with ⟨_, hyb⟩ | hya
        · rw [hyb] at hnot_both
          exfalso
          exact hnot_both ⟨(List.singleton_infix_iff b S).mpr hb_in_S,
            (List.singleton_infix_iff b S).mpr hb_in_S⟩
        · rw [hya] at hw
          exfalso
          have hba : ([b, a] : List α) <:+: S ++ [a] := by
            simpa [List.replicate_one] using infix_replicate_append_of_le a b hd
          exact hw.1.not_infix hba
      · exact hxa
    subst hx_a
    rcases hy_in with ⟨_, hyb⟩ | hya
    · rw [hyb]
      simp
    · rw [hya]
      simp
  rw [card_symmDiff_append_eq]
  have h1 : (deletedMaws S a).card ≤ 1 := (Finset.card_le_card hdel).trans (by simp)
  have h2 : (addedMaws S a).card ≤ 2 := (Finset.card_le_card hadd).trans Finset.card_le_two
  dsimp only [S] at h1 h2
  omega

/-- For any `d ≥ 2`, any finite alphabet `α`, any unary string `Z : List α` of length `d`
(`Z.toFinset.card = 1`), and any letter `a : α`, the symmetric difference satisfies
`#(MAW(Z) ∆ MAW(Z ++ [a])) ≤ 3 < Z.toFinset.card + Z.length + 1`, refuting the existence of a
tightness witness when `Z.toFinset.card = 1` and `2 ≤ Z.length`. -/
theorem erratum_extension_total_unary_counterexample {α : Type*} [Fintype α] [DecidableEq α]
    (d : ℕ) (hd : 2 ≤ d) (Z : List α) (hlen : Z.length = d) (halpha : Z.toFinset.card = 1)
    (a : α) :
    (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card ≤ 3 ∧
      (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card <
        Z.toFinset.card + Z.length + 1 := by
  obtain ⟨b, hb⟩ := eq_replicate_of_toFinset_card_eq_one halpha
  rw [hlen] at hb
  have hle : (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card ≤ 3 := by
    rw [hb]
    by_cases hab : a = b
    · rw [hab]
      exact (card_symmDiff_replicate_self d b).trans (by omega)
    · exact card_symmDiff_replicate_ne (by omega : 1 ≤ d) hab
  exact ⟨hle, by omega⟩

/-- Concrete `Fin 3`, `d = 2` refutation showing every unary `Z : List (Fin 3)` of length `2`
and every `a : Fin 3` satisfy `#(MAW(Z) ∆ MAW(Z ++ [a])) ≤ 3 < Z.toFinset.card + Z.length + 1`. -/
theorem erratum_extension_total_fin3_d2 (Z : List (Fin 3)) (hlen : Z.length = 2)
    (halpha : Z.toFinset.card = 1) (a : Fin 3) :
    (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card ≤ 3 ∧
      (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card <
        Z.toFinset.card + Z.length + 1 :=
  erratum_extension_total_unary_counterexample 2 (le_refl 2) Z hlen halpha a

/-- Concrete witness `Z = [0, 0]`, `a = 1` over `Fin 3` showing non-vacuity and exact cardinality
`3 < 4` for `erratum_extension_total_fin3_d2`. -/
theorem erratum_extension_total_fin3_d2_witness :
    let Z : List (Fin 3) := [0, 0]
    let a : Fin 3 := 1
    Z.length = 2 ∧ Z.toFinset.card = 1 ∧
      (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card = 3 ∧
      (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card <
        Z.toFinset.card + Z.length + 1 := by
  intro Z a
  have hbound := erratum_extension_total_fin3_d2 Z rfl (by decide) a
  have h1 : ([1] : List (Fin 3)) ∈ Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
      List.isMinimalAbsentWord_iff_drop_dropLast, List.isMinimalAbsentWord_iff_drop_dropLast]
    left
    decide
  have h10 : ([1, 0] : List (Fin 3)) ∈ Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
      List.isMinimalAbsentWord_iff_drop_dropLast, List.isMinimalAbsentWord_iff_drop_dropLast]
    right
    decide
  have h11 : ([1, 1] : List (Fin 3)) ∈ Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
      List.isMinimalAbsentWord_iff_drop_dropLast, List.isMinimalAbsentWord_iff_drop_dropLast]
    right
    decide
  have hsub : ({[1], [1, 0], [1, 1]} : Finset (List (Fin 3))) ⊆
      Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact h1
    · exact h10
    · exact h11
  have hcard_ge : 3 ≤ (Z.minimalAbsentWords ∆ (Z ++ [a]).minimalAbsentWords).card := by
    have hc := Finset.card_le_card hsub
    have h3 : ({[1], [1, 0], [1, 1]} : Finset (List (Fin 3))).card = 3 := by decide
    omega
  have halpha : Z.toFinset.card = 1 := by decide
  refine ⟨rfl, halpha, by omega, hbound.2⟩

end ExtensionTotalCounterexample

section ExtensionCorollaryTightnessRefutation

/-- Refutation of full-alphabet tightness for Corollary 1 (`maw.tex:265–269`):
whenever `3 ≤ Fintype.card α` and `S : List α` uses the entire alphabet
(`S.toFinset.card = Fintype.card α`, i.e., `σ' = σ`), every extension `S ++ [a]` has
`2 ≤ S.length`, `(S ++ [a]).toFinset.card = Fintype.card α`, and strictly fewer than
`(S ++ [a]).toFinset.card + S.length` changed minimal absent words. -/
theorem erratum_col_extension_total_full_alpha_refutation {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 3 ≤ Fintype.card α) {S : List α} (hfull : S.toFinset.card = Fintype.card α) (a : α) :
    2 ≤ S.length ∧ (S ++ [a]).toFinset.card = Fintype.card α ∧
      (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card ≤
        (S ++ [a]).toFinset.card + S.length - 1 ∧
      (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card <
        (S ++ [a]).toFinset.card + S.length := by
  have huniv : S.toFinset = Finset.univ := Finset.eq_univ_of_card _ hfull
  have ha : a ∈ S := List.mem_toFinset.mp (by rw [huniv]; exact Finset.mem_univ a)
  have hlen_le : S.toFinset.card ≤ S.length := List.toFinset_card_le S
  have hlen : 2 ≤ S.length := by omega
  have hfin : (S ++ [a]).toFinset = S.toFinset := by
    ext x
    simp [List.mem_toFinset, ha]
  have hlt := card_symmDiff_append_lt_succ_alpha_of_mem ha hlen
  refine ⟨hlen, by rw [hfin, hfull], hlt.1, hlt.2⟩

/-- Slice version: whenever `3 ≤ Fintype.card α`, `1 ≤ i ≤ j < T.length`, and
`windowAlphaCard T i j = Fintype.card α` (`σ_{i,j} = σ`), the Corollary 1 upper bound
`windowAlphaCard T i (j + 1) + (j - i + 1)` is never attained. -/
theorem erratum_col_extension_total_subword_refutation {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 3 ≤ Fintype.card α) (T : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < T.length)
    (hfull : windowAlphaCard T i j = Fintype.card α) :
    windowAlphaCard T i (j + 1) = Fintype.card α ∧
      ((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords).card ≤
        windowAlphaCard T i (j + 1) + (j - i + 1) - 1 ∧
      ((subword T i j).minimalAbsentWords ∆ (subword T i (j + 1)).minimalAbsentWords).card <
        windowAlphaCard T i (j + 1) + (j - i + 1) := by
  rw [windowAlphaCard_def] at hfull
  have href := erratum_col_extension_total_full_alpha_refutation hα hfull T[j]
  have hlen : (subword T i j).length = j - i + 1 := length_subword hi hij hj.le
  rw [hlen] at href
  rw [windowAlphaCard_def, subword_succ_right hi hij hj]
  exact ⟨href.2.1, href.2.2.1, href.2.2.2⟩

/-- Concrete `Fin 3` witness (`S = [0, 1, 2]`, `a = 0`) satisfying `S.toFinset.card = 3` and
attaining `#(MAW(S) ∆ MAW(S ++ [a])) < 6 = (S ++ [a]).toFinset.card + S.length`. -/
theorem erratum_col_extension_total_fin3_witness :
    let S : List (Fin 3) := [0, 1, 2]
    let a : Fin 3 := 0
    S.length = 3 ∧ S.toFinset.card = Fintype.card (Fin 3) ∧
      2 ≤ (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card ∧
      (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card <
        (S ++ [a]).toFinset.card + S.length := by
  intro S a
  have href := erratum_col_extension_total_full_alpha_refutation
    (α := Fin 3) (by decide) (by decide : S.toFinset.card = Fintype.card (Fin 3)) a
  have h20 : ([2, 0] : List (Fin 3)) ∈ S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
      List.isMinimalAbsentWord_iff_drop_dropLast, List.isMinimalAbsentWord_iff_drop_dropLast]
    left
    decide
  have h201 : ([2, 0, 1] : List (Fin 3)) ∈
      S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
      List.isMinimalAbsentWord_iff_drop_dropLast, List.isMinimalAbsentWord_iff_drop_dropLast]
    right
    decide
  have hsub : ({[2, 0], [2, 0, 1]} : Finset (List (Fin 3))) ⊆
      S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact h20
    · exact h201
  have hcard_ge : 2 ≤ (S.minimalAbsentWords ∆ (S ++ [a]).minimalAbsentWords).card := by
    have hc := Finset.card_le_card hsub
    have h2 : ({[2, 0], [2, 0, 1]} : Finset (List (Fin 3))).card = 2 := by decide
    omega
  exact ⟨rfl, by decide, hcard_ge, href.2.2.2⟩

end ExtensionCorollaryTightnessRefutation

end Papers.arxiv_2105_08496
