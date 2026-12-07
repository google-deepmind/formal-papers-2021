module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. Gray, Nik Ruškuc, "ON GROUPS OF
   UNITS OF SPECIAL AND ONE-RELATOR INVERSE MONOIDS", arXiv:2103.02995v2,
   https://arxiv.org/abs/2103.02995, DOI: https://doi.org/10.1017/s1474748023000439. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02995.FreeSplitSubst
public import Papers.arxiv_2103_02995.PrivateMarkers

import PaperLib.GroupTheory.OneRelator.Magnus
import PaperLib.GroupTheory.OneRelator.MagnusHelpers
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.PresentedGroup

/-!
# Section 3 (Part 2B-3): Omitted-Generator Reduction for Theorem 3.8

Formalizes the free-product normal-form injectivity lemma for subgroup substitutions and extends
the full-support private-marker theorem (`PrivateMarkers.lean`, `arXiv:2103.02995v2`) to arbitrary
relator supports (where some generators of `β` may be omitted from `cyclicallyReduce r`) whenever
the relator does not collapse all private markers on its support.

## Main declarations

- `freeForSubstitutionFreeGroup_of_private_markers_of_mem_cyclicallyReduce_lift`: general
  private-marker theorem for `{r}` when either `r = 1` or some support marker survives in
  `cyclicallyReduce (FreeGroup.lift p r)`.
- `freeForSubstitutionFreeGroup_of_private_markers_of_nontrivial_support`: unconditional statement
  when `cyclicallyReduce r` involves at least two distinct generators of `β`.
- `freeForSubstitutionFreeGroup_of_private_markers_of_mem_cyclicallyReduce`,
  `freeForOneRelator_of_private_markers_mem_cyclicallyReduce`,
  `freeForOneRelator_of_private_markers_cyclicallyReduce`: unconditional `FreeForOneRelator` when
  private markers survive cyclic reduction of each `p i` (in particular when each `p i` is
  cyclically reduced).

## Source correspondence

- Theorem 3.8 (`main.tex` L1130–1139, `arXiv:2103.02995v2`),
  extending the inductive step to generators omitted by `r` via Magnus's Freiheitssatz and normal
  forms in `G₀ ∗ F_{β₂}` (see Lemma 3.10 and `PrivateMarkers.lean` for the
  single-support non-cyclically-reduced boundary case).
-/

public section

namespace Papers.arxiv_2103_02995

open scoped Monoid.Coprod

universe u v

/-! ## 1. Normal Forms in Two-Factor Free Products and Subgroup Substitutions -/

private abbrev boolFam (A B : Type u) : Bool → Type u := Bool.rec A B

@[instance_reducible]
private def instGroupBoolFam {A B : Type u} [Group A] [Group B] (b : Bool) :
    Group (boolFam A B b) :=
  Bool.rec (motive := fun b ↦ Group (boolFam A B b)) ‹Group A› ‹Group B› b

attribute [local instance] instGroupBoolFam

private def coprodEquivCoprodIBool (A B : Type u) [Group A] [Group B] :
    (A ∗ B) ≃* Monoid.CoprodI (boolFam A B) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (Monoid.CoprodI.of (M := boolFam A B) (i := false))
      (Monoid.CoprodI.of (M := boolFam A B) (i := true)))
    (Monoid.CoprodI.lift (M := boolFam A B) (Bool.rec Monoid.Coprod.inl Monoid.Coprod.inr))
    (Monoid.Coprod.hom_ext
      (by ext x; simp) (by ext y; simp))
    (Monoid.CoprodI.ext_hom _ _ (Bool.rec (by ext x; simp) (by ext y; simp)))

private lemma coprodEquivCoprodIBool_symm_of_false {A B : Type u} [Group A] [Group B] (a : A) :
    (coprodEquivCoprodIBool A B).symm (Monoid.CoprodI.of (M := boolFam A B) (i := false) a) =
      Monoid.Coprod.inl a :=
  (coprodEquivCoprodIBool A B).symm_apply_apply (Monoid.Coprod.inl a)

private lemma coprodEquivCoprodIBool_symm_of_true {A B : Type u} [Group A] [Group B] (b : B) :
    (coprodEquivCoprodIBool A B).symm (Monoid.CoprodI.of (M := boolFam A B) (i := true) b) =
      Monoid.Coprod.inr b :=
  (coprodEquivCoprodIBool A B).symm_apply_apply (Monoid.Coprod.inr b)

private lemma word_prod_eq_one_iff_bool {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (w : Monoid.CoprodI.Word G) :
    w.prod = 1 ↔ w.toList = [] := by
  classical
  constructor
  · intro h
    have heq : Monoid.CoprodI.Word.equiv (M := G).symm w =
        Monoid.CoprodI.Word.equiv (M := G).symm Monoid.CoprodI.Word.empty := h
    rw [Monoid.CoprodI.Word.equiv.symm.injective heq]
    rfl
  · intro h; rw [Monoid.CoprodI.Word.prod, h]; simp

private lemma coprodI_map_word_false_true {H G₀ F : Type u} [Group H] [Group G₀] [Group F]
    (ι : H →* G₀) (hι : Function.Injective ι) (u : H ∗ F) :
    (∃ h : H, u = Monoid.Coprod.inl h) ∨
      ∃ (hL hR : H) (wMid : Monoid.CoprodI.Word (boolFam G₀ F)),
        wMid.toList ≠ [] ∧
        (∃ f, wMid.toList.head? = some ⟨true, f⟩) ∧
        (∃ f, wMid.toList.getLast? = some ⟨true, f⟩) ∧
        Monoid.Coprod.map ι (MonoidHom.id F) u =
          Monoid.Coprod.inl (ι hL) * (coprodEquivCoprodIBool G₀ F).symm wMid.prod *
            Monoid.Coprod.inl (ι hR) := by
  classical
  let w := Monoid.CoprodI.Word.equiv (coprodEquivCoprodIBool H F u)
  have hu : (coprodEquivCoprodIBool H F).symm w.prod = u := by
    change (coprodEquivCoprodIBool H F).symm (Monoid.CoprodI.Word.equiv.symm w) = u
    rw [Monoid.CoprodI.Word.equiv.symm_apply_apply]
    exact (coprodEquivCoprodIBool H F).symm_apply_apply u
  let mapPair : (Σ b : Bool, boolFam H F b) → (Σ b : Bool, boolFam G₀ F b)
    | ⟨false, h⟩ => ⟨false, ι h⟩
    | ⟨true, f⟩ => ⟨true, f⟩
  let toWordG : ∀ (L : List (Σ b : Bool, boolFam H F b)),
      (∀ p ∈ L, p.2 ≠ 1) → L.IsChain (fun a b ↦ a.1 ≠ b.1) →
      Monoid.CoprodI.Word (boolFam G₀ F) := fun L hne hch ↦
    { toList := L.map mapPair
      ne_one := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨⟨b, v⟩, hmem, rfl⟩
        cases b
        · intro h1; exact hne ⟨false, v⟩ hmem ((injective_iff_map_eq_one ι).mp hι v h1)
        · exact hne ⟨true, v⟩ hmem
      chain_ne := by
        rw [List.isChain_map]
        refine hch.imp fun {a b} hab ↦ ?_
        rcases a with ⟨ba, _⟩; rcases b with ⟨bb, _⟩
        cases ba <;> cases bb <;> exact hab }
  have hprod_map : ∀ (L : List (Σ b : Bool, boolFam H F b)) hne hch,
      (coprodEquivCoprodIBool G₀ F).symm (toWordG L hne hch).prod =
        Monoid.Coprod.map ι (MonoidHom.id F)
          ((coprodEquivCoprodIBool H F).symm ({ toList := L, ne_one := hne, chain_ne := hch } :
            Monoid.CoprodI.Word (boolFam H F)).prod) := by
    intro L hne hch
    induction L with
    | nil => simp [Monoid.CoprodI.Word.prod, toWordG]
    | cons p tl ih =>
      have hne_tl : ∀ q ∈ tl, q.2 ≠ 1 := fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)
      have hch_tl : tl.IsChain (fun a b ↦ a.1 ≠ b.1) := by
        cases tl with
        | nil => exact List.IsChain.nil
        | cons _ _ => exact (List.isChain_cons_cons.mp hch).2
      have ih' := ih hne_tl hch_tl
      simp only [toWordG, Monoid.CoprodI.Word.prod, List.map_cons, List.prod_cons,
        map_mul] at ih' ⊢
      rw [ih']
      congr 1
      rcases p with ⟨b, v⟩
      cases b
      · dsimp only [mapPair]
        erw [coprodEquivCoprodIBool_symm_of_false, coprodEquivCoprodIBool_symm_of_false]
      · dsimp only [mapPair]
        erw [coprodEquivCoprodIBool_symm_of_true, coprodEquivCoprodIBool_symm_of_true]
  cases hL : w.toList with
  | nil =>
    left; refine ⟨1, ?_⟩
    rw [← hu]
    have hw1 : w.prod = 1 := (word_prod_eq_one_iff_bool w).mpr hL
    rw [hw1, map_one, map_one]
  | cons p₀ tl₀ =>
    have hsplitL : ∃ (hL : H) (L₁ : List (Σ b : Bool, boolFam H F b))
        (hne₁ : ∀ q ∈ L₁, q.2 ≠ 1) (hch₁ : L₁.IsChain (fun a b ↦ a.1 ≠ b.1)),
        (L₁ = [] ∨ ∃ f, L₁.head? = some ⟨true, f⟩) ∧
        u = Monoid.Coprod.inl hL * (coprodEquivCoprodIBool H F).symm
          ({ toList := L₁, ne_one := hne₁, chain_ne := hch₁ } :
            Monoid.CoprodI.Word (boolFam H F)).prod := by
      rcases p₀ with ⟨b₀, v₀⟩
      cases b₀ with
      | true =>
        refine ⟨1, ⟨true, v₀⟩ :: tl₀, hL ▸ w.ne_one, hL ▸ w.chain_ne, Or.inr ⟨v₀, rfl⟩, ?_⟩
        rw [map_one, one_mul, ← hu]; simp [Monoid.CoprodI.Word.prod, hL]
      | false =>
        have hne_tl : ∀ q ∈ tl₀, q.2 ≠ 1 := fun q hq ↦ w.ne_one q (hL ▸ List.mem_cons_of_mem _ hq)
        have hch_tl : tl₀.IsChain (fun a b ↦ a.1 ≠ b.1) := by
          have hc := hL ▸ w.chain_ne
          cases tl₀ with
          | nil => exact List.IsChain.nil
          | cons _ _ => exact (List.isChain_cons_cons.mp hc).2
        have hhd_tl : tl₀ = [] ∨ ∃ f, tl₀.head? = some ⟨true, f⟩ := by
          cases htl : tl₀ with
          | nil => left; rfl
          | cons p₁ tl₁ =>
            right
            rcases p₁ with ⟨b₁, v₁⟩
            cases b₁ with
            | true => exact ⟨v₁, rfl⟩
            | false =>
              exfalso
              have hc := hL ▸ w.chain_ne
              rw [htl] at hc; exact (List.isChain_cons_cons.mp hc).1 rfl
        refine ⟨v₀, tl₀, hne_tl, hch_tl, hhd_tl, ?_⟩
        rw [← hu]
        simp only [Monoid.CoprodI.Word.prod, hL, List.map_cons, List.prod_cons, map_mul]
        erw [coprodEquivCoprodIBool_symm_of_false]
    rcases hsplitL with ⟨hL, L₁, hne₁, hch₁, hhd₁, hu_eq₁⟩
    cases hL₁_eq : L₁ with
    | nil => left; refine ⟨hL, ?_⟩; rw [hu_eq₁]; simp [Monoid.CoprodI.Word.prod, hL₁_eq]
    | cons hd₁ tl₁ =>
      right
      have hhd_true : ∃ f, L₁.head? = some ⟨true, f⟩ :=
        hhd₁.elim (fun h0 ↦ by rw [hL₁_eq] at h0; simp at h0) id
      have hne_ne : L₁ ≠ [] := by rw [hL₁_eq]; simp
      let last₁ := L₁.getLast hne_ne
      rcases hlast : last₁ with ⟨bR, vR⟩
      cases bR with
      | true =>
        refine ⟨hL, 1, toWordG L₁ hne₁ hch₁, by simp [toWordG, hL₁_eq], ?_, ?_, ?_⟩
        · rcases hhd_true with ⟨f, hf⟩
          exact ⟨f, by simp [toWordG, List.head?_map, hf, mapPair]⟩
        · have hget : (L₁.map mapPair).getLast? = some (mapPair last₁) := by
            rw [List.getLast?_map, List.getLast?_eq_some_getLast hne_ne]; rfl
          rw [hlast] at hget; exact ⟨vR, hget⟩
        · simp [hu_eq₁, hprod_map L₁ hne₁ hch₁]
      | false =>
        let Lmid := L₁.dropLast
        have hL₁_split : L₁ = Lmid ++ [last₁] := (List.dropLast_append_getLast hne_ne).symm
        have hLmid_ne : Lmid ≠ [] := fun h0 ↦ by
          rw [h0, List.nil_append, hlast] at hL₁_split
          rcases hhd_true with ⟨f, hf⟩; rw [hL₁_split] at hf; simp at hf
        have hne_mid : ∀ q ∈ Lmid, q.2 ≠ 1 := fun q hq ↦
          hne₁ q (hL₁_split ▸ List.mem_append_left _ hq)
        have hch_mid : Lmid.IsChain (fun a b ↦ a.1 ≠ b.1) :=
          hch₁.infix ⟨[], [last₁], by simpa using hL₁_split.symm⟩
        have hhd_mid : ∃ f, Lmid.head? = some ⟨true, f⟩ := by
          rcases hhd_true with ⟨f, hf⟩
          exact ⟨f, (by rw [hL₁_split, List.head?_append_of_ne_nil _ hLmid_ne] :
            Lmid.head? = L₁.head?).trans hf⟩
        have hlast_mid : ∃ f, Lmid.getLast? = some ⟨true, f⟩ := by
          have hch_s := hch₁; rw [hL₁_split, List.isChain_append] at hch_s
          have hl_mem : Lmid.getLast hLmid_ne ∈ Lmid.getLast? :=
            Option.mem_def.mpr (List.getLast?_eq_some_getLast hLmid_ne)
          have hne_b : (Lmid.getLast hLmid_ne).1 ≠ last₁.1 := hch_s.2.2 _ hl_mem last₁ (by simp)
          rw [hlast] at hne_b
          rcases hgm : Lmid.getLast hLmid_ne with ⟨bm, vm⟩
          rw [hgm] at hne_b
          cases bm
          · exact (hne_b rfl).elim
          · exact ⟨vm, by rw [List.getLast?_eq_some_getLast hLmid_ne, hgm]⟩
        refine ⟨hL, vR, toWordG Lmid hne_mid hch_mid, by simp [toWordG, hLmid_ne], ?_, ?_, ?_⟩
        · rcases hhd_mid with ⟨f, hf⟩
          exact ⟨f, by simp [toWordG, List.head?_map, hf, mapPair]⟩
        · rcases hlast_mid with ⟨f, hf⟩
          have hget : (Lmid.map mapPair).getLast? = some (mapPair (Lmid.getLast hLmid_ne)) := by
            rw [List.getLast?_map, List.getLast?_eq_some_getLast hLmid_ne]; rfl
          have hLm_g : Lmid.getLast hLmid_ne = ⟨true, f⟩ := by
            rw [List.getLast?_eq_some_getLast hLmid_ne] at hf; exact Option.some.inj hf
          rw [hLm_g] at hget; exact ⟨f, hget⟩
        · rw [hu_eq₁, map_mul, Monoid.Coprod.map_apply_inl, hprod_map Lmid hne_mid hch_mid,
            mul_assoc]
          congr 1
          have hprod_split :
              ({ toList := L₁, ne_one := hne₁, chain_ne := hch₁ } :
                Monoid.CoprodI.Word (boolFam H F)).prod =
              ({ toList := Lmid, ne_one := hne_mid, chain_ne := hch_mid } :
                Monoid.CoprodI.Word (boolFam H F)).prod *
                Monoid.CoprodI.of (M := boolFam H F) (i := false) vR := by
            simp only [Monoid.CoprodI.Word.prod]
            rw [hL₁_split, List.map_append, List.prod_append, List.map_singleton,
              List.prod_singleton, hlast]
          rw [hprod_split, map_mul, map_mul]
          erw [coprodEquivCoprodIBool_symm_of_false]

private lemma word_append_bool {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (w₁ w₂ : Monoid.CoprodI.Word G)
    (hjoin : ∀ a ∈ w₁.toList.getLast?, ∀ b ∈ w₂.toList.head?, a.1 ≠ b.1) :
    ∃ w : Monoid.CoprodI.Word G,
      w.toList = w₁.toList ++ w₂.toList ∧ w.prod = w₁.prod * w₂.prod := by
  refine ⟨{
    toList := w₁.toList ++ w₂.toList
    ne_one := fun l hl ↦ (List.mem_append.mp hl).elim (w₁.ne_one l) (w₂.ne_one l)
    chain_ne := List.isChain_append.mpr ⟨w₁.chain_ne, w₂.chain_ne, hjoin⟩ }, rfl, ?_⟩
  simp [Monoid.CoprodI.Word.prod]

private lemma word_prepend_false_if_ne_one {G₀ F₂ : Type u} [Group G₀] [Group F₂]
    (gL : G₀) (wMid : Monoid.CoprodI.Word (boolFam G₀ F₂))
    (hwMid_hd : ∃ f, wMid.toList.head? = some ⟨true, f⟩) :
    ∃ W' : Monoid.CoprodI.Word (boolFam G₀ F₂),
      W'.toList ≠ [] ∧
      (coprodEquivCoprodIBool G₀ F₂).symm W'.prod =
        Monoid.Coprod.inl gL * (coprodEquivCoprodIBool G₀ F₂).symm wMid.prod ∧
      (∀ g', W'.toList = [⟨false, g'⟩] → False) ∧
      (∀ g', W'.toList.head? = some ⟨false, g'⟩ → g' = gL) := by
  classical
  have hwMid_ne : wMid.toList ≠ [] := fun h0 ↦ by
    rcases hwMid_hd with ⟨f, hf⟩; rw [h0] at hf; simp at hf
  by_cases hgL : gL = 1
  · refine ⟨wMid, hwMid_ne, by simp [hgL], ?_, ?_⟩
    · intro g' hg'; rcases hwMid_hd with ⟨f, hf⟩; rw [hg'] at hf; simp at hf
    · intro g' hg'; rcases hwMid_hd with ⟨f, hf⟩; rw [hf] at hg'; simp at hg'
  · let wL : Monoid.CoprodI.Word (boolFam G₀ F₂) :=
      { toList := [⟨false, gL⟩], ne_one := by simpa using hgL
        chain_ne := List.isChain_singleton _ }
    obtain ⟨W', hW_list, hW_prod⟩ := word_append_bool wL wMid fun a ha b hb ↦ by
      simp only [wL, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha; subst ha
      rcases hwMid_hd with ⟨f, hf⟩
      rw [hf, Option.mem_def, Option.some.injEq] at hb; subst hb; simp
    refine ⟨W', by simp [hW_list, wL], ?_, ?_, ?_⟩
    · rw [hW_prod, map_mul]
      simp only [wL, Monoid.CoprodI.Word.prod, List.map_singleton, List.prod_singleton]
      rw [coprodEquivCoprodIBool_symm_of_false]
    · intro g' hg'
      have hlen := congrArg List.length (hW_list.symm.trans hg')
      simp only [wL, List.singleton_append, List.length_cons, List.length_nil] at hlen
      have hw_len : 0 < wMid.toList.length := List.length_pos_iff.mpr hwMid_ne; omega
    · intro g' hg'
      rw [hW_list] at hg'
      simp only [wL, List.singleton_append, List.head?_cons, Option.some.injEq] at hg'
      injection hg' with _ heqv; exact heqv.symm

private lemma word_append_false_if_ne_one {G₀ F₂ : Type u} [Group G₀] [Group F₂]
    (wMid : Monoid.CoprodI.Word (boolFam G₀ F₂)) (gR : G₀)
    (hwMid_hd : ∃ f, wMid.toList.head? = some ⟨true, f⟩)
    (hwMid_last : ∃ f, wMid.toList.getLast? = some ⟨true, f⟩) :
    ∃ W' : Monoid.CoprodI.Word (boolFam G₀ F₂),
      W'.toList ≠ [] ∧
      (coprodEquivCoprodIBool G₀ F₂).symm W'.prod =
        (coprodEquivCoprodIBool G₀ F₂).symm wMid.prod * Monoid.Coprod.inl gR ∧
      (∃ f, W'.toList.head? = some ⟨true, f⟩) ∧
      (∀ g', W'.toList = [⟨false, g'⟩] → False) := by
  classical
  have hwMid_ne : wMid.toList ≠ [] := fun h0 ↦ by
    rcases hwMid_hd with ⟨f, hf⟩; rw [h0] at hf; simp at hf
  by_cases hgR : gR = 1
  · refine ⟨wMid, hwMid_ne, by simp [hgR], hwMid_hd, ?_⟩
    intro g' hg'; rcases hwMid_hd with ⟨f, hf⟩; rw [hg'] at hf; simp at hf
  · let wR : Monoid.CoprodI.Word (boolFam G₀ F₂) :=
      { toList := [⟨false, gR⟩], ne_one := by simpa using hgR
        chain_ne := List.isChain_singleton _ }
    obtain ⟨W', hW_list, hW_prod⟩ := word_append_bool wMid wR fun a ha b hb ↦ by
      rcases hwMid_last with ⟨f, hf⟩
      rw [hf, Option.mem_def, Option.some.injEq] at ha; subst ha
      simp only [wR, List.head?_singleton, Option.mem_def, Option.some.injEq] at hb; subst hb; simp
    refine ⟨W', by simp [hW_list, hwMid_ne], ?_, ?_, ?_⟩
    · rw [hW_prod, map_mul]
      simp only [wR, Monoid.CoprodI.Word.prod, List.map_singleton, List.prod_singleton]
      rw [coprodEquivCoprodIBool_symm_of_false]
    · rcases hwMid_hd with ⟨f, hf⟩
      exact ⟨f, by rw [hW_list, List.head?_append_of_ne_nil _ hwMid_ne, hf]⟩
    · intro g' hg'
      have hlen := congrArg List.length (hW_list.symm.trans hg')
      simp only [wR, List.length_append, List.length_cons, List.length_nil] at hlen
      have hw_len : 0 < wMid.toList.length := List.length_pos_iff.mpr hwMid_ne; omega

private noncomputable def pullPair {H G₀ F₁ : Type u} [Group H] [Group G₀] (ι : H →* G₀)
    (p : Σ b : Bool, boolFam G₀ F₁ b)
    (hp : match p with | ⟨false, g⟩ => g ∈ ι.range | ⟨true, _⟩ => True) :
    Σ b : Bool, boolFam H F₁ b :=
  match p, hp with
  | ⟨false, _⟩, hg => ⟨false, hg.choose⟩
  | ⟨true, f⟩, _ => ⟨true, f⟩

private lemma split_first_not_in_range {G₀ F₁ : Type u} (ι_range : Set G₀)
    (M : List (Σ b : Bool, boolFam G₀ F₁ b))
    (hM : ∃ p ∈ M, ¬ (match p with | ⟨false, g⟩ => g ∈ ι_range | ⟨true, _⟩ => True)) :
    ∃ (M₁ : List (Σ b : Bool, boolFam G₀ F₁ b)) (g₁ : G₀)
      (M₂ : List (Σ b : Bool, boolFam G₀ F₁ b)),
      M = M₁ ++ ⟨false, g₁⟩ :: M₂ ∧
      (∀ p ∈ M₁, match p with | ⟨false, g⟩ => g ∈ ι_range | ⟨true, _⟩ => True) ∧
      g₁ ∉ ι_range := by
  induction M with
  | nil => rcases hM with ⟨_, hp, _⟩; simp at hp
  | cons hd tl ihM =>
    by_cases hhd : match hd with | ⟨false, g⟩ => g ∈ ι_range | ⟨true, _⟩ => True
    · have htl : ∃ p ∈ tl, ¬ (match p with | ⟨false, g⟩ => g ∈ ι_range | ⟨true, _⟩ => True) := by
        rcases hM with ⟨p, hp, hnp⟩
        exact (List.mem_cons.mp hp).elim (fun h ↦ (hnp (h ▸ hhd)).elim) (fun h ↦ ⟨p, h, hnp⟩)
      rcases ihM htl with ⟨M₁, g₁, M₂, rfl, hM₁, hg₁⟩
      exact ⟨hd :: M₁, g₁, M₂, rfl, fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hhd) (hM₁ q), hg₁⟩
    · rcases hd with ⟨b, v⟩
      cases b
      · exact ⟨[], v, tl, rfl, by simp, hhd⟩
      · exact (hhd trivial).elim

private lemma coprod_lift_injective_of_subgroup_subst {H G₀ F₁ F₂ : Type u}
    [Group H] [Group G₀] [Group F₁] [Group F₂]
    (ι : H →* G₀) (hι : Function.Injective ι)
    (φ : (H ∗ F₁) →* (H ∗ F₂)) (hφ : Function.Injective φ)
    (hφ_inl : ∀ h : H, φ (Monoid.Coprod.inl h) = Monoid.Coprod.inl h) :
    Function.Injective
      (Monoid.Coprod.lift (M := G₀) (N := F₁) (P := G₀ ∗ F₂)
        Monoid.Coprod.inl ((Monoid.Coprod.map ι (MonoidHom.id F₂)).comp
          (φ.comp Monoid.Coprod.inr))) := by
  classical
  let Ψ : (G₀ ∗ F₁) →* (G₀ ∗ F₂) :=
    Monoid.Coprod.lift Monoid.Coprod.inl
      ((Monoid.Coprod.map ι (MonoidHom.id F₂)).comp (φ.comp Monoid.Coprod.inr))
  have hΨ_map : Ψ.comp (Monoid.Coprod.map ι (MonoidHom.id F₁)) =
      (Monoid.Coprod.map ι (MonoidHom.id F₂)).comp φ := by
    apply Monoid.Coprod.hom_ext
    · ext h; simp [Ψ, hφ_inl]
    · ext f; simp [Ψ]
  let isInRange : (Σ b : Bool, boolFam G₀ F₁ b) → Prop
    | ⟨false, g⟩ => g ∈ ι.range
    | ⟨true, _⟩ => True
  let wordOfHList : ∀ (L : List (Σ b : Bool, boolFam G₀ F₁ b)),
      (∀ p ∈ L, isInRange p) → (∀ p ∈ L, p.2 ≠ 1) → L.IsChain (fun a b ↦ a.1 ≠ b.1) →
      Monoid.CoprodI.Word (boolFam H F₁) := fun L hin hne hch ↦
    { toList := L.attach.map fun (x : {p // p ∈ L}) ↦ pullPair ι x.1 (hin x.1 x.2)
      ne_one := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨⟨⟨b, v⟩, hp⟩, _, rfl⟩
        cases b with
        | false =>
          intro h0; apply hne ⟨false, v⟩ hp
          have hspec := (hin ⟨false, v⟩ hp).choose_spec
          have hch0 : (hin ⟨false, v⟩ hp).choose = 1 := h0
          rw [hch0, map_one] at hspec; exact hspec.symm
        | true => exact hne ⟨true, v⟩ hp
      chain_ne := by
        rw [List.isChain_map]
        have hch_att : L.attach.IsChain (fun a b ↦ a.1.1 ≠ b.1.1) := by
          rw [← List.isChain_map (f := Subtype.val)
            (R := fun (a b : Σ b : Bool, boolFam G₀ F₁ b) ↦ a.1 ≠ b.1)]
          simpa using hch
        refine hch_att.imp fun {a b} hab ↦ ?_
        rcases a with ⟨⟨ba, va⟩, ha⟩; rcases b with ⟨⟨bb, vb⟩, hb⟩
        cases ba <;> cases bb <;> exact hab }
  have hwordOfHList_map : ∀ (L : List (Σ b : Bool, boolFam G₀ F₁ b)) hin hne hch,
      Monoid.Coprod.map ι (MonoidHom.id F₁)
          ((coprodEquivCoprodIBool H F₁).symm (wordOfHList L hin hne hch).prod) =
        (coprodEquivCoprodIBool G₀ F₁).symm
          ({ toList := L, ne_one := hne, chain_ne := hch } :
            Monoid.CoprodI.Word (boolFam G₀ F₁)).prod := by
    intro L hin hne hch
    induction L with
    | nil => simp [Monoid.CoprodI.Word.prod, wordOfHList]
    | cons p tl ih =>
      have hin_tl : ∀ q ∈ tl, isInRange q := fun q hq ↦ hin q (List.mem_cons_of_mem _ hq)
      have hne_tl : ∀ q ∈ tl, q.2 ≠ 1 := fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)
      have hch_tl : tl.IsChain (fun a b ↦ a.1 ≠ b.1) := by
        cases tl with
        | nil => exact List.IsChain.nil
        | cons _ _ => exact (List.isChain_cons_cons.mp hch).2
      have hprod_tl := ih hin_tl hne_tl hch_tl
      simp only [Monoid.CoprodI.Word.prod, wordOfHList, List.attach_cons, List.map_cons,
        List.prod_cons, map_mul] at hprod_tl ⊢
      have htail_eq :
          (List.map (fun l : Σ b : Bool, boolFam H F₁ b ↦ Monoid.CoprodI.of l.2)
            (List.map (fun (y : {q // q ∈ p :: tl}) ↦ pullPair ι y.1 (hin y.1 y.2))
              (tl.attach.map fun (x : {q // q ∈ tl}) ↦ ⟨x.1, List.mem_cons_of_mem p x.2⟩))).prod =
          (List.map (fun l : Σ b : Bool, boolFam H F₁ b ↦ Monoid.CoprodI.of l.2)
            (tl.attach.map fun (x : {q // q ∈ tl}) ↦
              pullPair ι x.1 (hin_tl x.1 x.2))).prod := by
        simp only [List.map_map]; congr 2
      rw [htail_eq, hprod_tl]
      congr 1
      rcases p with ⟨b, v⟩
      cases b with
      | false =>
        have hspec := (hin ⟨false, v⟩ List.mem_cons_self).choose_spec
        change Monoid.Coprod.map ι (MonoidHom.id F₁)
            ((coprodEquivCoprodIBool H F₁).symm
              (Monoid.CoprodI.of (M := boolFam H F₁) (i := false)
                (hin ⟨false, v⟩ List.mem_cons_self).choose)) =
          (coprodEquivCoprodIBool G₀ F₁).symm
            (Monoid.CoprodI.of (M := boolFam G₀ F₁) (i := false) v)
        rw [coprodEquivCoprodIBool_symm_of_false, coprodEquivCoprodIBool_symm_of_false,
          Monoid.Coprod.map_apply_inl, hspec]
      | true =>
        change Monoid.Coprod.map ι (MonoidHom.id F₁)
            ((coprodEquivCoprodIBool H F₁).symm
              (Monoid.CoprodI.of (M := boolFam H F₁) (i := true) v)) =
          (coprodEquivCoprodIBool G₀ F₁).symm
            (Monoid.CoprodI.of (M := boolFam G₀ F₁) (i := true) v)
        rw [coprodEquivCoprodIBool_symm_of_true, coprodEquivCoprodIBool_symm_of_true,
          Monoid.Coprod.map_apply_inr, MonoidHom.id_apply]
  have hnot_range_inv : ∀ (L : List (Σ b : Bool, boolFam G₀ F₁ b)),
      ∀ (hne : ∀ p ∈ L, p.2 ≠ 1) (hch : L.IsChain (fun a b ↦ a.1 ≠ b.1)),
      L ≠ [] → (∃ p ∈ L, ¬ isInRange p) →
      ∃ W' : Monoid.CoprodI.Word (boolFam G₀ F₂),
        W'.toList ≠ [] ∧
        (coprodEquivCoprodIBool G₀ F₂).symm W'.prod =
          Ψ ((coprodEquivCoprodIBool G₀ F₁).symm
            ({ toList := L, ne_one := hne, chain_ne := hch } :
              Monoid.CoprodI.Word (boolFam G₀ F₁)).prod) ∧
        (∀ g', W'.toList = [⟨false, g'⟩] → g' ∉ ι.range) ∧
        ((∃ f, L.head? = some ⟨true, f⟩) →
          ∀ g', W'.toList.head? = some ⟨false, g'⟩ → g' ∈ ι.range) := by
    intro L
    induction hlen : L.length using Nat.strong_induction_on generalizing L with
    | _ n ih =>
      intro hne hch hL_ne hex
      rcases split_first_not_in_range (ι.range : Set G₀) L hex with
        ⟨L_H, g₁, L_rest, hL_split, hLH_in, hg₁_not⟩
      subst hL_split
      have hne_LH : ∀ p ∈ L_H, p.2 ≠ 1 := fun p hp ↦ hne p (List.mem_append_left _ hp)
      have hch_LH : L_H.IsChain (fun a b ↦ a.1 ≠ b.1) :=
        hch.infix ⟨[], ⟨false, g₁⟩ :: L_rest, by simp⟩
      let u_H : H ∗ F₁ :=
        (coprodEquivCoprodIBool H F₁).symm (wordOfHList L_H hLH_in hne_LH hch_LH).prod
      have hu_H_eq : Monoid.Coprod.map ι (MonoidHom.id F₁) u_H =
          (coprodEquivCoprodIBool G₀ F₁).symm
            ({ toList := L_H, ne_one := hne_LH, chain_ne := hch_LH } :
              Monoid.CoprodI.Word (boolFam G₀ F₁)).prod :=
        hwordOfHList_map L_H hLH_in hne_LH hch_LH
      have hne_rest : ∀ p ∈ L_rest, p.2 ≠ 1 :=
        fun p hp ↦ hne p (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
      have hch_rest : L_rest.IsChain (fun a b ↦ a.1 ≠ b.1) := by
        have hc := (List.isChain_append.mp hch).2.1
        cases L_rest with
        | nil => exact List.IsChain.nil
        | cons _ _ => exact (List.isChain_cons_cons.mp hc).2
      have hprod_split :
          (coprodEquivCoprodIBool G₀ F₁).symm
            ({ toList := L_H ++ ⟨false, g₁⟩ :: L_rest, ne_one := hne, chain_ne := hch } :
              Monoid.CoprodI.Word (boolFam G₀ F₁)).prod =
            Monoid.Coprod.map ι (MonoidHom.id F₁) u_H * Monoid.Coprod.inl g₁ *
              (coprodEquivCoprodIBool G₀ F₁).symm
                ({ toList := L_rest, ne_one := hne_rest, chain_ne := hch_rest } :
                  Monoid.CoprodI.Word (boolFam G₀ F₁)).prod := by
        rw [hu_H_eq]
        simp only [Monoid.CoprodI.Word.prod, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, map_mul, mul_assoc]
        rw [coprodEquivCoprodIBool_symm_of_false]
      have hΨ_LH : Ψ (Monoid.Coprod.map ι (MonoidHom.id F₁) u_H) =
          Monoid.Coprod.map ι (MonoidHom.id F₂) (φ u_H) := by
        simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hΨ_map u_H
      have hu_not_inl_of_hd : (∃ f, (L_H ++ ⟨false, g₁⟩ :: L_rest).head? = some ⟨true, f⟩) →
          ∀ h : H, u_H ≠ Monoid.Coprod.inl h := by
        rintro ⟨f, hf_hd⟩ h heq
        have hLH_ne : L_H ≠ [] := fun h0 ↦ by rw [h0, List.nil_append] at hf_hd; simp at hf_hd
        have hmap := congrArg (Monoid.Coprod.map ι (MonoidHom.id F₁)) heq
        rw [hu_H_eq] at hmap; simp only [Monoid.Coprod.map_apply_inl] at hmap
        have hL_word : ({ toList := L_H, ne_one := hne_LH, chain_ne := hch_LH } :
            Monoid.CoprodI.Word (boolFam G₀ F₁)).prod =
            coprodEquivCoprodIBool G₀ F₁ (Monoid.Coprod.inl (ι h)) :=
          (coprodEquivCoprodIBool G₀ F₁).symm_apply_eq.mp hmap
        by_cases hιh : ι h = 1
        · simp only [hιh, map_one, word_prod_eq_one_iff_bool] at hL_word
          exact hLH_ne hL_word
        · let wSing : Monoid.CoprodI.Word (boolFam G₀ F₁) :=
            { toList := [⟨false, ι h⟩], ne_one := by simpa using hιh
              chain_ne := List.isChain_singleton _ }
          have hwSing_prod :
              coprodEquivCoprodIBool G₀ F₁ (Monoid.Coprod.inl (ι h)) = wSing.prod := by
            simp [wSing, Monoid.CoprodI.Word.prod, coprodEquivCoprodIBool]
          have hw_eq : ({ toList := L_H, ne_one := hne_LH, chain_ne := hch_LH } :
              Monoid.CoprodI.Word (boolFam G₀ F₁)) = wSing :=
            Monoid.CoprodI.Word.equiv.symm.injective (hL_word.trans hwSing_prod)
          have hLH_eq_sing : L_H = [⟨false, ι h⟩] := congrArg Monoid.CoprodI.Word.toList hw_eq
          rw [hLH_eq_sing] at hf_hd; simp at hf_hd
      have hwrap_left : ∀ (g_mid : G₀), g_mid ∉ ι.range →
          ∀ (W_right : Monoid.CoprodI.Word (boolFam G₀ F₂)),
          W_right.toList ≠ [] →
          (∀ g', W_right.toList.head? = some ⟨false, g'⟩ → g' ∈ ι.range) →
          ∃ W' : Monoid.CoprodI.Word (boolFam G₀ F₂),
            W'.toList ≠ [] ∧
            (coprodEquivCoprodIBool G₀ F₂).symm W'.prod =
              Monoid.Coprod.map ι (MonoidHom.id F₂) (φ u_H) *
                Monoid.Coprod.inl g_mid *
                (coprodEquivCoprodIBool G₀ F₂).symm W_right.prod ∧
            (∀ g', W'.toList = [⟨false, g'⟩] → g' ∉ ι.range) ∧
            ((∃ f, (L_H ++ ⟨false, g₁⟩ :: L_rest).head? = some ⟨true, f⟩) →
              ∀ g', W'.toList.head? = some ⟨false, g'⟩ → g' ∈ ι.range) := by
        intro g_mid hg_mid W_right hWr_ne hWr_hd
        have hjoin_g : ∀ (gMid : G₀), gMid ∉ ι.range →
            ∃ W_mr : Monoid.CoprodI.Word (boolFam G₀ F₂),
              W_mr.toList ≠ [] ∧
              (coprodEquivCoprodIBool G₀ F₂).symm W_mr.prod =
                Monoid.Coprod.inl gMid * (coprodEquivCoprodIBool G₀ F₂).symm W_right.prod ∧
              (∀ g', W_mr.toList = [⟨false, g'⟩] → g' ∉ ι.range) ∧
              (∃ g' ∉ ι.range, W_mr.toList.head? = some ⟨false, g'⟩) := by
          intro gMid hgMid
          cases hWr : W_right.toList with
          | nil => exact (hWr_ne hWr).elim
          | cons hdR tlR =>
            rcases hdR with ⟨bR, vR⟩
            cases bR with
            | true =>
              have hgMid_ne : gMid ≠ 1 := fun h1 ↦ hgMid (h1 ▸ ι.range.one_mem)
              let W_g : Monoid.CoprodI.Word (boolFam G₀ F₂) :=
                { toList := [⟨false, gMid⟩], ne_one := by simpa using hgMid_ne
                  chain_ne := List.isChain_singleton _ }
              obtain ⟨W_mr, hW_list, hW_prod⟩ := word_append_bool W_g W_right
                (fun a ha b hb ↦ by
                  simp only [W_g, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
                  subst ha
                  rw [hWr, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
                  subst hb; simp)
              refine ⟨W_mr, by simp [hW_list, W_g], ?_, ?_, ?_⟩
              · rw [hW_prod, map_mul]
                simp only [W_g, Monoid.CoprodI.Word.prod, List.map_singleton, List.prod_singleton]
                rw [coprodEquivCoprodIBool_symm_of_false]
              · intro g' hg'; rw [hW_list, hWr] at hg'; simp [W_g] at hg'
              · exact ⟨gMid, hgMid, by rw [hW_list]; simp [W_g]⟩
            | false =>
              have hvR_in : vR ∈ ι.range := hWr_hd vR (by rw [hWr]; rfl)
              have hg_prod_not : gMid * vR ∉ ι.range := fun hmem ↦ by
                rcases hvR_in with ⟨hR, rfl⟩; rcases hmem with ⟨hP, hhP⟩
                exact hgMid ⟨hP * hR⁻¹, by simp [hhP]⟩
              have hg_prod_ne : gMid * vR ≠ 1 := fun h1 ↦ hg_prod_not (h1 ▸ ι.range.one_mem)
              have hne_tlR : ∀ q ∈ tlR, q.2 ≠ 1 := fun q hq ↦
                W_right.ne_one q (hWr ▸ List.mem_cons_of_mem _ hq)
              have hch_tlR : tlR.IsChain (fun a b ↦ a.1 ≠ b.1) := by
                have hc := hWr ▸ W_right.chain_ne
                cases tlR with
                | nil => exact List.IsChain.nil
                | cons _ _ => exact (List.isChain_cons_cons.mp hc).2
              have hch_new : (⟨false, gMid * vR⟩ :: tlR).IsChain (fun a b ↦ a.1 ≠ b.1) := by
                cases tlR with
                | nil => exact List.IsChain.singleton _
                | cons p₂ tl₂ =>
                  have hc := hWr ▸ W_right.chain_ne
                  exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hc).1, hch_tlR⟩
              let W_mr : Monoid.CoprodI.Word (boolFam G₀ F₂) :=
                { toList := ⟨false, gMid * vR⟩ :: tlR
                  ne_one := fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hg_prod_ne) (hne_tlR q)
                  chain_ne := hch_new }
              refine ⟨W_mr, by simp [W_mr], ?_, ?_, ?_⟩
              · have hWr_prod : (coprodEquivCoprodIBool G₀ F₂).symm W_right.prod =
                    Monoid.Coprod.inl (vR : G₀) * (coprodEquivCoprodIBool G₀ F₂).symm
                      ({ toList := tlR, ne_one := hne_tlR, chain_ne := hch_tlR } :
                        Monoid.CoprodI.Word (boolFam G₀ F₂)).prod := by
                  simp only [Monoid.CoprodI.Word.prod, hWr, List.map_cons, List.prod_cons, map_mul]
                  erw [coprodEquivCoprodIBool_symm_of_false]
                rw [hWr_prod]
                simp only [W_mr, Monoid.CoprodI.Word.prod, List.map_cons, List.prod_cons]
                rw [map_mul]
                erw [coprodEquivCoprodIBool_symm_of_false (a := gMid * vR)]
                rw [map_mul, mul_assoc]
              · intro g' hg'; simp only [W_mr, List.cons.injEq] at hg'
                injection hg'.1 with _ heqv; rwa [← heqv]
              · exact ⟨gMid * vR, hg_prod_not, by simp [W_mr]⟩
        rcases coprodI_map_word_false_true ι hι (φ u_H) with
          ⟨h₁, hφ_u⟩ | ⟨hL, hR, wMid, _, hhd_Mid, hlast_Mid, hφ_u⟩
        · have hgMid_not : ι h₁ * g_mid ∉ ι.range := by
            intro ⟨hP, hhP⟩; exact hg_mid ⟨h₁⁻¹ * hP, by simp [hhP]⟩
          obtain ⟨W_mr, hWmr_ne, hWmr_prod, hWmr_sing, _⟩ := hjoin_g (ι h₁ * g_mid) hgMid_not
          refine ⟨W_mr, hWmr_ne, ?_, hWmr_sing, ?_⟩
          · rw [hφ_u, Monoid.Coprod.map_apply_inl, hWmr_prod, map_mul, mul_assoc]
          · intro hhd; exact ((hu_not_inl_of_hd hhd h₁) (hφ (hφ_u.trans (hφ_inl h₁).symm))).elim
        · have hgMid_not : ι hR * g_mid ∉ ι.range := by
            intro ⟨hP, hhP⟩; exact hg_mid ⟨hR⁻¹ * hP, by simp [hhP]⟩
          obtain ⟨W_mr, _, hWmr_prod, _, ⟨gmr_hd, _, hWmr_hd⟩⟩ :=
            hjoin_g (ι hR * g_mid) hgMid_not
          obtain ⟨W_mid, hWmid_list, hWmid_prod⟩ := word_append_bool wMid W_mr fun a ha b hb ↦ by
            rcases hlast_Mid with ⟨f, hf⟩
            rw [hf, Option.mem_def, Option.some.injEq] at ha; subst ha
            rw [hWmr_hd, Option.mem_def, Option.some.injEq] at hb; subst hb; simp
          have hWmid_hd : ∃ f, W_mid.toList.head? = some ⟨true, f⟩ := by
            rcases hhd_Mid with ⟨f, hf⟩
            have hw_ne : wMid.toList ≠ [] := fun h0 ↦ by rw [h0] at hf; simp at hf
            exact ⟨f, by rw [hWmid_list, List.head?_append_of_ne_nil _ hw_ne, hf]⟩
          obtain ⟨W', hW'_ne, hW'_prod, hW'_nsing, hW'_hd⟩ :=
            word_prepend_false_if_ne_one (ι hL) W_mid hWmid_hd
          refine ⟨W', hW'_ne, ?_, fun g' hg' ↦ (hW'_nsing g' hg').elim, ?_⟩
          · rw [hφ_u, hW'_prod, hWmid_prod, map_mul, hWmr_prod]; simp only [map_mul, mul_assoc]
          · intro _ g' hg'; rw [hW'_hd g' hg']; exact ⟨hL, rfl⟩
      have hL_rest_hd : L_rest = [] ∨ ∃ f, L_rest.head? = some ⟨true, f⟩ := by
        cases hLr : L_rest with
        | nil => left; rfl
        | cons p₁ tl₁ =>
          right; rcases p₁ with ⟨b₁, v₁⟩
          cases b₁ with
          | true => exact ⟨v₁, rfl⟩
          | false =>
            exfalso
            have hc := (List.isChain_append.mp hch).2.1
            rw [hLr] at hc; exact (List.isChain_cons_cons.mp hc).1 rfl
      by_cases hex_rest : ∃ p ∈ L_rest, ¬ isInRange p
      · have hrest_ne : L_rest ≠ [] := by
          rcases hex_rest with ⟨_, hp, _⟩; exact List.ne_nil_of_mem hp
        have hlen_lt : L_rest.length < n := by
          rw [← hlen]; simp only [List.length_append, List.length_cons]; omega
        obtain ⟨W_right, hWr_ne, hWr_prod, _, hWr_hd_cond⟩ :=
          ih L_rest.length hlen_lt L_rest rfl hne_rest hch_rest hrest_ne hex_rest
        have hWr_hd : ∀ g', W_right.toList.head? = some ⟨false, g'⟩ → g' ∈ ι.range :=
          hL_rest_hd.elim (fun h0 ↦ (hrest_ne h0).elim) hWr_hd_cond
        obtain ⟨W', hW'_ne, hW'_prod, hW'_sing, hW'_hd⟩ :=
          hwrap_left g₁ hg₁_not W_right hWr_ne hWr_hd
        refine ⟨W', hW'_ne, ?_, hW'_sing, hW'_hd⟩
        rw [hprod_split, map_mul, map_mul, hΨ_LH, ← hWr_prod, hW'_prod]
        simp [Ψ, mul_assoc]
      · push Not at hex_rest
        let v_H : H ∗ F₁ :=
          (coprodEquivCoprodIBool H F₁).symm (wordOfHList L_rest hex_rest hne_rest hch_rest).prod
        have hv_H_eq : Monoid.Coprod.map ι (MonoidHom.id F₁) v_H =
            (coprodEquivCoprodIBool G₀ F₁).symm
              ({ toList := L_rest, ne_one := hne_rest, chain_ne := hch_rest } :
                Monoid.CoprodI.Word (boolFam G₀ F₁)).prod :=
          hwordOfHList_map L_rest hex_rest hne_rest hch_rest
        have hΨ_L_rest : Ψ (Monoid.Coprod.map ι (MonoidHom.id F₁) v_H) =
            Monoid.Coprod.map ι (MonoidHom.id F₂) (φ v_H) := by
          simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hΨ_map v_H
        rcases coprodI_map_word_false_true ι hι (φ v_H) with
          ⟨h₂, hφ_v⟩ | ⟨kL, kR, wMid₂, _, hhd_Mid₂, hlast_Mid₂, hφ_v⟩
        · have hg₁_comb_not : g₁ * ι h₂ ∉ ι.range := by
            intro ⟨hP, hhP⟩; exact hg₁_not ⟨hP * h₂⁻¹, by simp [hhP]⟩
          rcases coprodI_map_word_false_true ι hι (φ u_H) with
            ⟨h₁, hφ_u⟩ | ⟨hL, hR, wMid, _, hhd_Mid, hlast_Mid, hφ_u⟩
          · have hg_all_not : ι h₁ * (g₁ * ι h₂) ∉ ι.range := by
              intro ⟨hP, hhP⟩; exact hg₁_comb_not ⟨h₁⁻¹ * hP, by simp [hhP]⟩
            have hg_all_ne : ι h₁ * (g₁ * ι h₂) ≠ 1 :=
              fun h0 ↦ hg_all_not (h0 ▸ ι.range.one_mem)
            let W' : Monoid.CoprodI.Word (boolFam G₀ F₂) :=
              { toList := [⟨false, ι h₁ * (g₁ * ι h₂)⟩], ne_one := by simpa using hg_all_ne
                chain_ne := List.isChain_singleton _ }
            refine ⟨W', by simp [W'], ?_, ?_, ?_⟩
            · rw [hprod_split, ← hv_H_eq, map_mul, map_mul, hΨ_LH, hΨ_L_rest, hφ_u, hφ_v]
              simp only [W', Monoid.CoprodI.Word.prod, List.map_singleton, List.prod_singleton]
              rw [coprodEquivCoprodIBool_symm_of_false]; simp [Ψ, mul_assoc]
            · intro g' hg'; simp only [W', List.cons.injEq] at hg'
              injection hg'.1 with _ heqv; rwa [← heqv]
            · intro hhd; exact ((hu_not_inl_of_hd hhd h₁) (hφ (hφ_u.trans (hφ_inl h₁).symm))).elim
          · obtain ⟨W_mid, hWmid_ne, hWmid_prod, hWmid_hd, hWmid_nsing⟩ :=
              word_append_false_if_ne_one wMid (ι hR * (g₁ * ι h₂)) hhd_Mid hlast_Mid
            obtain ⟨W', hW'_ne, hW'_prod, hW'_nsing, hW'_hd⟩ :=
              word_prepend_false_if_ne_one (ι hL) W_mid hWmid_hd
            refine ⟨W', hW'_ne, ?_, fun g' hg' ↦ (hW'_nsing g' hg').elim, ?_⟩
            · rw [hprod_split, ← hv_H_eq, map_mul, map_mul, hΨ_LH, hΨ_L_rest, hφ_u, hφ_v,
                hW'_prod, hWmid_prod]
              simp only [Ψ, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.map_apply_inl, map_mul,
                mul_assoc]
            · intro _ g' hg'; rw [hW'_hd g' hg']; exact ⟨hL, rfl⟩
        · obtain ⟨W_right, hWr_ne, hWr_prod, hWr_hd_true, _⟩ :=
            word_append_false_if_ne_one wMid₂ (ι kR) hhd_Mid₂ hlast_Mid₂
          have hWr_hd : ∀ g', W_right.toList.head? = some ⟨false, g'⟩ → g' ∈ ι.range := by
            intro g' hg'; rcases hWr_hd_true with ⟨f, hf⟩; rw [hf] at hg'; simp at hg'
          have hg₁k_not : g₁ * ι kL ∉ ι.range := by
            intro ⟨hP, hhP⟩; exact hg₁_not ⟨hP * kL⁻¹, by simp [hhP]⟩
          obtain ⟨W', hW'_ne, hW'_prod, hW'_sing, hW'_hd⟩ :=
            hwrap_left (g₁ * ι kL) hg₁k_not W_right hWr_ne hWr_hd
          refine ⟨W', hW'_ne, ?_, hW'_sing, hW'_hd⟩
          rw [hprod_split, ← hv_H_eq, map_mul, map_mul, hΨ_LH, hΨ_L_rest, hφ_v, hW'_prod,
            hWr_prod]
          simp only [Ψ, Monoid.Coprod.lift_apply_inl, map_mul, mul_assoc]
  rw [injective_iff_map_eq_one]
  intro z hz
  let w := Monoid.CoprodI.Word.equiv (coprodEquivCoprodIBool G₀ F₁ z)
  have hz_eq : (coprodEquivCoprodIBool G₀ F₁).symm w.prod = z := by
    change (coprodEquivCoprodIBool G₀ F₁).symm (Monoid.CoprodI.Word.equiv.symm w) = z
    rw [Monoid.CoprodI.Word.equiv.symm_apply_apply]
    exact (coprodEquivCoprodIBool G₀ F₁).symm_apply_apply z
  cases hw_list : w.toList with
  | nil =>
    have hw1 : w.prod = 1 := (word_prod_eq_one_iff_bool w).mpr hw_list
    rw [← hz_eq, hw1, map_one]
  | cons p₀ tl₀ =>
    by_cases hex : ∃ p ∈ w.toList, ¬ isInRange p
    · have hw_ne : w.toList ≠ [] := by rw [hw_list]; simp
      obtain ⟨W', hW'_ne, hW'_prod, _, _⟩ :=
        hnot_range_inv w.toList w.ne_one w.chain_ne hw_ne hex
      have hw_mk :
          ({ toList := w.toList, ne_one := w.ne_one, chain_ne := w.chain_ne } :
            Monoid.CoprodI.Word (boolFam G₀ F₁)).prod = w.prod := rfl
      rw [hw_mk, hz_eq, hz] at hW'_prod
      have hW'1 : W'.prod = 1 :=
        (coprodEquivCoprodIBool G₀ F₂).symm.injective (hW'_prod.trans (map_one _).symm)
      exact (hW'_ne ((word_prod_eq_one_iff_bool W').mp hW'1)).elim
    · push Not at hex
      let u_H : H ∗ F₁ :=
        (coprodEquivCoprodIBool H F₁).symm (wordOfHList w.toList hex w.ne_one w.chain_ne).prod
      have hu_eq : Monoid.Coprod.map ι (MonoidHom.id F₁) u_H = z := by
        have h1 := hwordOfHList_map w.toList hex w.ne_one w.chain_ne
        simpa [hz_eq] using h1
      have hφ_1 : Monoid.Coprod.map ι (MonoidHom.id F₂) (φ u_H) = 1 := by
        rw [← MonoidHom.comp_apply, ← hΨ_map, MonoidHom.comp_apply, hu_eq, hz]
      have hφ_u1 : φ u_H = 1 :=
        (Monoid.Coprod.map_injective hι Function.injective_id) (hφ_1.trans (map_one _).symm)
      have hu1 : u_H = 1 := hφ (hφ_u1.trans (map_one φ).symm)
      rw [← hu_eq, hu1, map_one]

/-! ## 2. General Private-Marker Theorem for Arbitrary Relators -/

private def equivFreeGroupOfSingletonOne (X : Type*) :
    PresentedGroup ({1} : Set (FreeGroup X)) ≃* FreeGroup X :=
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (f := FreeGroup.of)
      fun _ hr ↦ by rw [Set.mem_singleton_iff.mp hr, map_one])
    (PresentedGroup.mk {1})
    (by
      apply PresentedGroup.ext; intro x
      simp [PresentedGroup.of, PresentedGroup.toGroup_mk])
    (by
      apply FreeGroup.ext_hom; intro x
      simp [PresentedGroup.toGroup_mk])

private def freeGroupSumEquivCoprod (A B : Type u) :
    FreeGroup (A ⊕ B) ≃* (FreeGroup A ∗ FreeGroup B) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift (Sum.elim (Monoid.Coprod.inl ∘ FreeGroup.of)
      (Monoid.Coprod.inr ∘ FreeGroup.of)))
    (Monoid.Coprod.lift (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr))
    (by apply FreeGroup.ext_hom; intro x; cases x <;> simp [FreeGroup.map.of])
    (Monoid.Coprod.hom_ext
      (by apply FreeGroup.ext_hom; intro a; simp [FreeGroup.map.of])
      (by apply FreeGroup.ext_hom; intro b; simp [FreeGroup.map.of]))

private def presentedGroupMapInlEquivCoprod {A B : Type u} (r₀ : FreeGroup A) :
    PresentedGroup ({FreeGroup.map (Sum.inl : A → A ⊕ B) r₀} : Set (FreeGroup (A ⊕ B))) ≃*
      (PresentedGroup ({r₀} : Set (FreeGroup A)) ∗ FreeGroup B) := by
  let f : A ⊕ B → PresentedGroup ({r₀} : Set (FreeGroup A)) ∗ FreeGroup B :=
    Sum.elim (Monoid.Coprod.inl ∘ PresentedGroup.of) (Monoid.Coprod.inr ∘ FreeGroup.of)
  have hf_comp : (FreeGroup.lift f).comp (FreeGroup.map (Sum.inl : A → A ⊕ B)) =
      Monoid.Coprod.inl.comp (PresentedGroup.mk {r₀}) := by
    apply FreeGroup.ext_hom; intro a; simp [f, PresentedGroup.of]
  have hf_rel : ∀ w ∈ ({FreeGroup.map (Sum.inl : A → A ⊕ B) r₀} : Set (FreeGroup (A ⊕ B))),
      FreeGroup.lift f w = 1 := by
    rintro _ rfl
    rw [← MonoidHom.comp_apply, hf_comp, MonoidHom.comp_apply,
      PresentedGroup.one_of_mem rfl, map_one]
  let invL : PresentedGroup ({r₀} : Set (FreeGroup A)) →*
      PresentedGroup ({FreeGroup.map (Sum.inl : A → A ⊕ B) r₀} : Set (FreeGroup (A ⊕ B))) :=
    PresentedGroup.map (FreeGroup.map Sum.inl) (by rintro _ rfl; rfl)
  let invR : FreeGroup B →*
      PresentedGroup ({FreeGroup.map (Sum.inl : A → A ⊕ B) r₀} : Set (FreeGroup (A ⊕ B))) :=
    FreeGroup.lift (PresentedGroup.of ∘ Sum.inr)
  exact MonoidHom.toMulEquiv (PresentedGroup.toGroup hf_rel) (Monoid.Coprod.lift invL invR)
    (by
      apply PresentedGroup.ext; intro x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, PresentedGroup.of,
        PresentedGroup.toGroup_mk, FreeGroup.lift_apply_of]
      cases x with
      | inl a =>
        change Monoid.Coprod.lift invL invR (Monoid.Coprod.inl (PresentedGroup.of a)) = _
        simp only [Monoid.Coprod.lift_apply_inl]
        change PresentedGroup.mk _ (FreeGroup.map Sum.inl (FreeGroup.of a)) = _
        rw [FreeGroup.map.of]
      | inr b => simp [f, invR, PresentedGroup.of])
    (Monoid.Coprod.hom_ext
      (by
        apply PresentedGroup.ext; intro a
        change PresentedGroup.toGroup hf_rel
          (PresentedGroup.mk _ (FreeGroup.map Sum.inl (FreeGroup.of a))) = _
        rw [FreeGroup.map.of, PresentedGroup.toGroup_mk, FreeGroup.lift_apply_of]
        simp [f, PresentedGroup.of])
      (by
        apply FreeGroup.ext_hom; intro b
        simp [invR, PresentedGroup.of, f]))

private lemma presentedGroupMapInlEquivCoprod_of_inl {A B : Type u} (r₀ : FreeGroup A) (a : A) :
    presentedGroupMapInlEquivCoprod (B := B) r₀ (PresentedGroup.of (Sum.inl a)) =
      Monoid.Coprod.inl (PresentedGroup.of a) := by
  simp [presentedGroupMapInlEquivCoprod, PresentedGroup.of]

private lemma presentedGroupMapInlEquivCoprod_of_inr {A B : Type u} (r₀ : FreeGroup A) (b : B) :
    presentedGroupMapInlEquivCoprod (B := B) r₀ (PresentedGroup.of (Sum.inr b)) =
      Monoid.Coprod.inr (FreeGroup.of b) := by
  simp [presentedGroupMapInlEquivCoprod, PresentedGroup.of]

private lemma presentedGroupMapInlEquivCoprod_symm_inl_mk {A B : Type u} (r₀ : FreeGroup A)
    (g : FreeGroup A) :
    (presentedGroupMapInlEquivCoprod (B := B) r₀).symm
        (Monoid.Coprod.inl (PresentedGroup.mk {r₀} g)) =
      PresentedGroup.mk {FreeGroup.map (Sum.inl : A → A ⊕ B) r₀} (FreeGroup.map Sum.inl g) := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of a =>
    apply (presentedGroupMapInlEquivCoprod (B := B) r₀).injective
    rw [(presentedGroupMapInlEquivCoprod (B := B) r₀).apply_symm_apply]
    change _ = presentedGroupMapInlEquivCoprod (B := B) r₀ (PresentedGroup.of (Sum.inl a))
    rw [presentedGroupMapInlEquivCoprod_of_inl]; rfl
  | inv_of a ih => simp only [map_inv, ih]
  | mul x y ihx ihy => simp only [map_mul, ihx, ihy]

private lemma letterSet_freeGroupCongr {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (e : α₁ ≃ α₂) (g : FreeGroup α₁) :
    letterSet (FreeGroup.freeGroupCongr e g) = e '' letterSet g := by
  have hmap : (FreeGroup.freeGroupCongr e).toMonoidHom = FreeGroup.map e := rfl
  rw [← MulEquiv.coe_toMonoidHom, hmap]
  exact letterSet_map_of_injective e.injective g

private lemma mem_letterSet_liftToSubtype {α : Type u} [DecidableEq α]
    {P : α → Prop} {g : FreeGroup α} (hg : ∀ a ∈ g.toWord.map Prod.fst, P a)
    {i : {a : α // P a}} (hi : i.1 ∈ letterSet g) :
    i ∈ letterSet (liftToSubtype P g hg) := by
  rw [mem_letterSet_iff]
  have hi_mem : i.1 ∈ g.toWord.map Prod.fst := (mem_letterSet_iff (g := g)).mp hi
  rw [← map_fst_toWord_liftToSubtype P g hg, List.mem_map] at hi_mem
  rcases hi_mem with ⟨j, hj, hjeq⟩
  exact (Subtype.ext hjeq) ▸ hj

private lemma freeForSubstitutionFreeGroup_of_private_markers_same_univ
    {α β : Type u} [DecidableEq α] [DecidableEq β]
    {r : FreeGroup β} {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j))
    (hcr : FreeGroup.IsCyclicallyReduced r.toWord)
    (hsupp : r = 1 ∨ ∃ i₀ : β, i₀ ∈ letterSet r ∧
      a i₀ ∈ letterSet (cyclicallyReduce (FreeGroup.lift p r))) :
    FreeForSubstitutionFreeGroup p {r} := by
  classical
  rcases hsupp with rfl | ⟨i₀, hi₀, ha₀⟩
  · have hinj : Function.Injective (FreeGroup.lift p) :=
      lift_injective_of_private_markers ha_mem ha_priv
    let eDom := equivFreeGroupOfSingletonOne β
    let eCod : PresentedGroup (FreeGroup.lift p '' ({1} : Set (FreeGroup β))) ≃* FreeGroup α :=
      (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure (by simp))).trans
        (equivFreeGroupOfSingletonOne α)
    have hcomm : eCod.toMonoidHom.comp (freeForSubstFreeGroupHom p {1}) =
        (FreeGroup.lift p).comp eDom.toMonoidHom := by
      apply PresentedGroup.ext; intro i
      have hid : FreeGroup.lift (FreeGroup.of (α := α)) = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; intro x; simp
      change eCod (freeForSubstFreeGroupHom p {1} (PresentedGroup.of i)) =
        FreeGroup.lift p (eDom (PresentedGroup.of i))
      rw [freeForSubstFreeGroupHom_of]
      simp [eDom, eCod, equivFreeGroupOfSingletonOne, PresentedGroup.equivOfNormalClosureEq_mk,
        PresentedGroup.of, PresentedGroup.toGroup_mk, hid]
    rw [freeForSubstitutionFreeGroup_iff]
    have hinj_rhs : Function.Injective ((FreeGroup.lift p).comp eDom.toMonoidHom) :=
      hinj.comp eDom.injective
    rw [← hcomm, MonoidHom.coe_comp] at hinj_rhs
    exact hinj_rhs.of_comp
  · let β₁ := {i : β // i ∈ letterSet r}
    let β₂ := {i : β // i ∉ letterSet r}
    let eβ : β ≃ β₁ ⊕ β₂ :=
      { toFun := fun i ↦ if hi : i ∈ letterSet r then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i ↦ by by_cases hi : i ∈ letterSet r <;> simp [hi]
        right_inv := fun x ↦ by rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi] }
    have hβ_eq : FreeForSubstitutionFreeGroup p {r} ↔
        FreeForSubstitutionFreeGroup (p ∘ eβ.symm) {FreeGroup.freeGroupCongr eβ r} := by
      have h1 := freeForSubstitutionFreeGroup_congr_beta eβ (p ∘ eβ.symm) {r}
      have hcomp : (p ∘ eβ.symm) ∘ eβ = p := by ext x; simp
      rw [hcomp, Set.image_singleton] at h1
      exact h1
    rw [hβ_eq]
    let r₁ : FreeGroup β₁ :=
      liftToSubtype (· ∈ letterSet r) r fun i hi ↦ (mem_letterSet_iff (g := r)).mpr hi
    have hr₁_map : FreeGroup.map Subtype.val r₁ = r := map_liftToSubtype (· ∈ letterSet r) r _
    have hr₁_inl : FreeGroup.map (Sum.inl : β₁ → β₁ ⊕ β₂) r₁ = FreeGroup.freeGroupCongr eβ r := by
      have hcongr_val : FreeGroup.freeGroupCongr eβ r =
          FreeGroup.map (eβ : β → β₁ ⊕ β₂) r := rfl
      rw [hcongr_val, ← hr₁_map, ← MonoidHom.comp_apply]
      have hcomp : (FreeGroup.map (eβ : β → β₁ ⊕ β₂)).comp (FreeGroup.map Subtype.val) =
          FreeGroup.map (Sum.inl : β₁ → β₁ ⊕ β₂) := by
        ext ⟨i, hi⟩
        simp only [MonoidHom.comp_apply, FreeGroup.map.of, eβ, Equiv.coe_fn_mk, hi, ↓reduceDIte]
      rw [hcomp]
    let p_sum := p ∘ eβ.symm
    let α₁ := {x : α // ∀ j : β₂, x ≠ a j.1}
    let α₂ := {x : α // ∃ j : β₂, x = a j.1}
    let eα_part : α ≃ α₁ ⊕ α₂ :=
      { toFun := fun x ↦
          if hx : ∀ j : β₂, x ≠ a j.1 then Sum.inl ⟨x, hx⟩
          else Sum.inr ⟨x, by push Not at hx; exact hx⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x ↦ by by_cases hx : ∀ j : β₂, x ≠ a j.1 <;> simp [hx]
        right_inv := fun y ↦ by
          rcases y with ⟨x, hx⟩ | ⟨x, hx⟩
          · simp [hx]
          · have hnot : ¬ ∀ j : β₂, x ≠ a j.1 := by push Not; exact hx
            simp [hnot] }
    have ha_inj := injective_of_private_markers ha_mem ha_priv
    let e₂ : β₂ ≃ α₂ :=
      { toFun := fun j ↦ ⟨a j.1, j, rfl⟩
        invFun := fun y ↦ y.2.choose
        left_inv := fun j ↦ Subtype.ext (ha_inj (⟨a j.1, j, rfl⟩ : α₂).2.choose_spec.symm)
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec.symm }
    let eα' : α ≃ α₁ ⊕ β₂ := eα_part.trans ((Equiv.refl α₁).sumCongr e₂.symm)
    let Θ := FreeGroup.freeGroupCongr eα'
    have hΘ_eq := (freeForSubstitutionFreeGroup_congr_alpha Θ p_sum
      {FreeGroup.freeGroupCongr eβ r}).symm
    rw [hΘ_eq]
    let q_sum : β₁ ⊕ β₂ → FreeGroup (α₁ ⊕ β₂) := fun x ↦ Θ (p_sum x)
    have hp₁_sub : ∀ (i : β₁) (x : α), x ∈ letterSet (p i.1) → ∀ j : β₂, x ≠ a j.1 := by
      intro i x hx j hxeq
      subst hxeq
      exact ha_priv j.1 i.1 (fun h ↦ j.2 (h ▸ i.2)) hx
    let p₁ : β₁ → FreeGroup α₁ := fun i ↦
      liftToSubtype (fun x ↦ ∀ j : β₂, x ≠ a j.1) (p i.1) fun x hx ↦
        hp₁_sub i x ((mem_letterSet_iff (g := p i.1)).mpr hx)
    have hp₁_map : ∀ i : β₁, FreeGroup.map Subtype.val (p₁ i) = p i.1 :=
      fun i ↦ map_liftToSubtype _ (p i.1) _
    have hq_sum_inl : ∀ i : β₁, q_sum (Sum.inl i) = FreeGroup.map Sum.inl (p₁ i) := by
      intro i
      change (FreeGroup.freeGroupCongr eα') (p i.1) = _
      have hΘ_map : (FreeGroup.freeGroupCongr eα').toMonoidHom = FreeGroup.map eα' := rfl
      rw [← MulEquiv.coe_toMonoidHom, hΘ_map, ← hp₁_map i, ← MonoidHom.comp_apply]
      congr 1
      apply FreeGroup.ext_hom; intro ⟨x, hx⟩
      simp [eα', eα_part, hx]
    let a₁ : β₁ → α₁ := fun i ↦ ⟨a i.1, fun j h ↦ j.2 ((ha_inj h) ▸ i.2)⟩
    have ha₁_mem : ∀ i : β₁, a₁ i ∈ letterSet (p₁ i) := by
      intro i
      have hm := ha_mem i.1
      rw [← hp₁_map i, letterSet_map_of_injective Subtype.val_injective] at hm
      rcases hm with ⟨x, hx, hxeq⟩
      have hx_eq : x = a₁ i := Subtype.ext hxeq
      rwa [← hx_eq]
    have ha₁_priv : ∀ i j : β₁, j ≠ i → a₁ i ∉ letterSet (p₁ j) := by
      intro i j hij hmem
      have hmem' : (a₁ i).1 ∈ letterSet (p j.1) := by
        rw [← hp₁_map j, letterSet_map_of_injective Subtype.val_injective]
        exact ⟨a₁ i, hmem, rfl⟩
      exact ha_priv i.1 j.1 (fun h ↦ hij (Subtype.ext h)) hmem'
    have hr₁_cr : FreeGroup.IsCyclicallyReduced r₁.toWord :=
      isCyclicallyReduced_of_map_injective Subtype.val_injective (hr₁_map.symm ▸ hcr)
    have hr₁_all : ∀ i : β₁, i ∈ letterSet (cyclicallyReduce r₁) := fun i ↦ by
      rw [cyclicallyReduce_eq_self hr₁_cr]
      exact mem_letterSet_liftToSubtype _ i.2
    have hι₀_inj : FreeForSubstitutionFreeGroup p₁ {r₁} :=
      freeForSubstitutionFreeGroup_of_private_markers_of_all_mem hr₁_all ha₁_mem ha₁_priv
    let s₀ : FreeGroup α₁ := FreeGroup.lift p₁ r₁
    have hs₀_map : FreeGroup.map Subtype.val s₀ = FreeGroup.lift p r := by
      have h1 : (FreeGroup.map (Subtype.val : α₁ → α)).comp (FreeGroup.lift p₁) =
          (FreeGroup.lift p).comp (FreeGroup.map Subtype.val) := by
        ext i; simp [hp₁_map]
      change FreeGroup.map Subtype.val (FreeGroup.lift p₁ r₁) = _
      rw [← MonoidHom.comp_apply, h1, MonoidHom.comp_apply, hr₁_map]
    have hlift_q_sum : FreeGroup.lift q_sum (FreeGroup.freeGroupCongr eβ r) =
        FreeGroup.map Sum.inl s₀ := by
      rw [← hr₁_inl, ← MonoidHom.comp_apply]
      have h1 : (FreeGroup.lift q_sum).comp (FreeGroup.map Sum.inl) =
          (FreeGroup.map Sum.inl).comp (FreeGroup.lift p₁) := by
        ext i; simp [hq_sum_inl]
      rw [h1, MonoidHom.comp_apply]
    let γ := {x : α₁ // ∀ i : β₁, x.1 ≠ a i.1}
    have hs₀_cr_mem : a₁ ⟨i₀, hi₀⟩ ∈ letterSet (cyclicallyReduce s₀) := by
      have hcr_map : FreeGroup.IsCyclicallyReduced
          (FreeGroup.map (Subtype.val : α₁ → α) (cyclicallyReduce s₀)).toWord := by
        rw [FreeGroup.toWord_map_of_injective Subtype.val_injective]
        exact FreeGroup.isCyclicallyReduced_map_prod_id Subtype.val_injective
          (isCyclicallyReduced_cyclicallyReduce s₀)
      have hconj :
          IsConj (FreeGroup.lift p r) (FreeGroup.map Subtype.val (cyclicallyReduce s₀)) := by
        rw [← hs₀_map]
        exact MonoidHom.map_isConj (FreeGroup.map Subtype.val) (isConj_cyclicallyReduce s₀)
      have hlet_eq := letterSet_eq_of_isCyclicallyReduced_of_isConj
        (isCyclicallyReduced_cyclicallyReduce (FreeGroup.lift p r)) hcr_map
        ((isConj_cyclicallyReduce (FreeGroup.lift p r)).symm.trans hconj)
      rw [hlet_eq, letterSet_map_of_injective Subtype.val_injective] at ha₀
      rcases ha₀ with ⟨x, hx, hxeq⟩
      have hx_eq : x = a₁ ⟨i₀, hi₀⟩ := Subtype.ext hxeq
      rwa [← hx_eq]
    let ι : FreeGroup γ →* PresentedGroup ({s₀} : Set (FreeGroup α₁)) :=
      (PresentedGroup.mk {s₀}).comp (FreeGroup.map fun c : γ ↦ c.1)
    have hι_inj : Function.Injective ι := by
      let a₀' : α₁ := a₁ ⟨i₀, hi₀⟩
      let inj_sub : γ → {x : α₁ // x ≠ a₀'} := fun c ↦
        ⟨c.1, fun h ↦ c.2 ⟨i₀, hi₀⟩ (congrArg Subtype.val h)⟩
      have hinj_sub : Function.Injective inj_sub := fun c₁ c₂ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
      let e_conj := PresentedGroup.equivOfIsConjSingleton (isConj_cyclicallyReduce s₀)
      have hfrei : Function.Injective (FreeGroup.lift fun x : {x : α₁ // x ≠ a₀'} ↦
          (PresentedGroup.of x.1 : PresentedGroup ({cyclicallyReduce s₀} : Set (FreeGroup α₁)))) :=
        PresentedGroup.magnus_freiheitssatz (isCyclicallyReduced_cyclicallyReduce s₀)
          ((mem_letterSet_iff (g := cyclicallyReduce s₀)).mp hs₀_cr_mem)
      have hcomp_ι : e_conj.toMonoidHom.comp ι =
          (FreeGroup.lift fun x : {x : α₁ // x ≠ a₀'} ↦
            (PresentedGroup.of x.1 : PresentedGroup ({cyclicallyReduce s₀} : Set _))).comp
            (FreeGroup.map inj_sub) := by
        apply FreeGroup.ext_hom; intro c
        simp [ι, e_conj, inj_sub, equivOfIsConjSingleton_mk, PresentedGroup.of]
      have hinj_rhs : Function.Injective ((FreeGroup.lift fun x : {x : α₁ // x ≠ a₀'} ↦
          (PresentedGroup.of x.1 : PresentedGroup ({cyclicallyReduce s₀} : Set _))).comp
          (FreeGroup.map inj_sub)) :=
        hfrei.comp (FreeGroup.map_injective hinj_sub)
      rw [← hcomp_ι, MonoidHom.coe_comp] at hinj_rhs
      exact hinj_rhs.of_comp
    have hq₂_sub : ∀ (j : β₂) (y : α₁ ⊕ β₂),
        y ∈ letterSet (q_sum (Sum.inr j)) →
        (match y with | Sum.inl x => ∀ i : β₁, x.1 ≠ a i.1 | Sum.inr _ => True) := by
      intro j y hy
      rcases y with ⟨x, hx⟩ | k
      · intro i hi
        have hmem_p : a i.1 ∈ letterSet (p j.1) := by
          have hq : Θ (p j.1) = q_sum (Sum.inr j) := rfl
          rw [← hq, letterSet_freeGroupCongr] at hy
          rcases hy with ⟨z, hz, hzeq⟩
          have hzx : z = a i.1 := by
            have hin : ∀ u : α, (Sum.elim Subtype.val (fun k : β₂ ↦ a k.1) (eα' u)) = u := by
              intro u
              by_cases hu : ∀ k : β₂, u ≠ a k.1
              · simp [eα', eα_part, hu]
              · push Not at hu
                rcases hu with ⟨k, rfl⟩
                have hnot : ¬ ∀ k' : β₂, a k.1 ≠ a k'.1 := fun h ↦ h k rfl
                have he₂ : e₂.symm ⟨a k.1, k, rfl⟩ = k := e₂.left_inv k
                simp [eα', eα_part, hnot, he₂]
            have h1 := congrArg (Sum.elim Subtype.val (fun k : β₂ ↦ a k.1)) hzeq
            rw [hin z] at h1
            exact h1.trans hi
          rwa [← hzx]
        exact ha_priv i.1 j.1 (fun (h : j.1 = i.1) ↦ j.2 (h.symm ▸ i.2)) hmem_p
      · trivial
    let P_γ : α₁ ⊕ β₂ → Prop
      | Sum.inl x => ∀ i : β₁, x.1 ≠ a i.1
      | Sum.inr _ => True
    let e_γ : {y : α₁ ⊕ β₂ // P_γ y} ≃ γ ⊕ β₂ :=
      { toFun := fun ⟨y, hy⟩ ↦ match y, hy with
          | Sum.inl x, hx => Sum.inl ⟨x, hx⟩
          | Sum.inr k, _ => Sum.inr k
        invFun := Sum.elim (fun c ↦ ⟨Sum.inl c.1, c.2⟩) (fun k ↦ ⟨Sum.inr k, trivial⟩)
        left_inv := fun ⟨y, hy⟩ ↦ by cases y <;> rfl
        right_inv := fun z ↦ by cases z <;> rfl }
    let q₂ : β₂ → FreeGroup (γ ⊕ β₂) := fun j ↦
      FreeGroup.freeGroupCongr e_γ (liftToSubtype P_γ (q_sum (Sum.inr j)) fun y hy ↦
        hq₂_sub j y ((mem_letterSet_iff (g := q_sum (Sum.inr j))).mpr hy))
    have hq₂_map : ∀ j : β₂, FreeGroup.map (Sum.map Subtype.val id) (q₂ j) = q_sum (Sum.inr j) := by
      intro j
      have hsub := map_liftToSubtype P_γ (q_sum (Sum.inr j)) fun y hy ↦
        hq₂_sub j y ((mem_letterSet_iff (g := q_sum (Sum.inr j))).mpr hy)
      have hcomp : (FreeGroup.map (Sum.map (Subtype.val : γ → α₁) id)).comp
          (FreeGroup.freeGroupCongr e_γ).toMonoidHom = FreeGroup.map Subtype.val := by
        ext ⟨y, hy⟩; cases y <;> rfl
      rw [← hsub, ← hcomp]; rfl
    have hq₂_mem : ∀ j : β₂, Sum.inr j ∈ letterSet (q₂ j) := by
      intro j
      have hm : Sum.inr j ∈ letterSet (q_sum (Sum.inr j)) := by
        change Sum.inr j ∈ letterSet (Θ (p j.1))
        rw [letterSet_freeGroupCongr]
        refine ⟨a j.1, ha_mem j.1, ?_⟩
        have hnot : ¬ ∀ k : β₂, a j.1 ≠ a k.1 := fun h ↦ h j rfl
        have he₂ : e₂.symm ⟨a j.1, j, rfl⟩ = j := e₂.left_inv j
        simp [eα', eα_part, hnot, he₂]
      rw [← hq₂_map j, letterSet_map_of_injective
        (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩)] at hm
      rcases hm with ⟨z, hz, hzeq⟩
      rcases z with c | k
      · simp at hzeq
      · simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hzeq
        rwa [hzeq] at hz
    have hq₂_priv : ∀ j k : β₂, k ≠ j → Sum.inr k ∉ letterSet (q₂ j) := by
      intro j k hkj hmem
      have hmem' : Sum.inr k ∈ letterSet (q_sum (Sum.inr j)) := by
        rw [← hq₂_map j, letterSet_map_of_injective
          (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩)]
        exact ⟨Sum.inr k, hmem, rfl⟩
      change Sum.inr k ∈ letterSet (Θ (p j.1)) at hmem'
      rw [letterSet_freeGroupCongr] at hmem'
      rcases hmem' with ⟨z, hz, hzeq⟩
      have hzk : z = a k.1 := eα'.eq_symm_apply.mpr hzeq
      subst hzk
      exact ha_priv k.1 j.1 (fun h ↦ hkj (Subtype.ext h.symm)) hz
    have hsplit_inj := freeSplit_lift_injective hq₂_mem hq₂_priv
    let eFG := freeGroupSumEquivCoprod γ β₂
    let φ₀ : (FreeGroup γ ∗ FreeGroup β₂) →* (FreeGroup γ ∗ FreeGroup β₂) :=
      eFG.toMonoidHom.comp
        ((FreeGroup.lift (Sum.elim (fun c : γ ↦ FreeGroup.of (Sum.inl c)) q₂)).comp
          eFG.symm.toMonoidHom)
    have hφ₀_inj : Function.Injective φ₀ :=
      eFG.injective.comp (hsplit_inj.comp eFG.symm.injective)
    have hφ₀_inl : ∀ h : FreeGroup γ, φ₀ (Monoid.Coprod.inl h) = Monoid.Coprod.inl h := by
      intro h
      induction h using FreeGroup.induction_on with
      | one => simp
      | of c =>
        change eFG (FreeGroup.lift _ (eFG.symm (Monoid.Coprod.inl (FreeGroup.of c)))) = _
        simp [eFG, freeGroupSumEquivCoprod]
      | inv_of c ih => rw [map_inv, map_inv, ih]
      | mul x y ihx ihy => simp only [map_mul, ihx, ihy]
    let eRel : PresentedGroup ({FreeGroup.freeGroupCongr eβ r} : Set (FreeGroup (β₁ ⊕ β₂))) ≃*
        PresentedGroup ({FreeGroup.map (Sum.inl : β₁ → β₁ ⊕ β₂) r₁} :
          Set (FreeGroup (β₁ ⊕ β₂))) :=
      PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure (by rw [hr₁_inl]))
    let eDom := presentedGroupMapInlEquivCoprod (B := β₂) r₁
    let eCod := presentedGroupMapInlEquivCoprod (B := β₂) s₀
    let e₀_sub : PresentedGroup (FreeGroup.lift p₁ '' ({r₁} : Set (FreeGroup β₁))) ≃*
        PresentedGroup ({s₀} : Set (FreeGroup α₁)) :=
      PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure Set.image_singleton)
    let ψ₁ : (PresentedGroup ({r₁} : Set (FreeGroup β₁)) ∗ FreeGroup β₂) →*
        (PresentedGroup ({s₀} : Set (FreeGroup α₁)) ∗ FreeGroup β₂) :=
      Monoid.Coprod.map (e₀_sub.toMonoidHom.comp (freeForSubstFreeGroupHom p₁ {r₁}))
        (MonoidHom.id (FreeGroup β₂))
    have hψ₁_inj : Function.Injective ψ₁ :=
      Monoid.Coprod.map_injective
        (e₀_sub.injective.comp (freeForSubstitutionFreeGroup_iff.mp hι₀_inj))
        Function.injective_id
    let ψ₂ : (PresentedGroup ({s₀} : Set (FreeGroup α₁)) ∗ FreeGroup β₂) →*
        (PresentedGroup ({s₀} : Set (FreeGroup α₁)) ∗ FreeGroup β₂) :=
      Monoid.Coprod.lift Monoid.Coprod.inl
        ((Monoid.Coprod.map ι (MonoidHom.id (FreeGroup β₂))).comp (φ₀.comp Monoid.Coprod.inr))
    have hψ₂_inj : Function.Injective ψ₂ :=
      coprod_lift_injective_of_subgroup_subst ι hι_inj φ₀ hφ₀_inj hφ₀_inl
    let eFix : PresentedGroup ({FreeGroup.map (Sum.inl : α₁ → α₁ ⊕ β₂) s₀} :
          Set (FreeGroup (α₁ ⊕ β₂))) ≃*
        PresentedGroup (FreeGroup.lift q_sum ''
          ({FreeGroup.freeGroupCongr eβ r} : Set (FreeGroup (β₁ ⊕ β₂)))) :=
      PresentedGroup.equivOfNormalClosureEq
        (congrArg Subgroup.normalClosure (by rw [Set.image_singleton, hlift_q_sum]))
    let bigHom : PresentedGroup ({FreeGroup.freeGroupCongr eβ r} : Set (FreeGroup (β₁ ⊕ β₂))) →*
        PresentedGroup (FreeGroup.lift q_sum ''
          ({FreeGroup.freeGroupCongr eβ r} : Set (FreeGroup (β₁ ⊕ β₂)))) :=
      eFix.toMonoidHom.comp (eCod.symm.toMonoidHom.comp (ψ₂.comp
        (ψ₁.comp (eDom.toMonoidHom.comp eRel.toMonoidHom))))
    have hbig_inj : Function.Injective bigHom :=
      eFix.injective.comp (eCod.symm.injective.comp (hψ₂_inj.comp
        (hψ₁_inj.comp (eDom.injective.comp eRel.injective))))
    have hcod_fg_map :
        (eCod.symm.toMonoidHom.comp ((Monoid.Coprod.map ι (MonoidHom.id (FreeGroup β₂))).comp
          eFG.toMonoidHom)) =
          (PresentedGroup.mk {FreeGroup.map (Sum.inl : α₁ → α₁ ⊕ β₂) s₀}).comp
            (FreeGroup.map (Sum.map (Subtype.val : γ → α₁) id)) := by
      apply FreeGroup.ext_hom; intro x
      cases x with
      | inl c =>
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.map.of]
        have h1 : eFG (FreeGroup.of (Sum.inl c)) = Monoid.Coprod.inl (FreeGroup.of c) := by
          simp [eFG, freeGroupSumEquivCoprod]
        rw [h1, Monoid.Coprod.map_apply_inl]
        change eCod.symm (Monoid.Coprod.inl (PresentedGroup.mk {s₀} (FreeGroup.of c.1))) = _
        rw [presentedGroupMapInlEquivCoprod_symm_inl_mk]
        simp
      | inr k =>
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.map.of]
        have h1 : eFG (FreeGroup.of (Sum.inr k)) = Monoid.Coprod.inr (FreeGroup.of k) := by
          simp [eFG, freeGroupSumEquivCoprod]
        rw [h1, Monoid.Coprod.map_apply_inr, MonoidHom.id_apply]
        apply eCod.injective
        rw [eCod.apply_symm_apply]
        change _ = eCod (PresentedGroup.of (Sum.inr k))
        rw [presentedGroupMapInlEquivCoprod_of_inr]
    have hbig_eq : bigHom = freeForSubstFreeGroupHom q_sum {FreeGroup.freeGroupCongr eβ r} := by
      apply PresentedGroup.ext; intro x
      cases x with
      | inl i =>
        change eFix (eCod.symm (ψ₂ (ψ₁ (eDom (eRel (PresentedGroup.of (Sum.inl i))))))) = _
        have heRel : eRel (PresentedGroup.of (Sum.inl i)) = PresentedGroup.of (Sum.inl i) :=
          PresentedGroup.equivOfNormalClosureEq_mk _ _
        rw [heRel, presentedGroupMapInlEquivCoprod_of_inl]
        change eFix (eCod.symm (ψ₂ (Monoid.Coprod.inl (e₀_sub (freeForSubstFreeGroupHom p₁ {r₁}
          (PresentedGroup.of i)))))) = _
        rw [freeForSubstFreeGroupHom_of, PresentedGroup.equivOfNormalClosureEq_mk]
        change eFix (eCod.symm (Monoid.Coprod.inl (PresentedGroup.mk {s₀} (p₁ i)))) = _
        rw [presentedGroupMapInlEquivCoprod_symm_inl_mk, ← hq_sum_inl i]
        simp [eFix, PresentedGroup.equivOfNormalClosureEq_mk, freeForSubstFreeGroupHom_of]
      | inr j =>
        change eFix (eCod.symm (ψ₂ (ψ₁ (eDom (eRel (PresentedGroup.of (Sum.inr j))))))) = _
        have heRel : eRel (PresentedGroup.of (Sum.inr j)) = PresentedGroup.of (Sum.inr j) :=
          PresentedGroup.equivOfNormalClosureEq_mk _ _
        rw [heRel, presentedGroupMapInlEquivCoprod_of_inr]
        have hψ₁_inr : ψ₁ (Monoid.Coprod.inr (FreeGroup.of j)) =
            Monoid.Coprod.inr (FreeGroup.of j) := by simp [ψ₁]
        rw [hψ₁_inr]
        have hψ₂_inr : ψ₂ (Monoid.Coprod.inr (FreeGroup.of j)) =
            (Monoid.Coprod.map ι (MonoidHom.id (FreeGroup β₂)))
              (φ₀ (Monoid.Coprod.inr (FreeGroup.of j))) := by simp [ψ₂]
        rw [hψ₂_inr]
        have hφ₀_inr : φ₀ (Monoid.Coprod.inr (FreeGroup.of j)) = eFG (q₂ j) := by
          change eFG (FreeGroup.lift _ (eFG.symm (Monoid.Coprod.inr (FreeGroup.of j)))) = _
          have heFG : eFG.symm (Monoid.Coprod.inr (FreeGroup.of j)) =
              FreeGroup.of (Sum.inr j) := by simp [eFG, freeGroupSumEquivCoprod]
          rw [heFG, FreeGroup.lift_apply_of]
          simp
        rw [hφ₀_inr]
        have hstep :
            eCod.symm ((Monoid.Coprod.map ι (MonoidHom.id (FreeGroup β₂))) (eFG (q₂ j))) =
              PresentedGroup.mk {FreeGroup.map (Sum.inl : α₁ → α₁ ⊕ β₂) s₀}
                (q_sum (Sum.inr j)) := by
          have hcomp_app := DFunLike.congr_fun hcod_fg_map (q₂ j)
          simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hq₂_map j] using hcomp_app
        rw [hstep]
        simp [eFix, PresentedGroup.equivOfNormalClosureEq_mk, freeForSubstFreeGroupHom_of]
    rw [freeForSubstitutionFreeGroup_iff, ← hbig_eq]
    exact hbig_inj

/-- **Theorem 3.8 (General Omitted-Generator Form)** (L1130–1139):
for any alphabet `β`, relator `r : FreeGroup β`, and private-marker family `p : β → FreeGroup α`,
`p` is free for substitution into `PresentedGroup {r}` provided that either `r = 1` or some
generator `i₀ ∈ letterSet (cyclicallyReduce r)` retains its private marker `a i₀` in
`letterSet (cyclicallyReduce (FreeGroup.lift p r))`. -/
theorem freeForSubstitutionFreeGroup_of_private_markers_of_mem_cyclicallyReduce_lift
    {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {r : FreeGroup β} {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j))
    (hsupp : r = 1 ∨ ∃ i₀ : β, i₀ ∈ letterSet (cyclicallyReduce r) ∧
      a i₀ ∈ letterSet (cyclicallyReduce (FreeGroup.lift p r))) :
    FreeForSubstitutionFreeGroup p {r} := by
  classical
  rw [freeForSubstitutionFreeGroup_singleton_of_isConj (isConj_cyclicallyReduce r)]
  let eα : α ≃ ULift.{v} α := Equiv.ulift.symm
  let eβ : β ≃ ULift.{u} β := Equiv.ulift.symm
  let Θα := FreeGroup.freeGroupCongr eα
  let Θβ := FreeGroup.freeGroupCongr eβ
  let r' : FreeGroup (ULift.{u} β) := Θβ (cyclicallyReduce r)
  let p' : ULift.{u} β → FreeGroup (ULift.{v} α) := fun i ↦ Θα (p (eβ.symm i))
  let a' : ULift.{u} β → ULift.{v} α := fun i ↦ eα (a (eβ.symm i))
  have ha'_mem : ∀ i, a' i ∈ letterSet (p' i) := by
    intro i; simp only [p', a', Θα, letterSet_freeGroupCongr]
    exact ⟨a (eβ.symm i), ha_mem _, rfl⟩
  have ha'_priv : ∀ i j, j ≠ i → a' i ∉ letterSet (p' j) := by
    intro i j hij hmem
    simp only [p', a', Θα, letterSet_freeGroupCongr, Set.mem_image] at hmem
    rcases hmem with ⟨x, hx, hxeq⟩
    exact ha_priv (eβ.symm i) (eβ.symm j) (fun h ↦ hij (eβ.symm.injective h))
      (eα.injective hxeq ▸ hx)
  have hcr' : FreeGroup.IsCyclicallyReduced r'.toWord := by
    change FreeGroup.IsCyclicallyReduced (FreeGroup.map (eβ : β → ULift.{u} β)
      (cyclicallyReduce r)).toWord
    rw [FreeGroup.toWord_map_of_injective eβ.injective]
    exact FreeGroup.isCyclicallyReduced_map_prod_id eβ.injective
      (isCyclicallyReduced_cyclicallyReduce r)
  have hsupp' : r' = 1 ∨ ∃ i₀', i₀' ∈ letterSet r' ∧
      a' i₀' ∈ letterSet (cyclicallyReduce (FreeGroup.lift p' r')) := by
    rcases hsupp with rfl | ⟨i₀, hi₀, ha₀⟩
    · left
      have h1 : cyclicallyReduce (1 : FreeGroup β) = 1 := by
        rw [cyclicallyReduce_def, FreeGroup.toWord_one]; simp [← FreeGroup.one_eq_mk]
      simp [r', h1]
    · right
      refine ⟨eβ i₀, ?_, ?_⟩
      · simp only [r', Θβ, letterSet_freeGroupCongr]; exact ⟨i₀, hi₀, rfl⟩
      · have hlift_eq : FreeGroup.lift p' r' = Θα (FreeGroup.lift p (cyclicallyReduce r)) := by
          have hc : (FreeGroup.lift p').comp Θβ.toMonoidHom =
              Θα.toMonoidHom.comp (FreeGroup.lift p) := by
            apply FreeGroup.ext_hom; intro x; simp [p', Θβ, Θα]
          exact DFunLike.congr_fun hc (cyclicallyReduce r)
        have hconj_lift : IsConj (FreeGroup.lift p r) (FreeGroup.lift p (cyclicallyReduce r)) :=
          MonoidHom.map_isConj (FreeGroup.lift p) (isConj_cyclicallyReduce r)
        have hcr_map : FreeGroup.IsCyclicallyReduced
            (Θα (cyclicallyReduce (FreeGroup.lift p r))).toWord := by
          change FreeGroup.IsCyclicallyReduced (FreeGroup.map (eα : α → ULift.{v} α)
            (cyclicallyReduce (FreeGroup.lift p r))).toWord
          rw [FreeGroup.toWord_map_of_injective eα.injective]
          exact FreeGroup.isCyclicallyReduced_map_prod_id eα.injective
            (isCyclicallyReduced_cyclicallyReduce _)
        have hconj' :
            IsConj (FreeGroup.lift p' r') (Θα (cyclicallyReduce (FreeGroup.lift p r))) := by
          rw [hlift_eq]
          exact MonoidHom.map_isConj Θα.toMonoidHom
            (hconj_lift.symm.trans (isConj_cyclicallyReduce (FreeGroup.lift p r)))
        have hlet := letterSet_eq_of_isCyclicallyReduced_of_isConj
          (isCyclicallyReduced_cyclicallyReduce (FreeGroup.lift p' r')) hcr_map
          ((isConj_cyclicallyReduce (FreeGroup.lift p' r')).symm.trans hconj')
        rw [hlet, letterSet_freeGroupCongr]
        exact ⟨a i₀, ha₀, by simp [a']⟩
  have hres := freeForSubstitutionFreeGroup_of_private_markers_same_univ
    ha'_mem ha'_priv hcr' hsupp'
  have hβ_eq : FreeForSubstitutionFreeGroup p {cyclicallyReduce r} ↔
      FreeForSubstitutionFreeGroup (p ∘ eβ.symm) {r'} := by
    have h1 := freeForSubstitutionFreeGroup_congr_beta eβ (p ∘ eβ.symm) {cyclicallyReduce r}
    have hcomp : (p ∘ eβ.symm) ∘ eβ = p := by ext x; simp
    rw [hcomp, Set.image_singleton] at h1
    exact h1
  rw [hβ_eq]
  exact (freeForSubstitutionFreeGroup_congr_alpha Θα (p ∘ eβ.symm) {r'}).mp hres

private lemma mem_cyclicallyReduce_lift_of_support {α : Type u} {β : Type v} [DecidableEq α]
    [DecidableEq β] (r : FreeGroup β) (p : β → FreeGroup α) (a₀ : α)
    (h : a₀ ∈ letterSet (cyclicallyReduce (FreeGroup.lift
      (fun i : {i : β // i ∈ letterSet (cyclicallyReduce r)} ↦ p i.1)
      (liftToSubtype (· ∈ letterSet (cyclicallyReduce r)) (cyclicallyReduce r)
        fun _ hi ↦ (mem_letterSet_iff (g := cyclicallyReduce r)).mpr hi)))) :
    a₀ ∈ letterSet (cyclicallyReduce (FreeGroup.lift p r)) := by
  let r₁ := liftToSubtype (· ∈ letterSet (cyclicallyReduce r)) (cyclicallyReduce r)
    fun i hi ↦ (mem_letterSet_iff (g := cyclicallyReduce r)).mpr hi
  have hr₁_map : FreeGroup.map Subtype.val r₁ = cyclicallyReduce r := map_liftToSubtype _ _ _
  have hcomp_lift : FreeGroup.lift (fun i ↦ p i.1) r₁ = FreeGroup.lift p (cyclicallyReduce r) := by
    have h1 : (FreeGroup.lift p).comp (FreeGroup.map Subtype.val) =
        FreeGroup.lift fun i : {i : β // i ∈ letterSet (cyclicallyReduce r)} ↦ p i.1 := by
      ext i; rfl
    rw [← h1, MonoidHom.comp_apply, hr₁_map]
  rw [hcomp_lift] at h
  have hconj_lift : IsConj (FreeGroup.lift p r) (FreeGroup.lift p (cyclicallyReduce r)) :=
    MonoidHom.map_isConj (FreeGroup.lift p) (isConj_cyclicallyReduce r)
  have hlet_eq := letterSet_eq_of_isCyclicallyReduced_of_isConj
    (isCyclicallyReduced_cyclicallyReduce (FreeGroup.lift p r))
    (isCyclicallyReduced_cyclicallyReduce (FreeGroup.lift p (cyclicallyReduce r)))
    ((isConj_cyclicallyReduce (FreeGroup.lift p r)).symm.trans
      (hconj_lift.trans (isConj_cyclicallyReduce (FreeGroup.lift p (cyclicallyReduce r)))))
  exact hlet_eq ▸ h

/-- **Theorem 3.8 (At-Least-Two-Generator Support Case)** (L1130–1139):
whenever `cyclicallyReduce r` contains at least two distinct letters of `β`, any private-marker
family `p : β → FreeGroup α` is free for substitution into `PresentedGroup {r}` without requiring
the pieces `p i` to be cyclically reduced. -/
theorem freeForSubstitutionFreeGroup_of_private_markers_of_nontrivial_support
    {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {r : FreeGroup β} {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j))
    (h2 : ∃ i₁ i₂ : β, i₁ ≠ i₂ ∧
      i₁ ∈ letterSet (cyclicallyReduce r) ∧ i₂ ∈ letterSet (cyclicallyReduce r)) :
    FreeForSubstitutionFreeGroup p {r} := by
  classical
  rcases h2 with ⟨i₁, i₂, hi₁₂, hi₁, hi₂⟩
  let β₁ := {i : β // i ∈ letterSet (cyclicallyReduce r)}
  have instNT : Nontrivial β₁ := ⟨⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, fun h ↦ hi₁₂ (congrArg Subtype.val h)⟩⟩
  let r₁ := liftToSubtype (· ∈ letterSet (cyclicallyReduce r)) (cyclicallyReduce r)
    fun i hi ↦ (mem_letterSet_iff (g := cyclicallyReduce r)).mpr hi
  have hr₁_cr : FreeGroup.IsCyclicallyReduced r₁.toWord :=
    isCyclicallyReduced_of_map_injective Subtype.val_injective
      ((map_liftToSubtype (· ∈ letterSet (cyclicallyReduce r)) _ _).symm ▸
        isCyclicallyReduced_cyclicallyReduce r)
  have hmem := @mem_letterSet_conj_of_private_markers α β₁ _ _ instNT r₁ hr₁_cr
    (fun i ↦ mem_letterSet_liftToSubtype _ i.2) (fun i ↦ p i.1) (fun i ↦ a i.1)
    (fun i ↦ ha_mem i.1) (fun i j hij ↦ ha_priv i.1 j.1 (fun h ↦ hij (Subtype.ext h)))
    (cyclicallyReduce (FreeGroup.lift (fun i : β₁ ↦ p i.1) r₁))
    (isCyclicallyReduced_cyclicallyReduce _) (isConj_cyclicallyReduce _) ⟨i₁, hi₁⟩
  exact freeForSubstitutionFreeGroup_of_private_markers_of_mem_cyclicallyReduce_lift
    ha_mem ha_priv (Or.inr ⟨i₁, hi₁, mem_cyclicallyReduce_lift_of_support r p (a i₁) hmem⟩)

/-- **Theorem 3.8 (Surviving-Marker Case)**: if every private marker `a i` survives cyclic
reduction of `p i`, then `p` is free for substitution into `PresentedGroup {r}` for every
`r : FreeGroup β` (including relators omitting some generators of `β`). -/
theorem freeForSubstitutionFreeGroup_of_private_markers_of_mem_cyclicallyReduce
    {α : Type u} {β : Type v} [DecidableEq α]
    {p : β → FreeGroup α} {a : β → α}
    (ha_cr : ∀ i : β, a i ∈ letterSet (cyclicallyReduce (p i)))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j))
    (r : FreeGroup β) :
    FreeForSubstitutionFreeGroup p {r} := by
  classical
  have ha_mem : ∀ i : β, a i ∈ letterSet (p i) :=
    fun i ↦ letterSet_cyclicallyReduce_subset (p i) (ha_cr i)
  refine freeForSubstitutionFreeGroup_of_private_markers_of_mem_cyclicallyReduce_lift
    ha_mem ha_priv ?_
  by_cases hr1 : r = 1
  · exact Or.inl hr1
  · right
    have hcr_ne : cyclicallyReduce r ≠ 1 := fun h0 ↦ by
      rcases isConj_iff.mp (isConj_cyclicallyReduce r) with ⟨c, hc⟩
      rw [h0] at hc; exact hr1 (by simpa using hc)
    obtain ⟨i₀, hi₀⟩ := (Set.nonempty_iff_ne_empty.mpr
      (mt letterSet_eq_empty_iff.mp hcr_ne) : (letterSet (cyclicallyReduce r)).Nonempty)
    let β₁ := {i : β // i ∈ letterSet (cyclicallyReduce r)}
    let r₁ := liftToSubtype (· ∈ letterSet (cyclicallyReduce r)) (cyclicallyReduce r)
      fun i hi ↦ (mem_letterSet_iff (g := cyclicallyReduce r)).mpr hi
    have hr₁_cr : FreeGroup.IsCyclicallyReduced r₁.toWord :=
      isCyclicallyReduced_of_map_injective Subtype.val_injective
        ((map_liftToSubtype (· ∈ letterSet (cyclicallyReduce r)) _ _).symm ▸
          isCyclicallyReduced_cyclicallyReduce r)
    have hmem := mem_letterSet_conj_of_private_markers_cyclicallyReduce hr₁_cr
      (fun i : β₁ ↦ mem_letterSet_liftToSubtype _ i.2)
      (fun i ↦ ha_cr i.1) (fun i j hij ↦ ha_priv i.1 j.1 (fun h ↦ hij (Subtype.ext h)))
      (isCyclicallyReduced_cyclicallyReduce (FreeGroup.lift (fun i : β₁ ↦ p i.1) r₁))
      (isConj_cyclicallyReduce _) ⟨i₀, hi₀⟩
    exact ⟨i₀, hi₀, mem_cyclicallyReduce_lift_of_support r p (a i₀) hmem⟩

/-- If every private marker `a i` survives cyclic reduction of `p i`, then `p` satisfies
`FreeForOneRelator p`. -/
theorem freeForOneRelator_of_private_markers_mem_cyclicallyReduce
    {α : Type u} {β : Type v} [DecidableEq α]
    {p : β → FreeGroup α} {a : β → α}
    (ha_cr : ∀ i : β, a i ∈ letterSet (cyclicallyReduce (p i)))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) :
    FreeForOneRelator p :=
  freeForOneRelator_iff.mpr
    (freeForSubstitutionFreeGroup_of_private_markers_of_mem_cyclicallyReduce ha_cr ha_priv)

/-- If each `p i` is cyclically reduced and carries a private marker `a i`, then `p` satisfies
`FreeForOneRelator p`. -/
theorem freeForOneRelator_of_private_markers_cyclicallyReduce
    {α : Type u} {β : Type v} [DecidableEq α]
    {p : β → FreeGroup α} {a : β → α}
    (hp_cr : ∀ i : β, FreeGroup.IsCyclicallyReduced (p i).toWord)
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) :
    FreeForOneRelator p :=
  freeForOneRelator_of_private_markers_mem_cyclicallyReduce
    (fun i ↦ (cyclicallyReduce_eq_self (hp_cr i)).symm ▸ ha_mem i) ha_priv

end Papers.arxiv_2103_02995
end
