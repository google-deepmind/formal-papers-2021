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

public import Papers.arxiv_2103_02995.MarkerSubstitutions

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Section 3 (Part 2B-2): Free-Group Splitting Substitutions with Private Markers

Auxiliary free-group normal-form injectivity theorem `freeSplit_lift_injective` supporting
Theorem 3.8 (`arXiv:2103.02995v2`): if a map
`q : β₂ → FreeGroup (γ ⊕ β₂)` carries a private letter `Sum.inr j ∈ letterSet (q j)` for each
`j : β₂`, then extending `q` identically on `γ` defines an injective endomorphism of
`FreeGroup (γ ⊕ β₂)`.

## Main declarations

- `freeSplit_lift_injective`: injectivity of `FreeGroup.lift (Sum.elim (FreeGroup.of ∘ Sum.inl) q)`
  when each `q j` has private marker `Sum.inr j`.
-/

public section

namespace Papers.arxiv_2103_02995

universe u

private lemma split_first_inr {γ β₂ : Type u} :
    ∀ L : List ((γ ⊕ β₂) × Bool),
      (∃ x ∈ L, ∃ j : β₂, x.1 = Sum.inr j) →
      ∃ (L₁ : List (γ × Bool)) (j : β₂) (b : Bool) (rest : List ((γ ⊕ β₂) × Bool)),
        L = L₁.map (Prod.map Sum.inl id) ++ (Sum.inr j, b) :: rest
  | [], h => by rcases h with ⟨_, hx, _⟩; simp at hx
  | (Sum.inl c, b) :: tl, h => by
    have htl : ∃ x ∈ tl, ∃ j : β₂, x.1 = Sum.inr j := by
      rcases h with ⟨x, hx, j, hj⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd hj (by simp)
      · exact ⟨x, hmem, j, hj⟩
    rcases split_first_inr tl htl with ⟨L₁, j, b₀, rest, rfl⟩
    exact ⟨(c, b) :: L₁, j, b₀, rest, by simp⟩
  | (Sum.inr j, b) :: tl, _ => ⟨[], j, b, tl, rfl⟩

private lemma freeGroup_map_inl_mk {γ β₂ : Type u} (L : List (γ × Bool)) :
    FreeGroup.map (Sum.inl : γ → γ ⊕ β₂) (FreeGroup.mk L) =
      FreeGroup.mk (L.map (Prod.map Sum.inl id)) := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, b⟩
    have h1 : FreeGroup.mk ((c, b) :: tl) =
        (cond b (FreeGroup.of c) (FreeGroup.of c)⁻¹) * FreeGroup.mk tl := by
      cases b <;> rfl
    have h2 : FreeGroup.mk (((Sum.inl c : γ ⊕ β₂), b) :: tl.map (Prod.map Sum.inl id)) =
        (cond b (FreeGroup.of (Sum.inl c)) (FreeGroup.of (Sum.inl c))⁻¹) *
          FreeGroup.mk (tl.map (Prod.map Sum.inl id)) := by
      cases b <;> rfl
    rw [List.map_cons, Prod.map_apply, id_eq, h1, h2, map_mul, ih]
    cases b <;> simp

private lemma split_ends_of_private_inr {γ β₂ : Type u} [DecidableEq γ] [DecidableEq β₂]
    {q : FreeGroup (γ ⊕ β₂)} {j : β₂}
    (hq_mem : Sum.inr j ∈ letterSet q)
    (hq_priv : ∀ k : β₂, k ≠ j → Sum.inr k ∉ letterSet q) :
    ∃ (gL gR : FreeGroup γ) (q' : FreeGroup (γ ⊕ β₂)),
      q = FreeGroup.map Sum.inl gL * q' * FreeGroup.map Sum.inl gR ∧
      (q'.toWord.head?).map Prod.fst = some (Sum.inr j) ∧
      (q'.toWord.getLast?).map Prod.fst = some (Sum.inr j) := by
  have hex : ∃ x ∈ q.toWord, ∃ j' : β₂, x.1 = Sum.inr j' := by
    rcases List.mem_map.mp ((mem_letterSet_iff (g := q)).mp hq_mem) with ⟨x, hx, hxf⟩
    exact ⟨x, hx, j, hxf⟩
  obtain ⟨L₁, j₁, b₁, rest, hsplit₁⟩ := split_first_inr q.toWord hex
  have hj₁ : j₁ = j := by
    by_contra hne
    have hmem : Sum.inr j₁ ∈ letterSet q := by
      rw [mem_letterSet_iff, hsplit₁, List.map_append]
      simp
    exact hq_priv j₁ hne hmem
  subst j₁
  let mid₀ : List ((γ ⊕ β₂) × Bool) := (Sum.inr j, b₁) :: rest
  have hex₂ : ∃ x ∈ mid₀.reverse, ∃ j' : β₂, x.1 = Sum.inr j' :=
    ⟨(Sum.inr j, b₁), List.mem_reverse.mpr List.mem_cons_self, j, rfl⟩
  obtain ⟨R₁_rev, j₂, b₂, mid_rev, hsplit₂⟩ := split_first_inr mid₀.reverse hex₂
  have hj₂ : j₂ = j := by
    by_contra hne
    have hmem : (Sum.inr j₂, b₂) ∈ mid₀ := by
      rw [← List.mem_reverse, hsplit₂]
      simp
    have hmem_q : Sum.inr j₂ ∈ letterSet q := by
      rw [mem_letterSet_iff, hsplit₁]
      exact List.mem_map_of_mem (List.mem_append_right _ hmem)
    exact hq_priv j₂ hne hmem_q
  subst j₂
  have hmid₀_eq : mid₀ = (mid_rev.reverse ++ [(Sum.inr j, b₂)]) ++
      (R₁_rev.reverse).map (Prod.map Sum.inl id) := by
    have hrev := congrArg List.reverse hsplit₂
    rw [List.reverse_reverse, List.reverse_append, List.reverse_cons, ← List.map_reverse] at hrev
    simpa [mid₀, List.append_assoc] using hrev
  let mid : List ((γ ⊕ β₂) × Bool) := mid_rev.reverse ++ [(Sum.inr j, b₂)]
  let R₁ : List (γ × Bool) := R₁_rev.reverse
  have hq_word : q.toWord =
      (L₁.map (Prod.map Sum.inl id) ++ mid) ++ R₁.map (Prod.map Sum.inl id) := by
    rw [hsplit₁]
    change L₁.map (Prod.map Sum.inl id) ++ mid₀ = _
    rw [hmid₀_eq]
    simp only [mid, R₁, ← List.append_assoc]
  have hmid_red : FreeGroup.IsReduced mid := by
    have hred := FreeGroup.isReduced_toWord (x := q)
    rw [hq_word] at hred
    exact hred.infix ⟨L₁.map (Prod.map Sum.inl id), R₁.map (Prod.map Sum.inl id), rfl⟩
  let q' := FreeGroup.mk mid
  have hq'_word : q'.toWord = mid := by
    rw [FreeGroup.toWord_mk, hmid_red.reduce_eq]
  refine ⟨FreeGroup.mk L₁, FreeGroup.mk R₁, q', ?_, ?_, ?_⟩
  · rw [freeGroup_map_inl_mk, freeGroup_map_inl_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]
    dsimp only [q', mid]
    simp only [← List.append_assoc]
    have hq_word' := hq_word
    simp only [mid, R₁, ← List.append_assoc] at hq_word'
    rw [← hq_word', FreeGroup.mk_toWord]
  · rw [hq'_word]
    have hhead_eq : mid.head? = (mid ++ R₁.map (Prod.map Sum.inl id)).head? :=
      (List.head?_append_of_ne_nil _ (by simp [mid])).symm
    rw [hhead_eq, ← hmid₀_eq]
    simp [mid₀]
  · rw [hq'_word]
    simp [mid]

private lemma head_getLast_zpow_of_head_getLast {δ : Type u} [DecidableEq δ]
    {u : FreeGroup δ} {x₀ : δ}
    (hhead : (u.toWord.head?).map Prod.fst = some x₀)
    (hlast : (u.toWord.getLast?).map Prod.fst = some x₀) :
    ∀ k : ℤ, k ≠ 0 →
      (((u ^ k).toWord.head?).map Prod.fst = some x₀ ∧
        ((u ^ k).toWord.getLast?).map Prod.fst = some x₀) := by
  have hu_ne : u ≠ 1 := by
    intro h0; subst h0; simp at hhead
  have hpos_pow : ∀ m : ℕ, m ≠ 0 →
      (((u ^ m).toWord.head?).map Prod.fst = some x₀ ∧
        ((u ^ m).toWord.getLast?).map Prod.fst = some x₀) := by
    intro m hm
    have hm' : ∃ n, m = n + 1 := Nat.exists_eq_add_one_of_ne_zero hm
    rcases hm' with ⟨n, rfl⟩
    have htw : (u ^ (n + 1)).toWord =
        FreeGroup.reduceCyclically.conjugator u.toWord ++
          (List.replicate (n + 1) (FreeGroup.reduceCyclically u.toWord)).flatten ++
          FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator u.toWord) := by
      rw [FreeGroup.toWord_pow, FreeGroup.reduceCyclically.reduce_flatten_replicate_succ
        FreeGroup.isReduced_toWord n]
    have hR_ne : FreeGroup.reduceCyclically u.toWord ≠ [] := by
      intro h0
      exact hu_ne (FreeGroup.reduceCyclically_toWord_eq_nil_iff.mp h0)
    have hrep_ne : (List.replicate (n + 1) (FreeGroup.reduceCyclically u.toWord)).flatten ≠ [] := by
      simp [hR_ne]
    have hconj := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically u.toWord
    by_cases hC : FreeGroup.reduceCyclically.conjugator u.toWord = []
    · have hR_eq : FreeGroup.reduceCyclically u.toWord = u.toWord := by
        simpa [hC] using hconj
      have htw' : (u ^ (n + 1)).toWord = (List.replicate (n + 1) u.toWord).flatten := by
        simpa [hC, hR_eq] using htw
      have hu_nil : u.toWord ≠ [] := by rwa [← hR_eq]
      have hfl_head : (List.replicate (n + 1) u.toWord).flatten.head? = u.toWord.head? := by
        rw [List.replicate_succ, List.flatten_cons, List.head?_append_of_ne_nil _ hu_nil]
      have hfl_last : ∀ m : ℕ,
          (List.replicate (m + 1) u.toWord).flatten.getLast? = u.toWord.getLast? := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hrep_m : (List.replicate (m + 1) u.toWord).flatten ≠ [] := by simp [hu_nil]
          rw [List.replicate_succ, List.flatten_cons, List.getLast?_append_of_ne_nil _ hrep_m, ih]
      rw [htw', hfl_head, hfl_last n]
      exact ⟨hhead, hlast⟩
    · have hinvC : FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator u.toWord) ≠ [] := by
        simp [FreeGroup.invRev, hC]
      have hh_eq : (u ^ (n + 1)).toWord.head? = u.toWord.head? := by
        rw [htw, List.append_assoc, List.head?_append_of_ne_nil _ hC]
        conv_rhs => rw [← hconj, List.append_assoc, List.head?_append_of_ne_nil _ hC]
      have hl_eq : (u ^ (n + 1)).toWord.getLast? = u.toWord.getLast? := by
        rw [htw, List.getLast?_append_of_ne_nil _ hinvC]
        conv_rhs => rw [← hconj, List.getLast?_append_of_ne_nil _ hinvC]
      rw [hh_eq, hl_eq]
      exact ⟨hhead, hlast⟩
  intro k hk
  cases k with
  | ofNat m =>
    have hm : m ≠ 0 := fun h ↦ hk (by simp [h])
    simpa using hpos_pow m hm
  | negSucc m =>
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    obtain ⟨hh, hl⟩ := hpos_pow (m + 1) hm
    rw [zpow_negSucc, FreeGroup.toWord_inv]
    have hhead_inv : ((FreeGroup.invRev (u ^ (m + 1)).toWord).head?).map Prod.fst =
        ((u ^ (m + 1)).toWord.getLast?).map Prod.fst := by
      simp [FreeGroup.invRev, List.head?_reverse, List.getLast?_map]
      cases hq : (u ^ (m + 1)).toWord.getLast? <;> simp
    have hlast_inv : ((FreeGroup.invRev (u ^ (m + 1)).toWord).getLast?).map Prod.fst =
        ((u ^ (m + 1)).toWord.head?).map Prod.fst := by
      simp [FreeGroup.invRev, List.getLast?_reverse, List.head?_map]
      cases hq : (u ^ (m + 1)).toWord.head? <;> simp
    exact ⟨hhead_inv.trans hl, hlast_inv.trans hh⟩

private def splitBlocks {γ β₂ : Type u} [DecidableEq β₂] :
    List ((γ ⊕ β₂) × Bool) → List (List (γ × Bool) ⊕ (β₂ × Bool × ℕ))
  | [] => []
  | (Sum.inl c, b) :: tl =>
    match splitBlocks tl with
    | Sum.inl L :: rest => Sum.inl ((c, b) :: L) :: rest
    | rest => Sum.inl [(c, b)] :: rest
  | (Sum.inr j, b) :: tl =>
    match splitBlocks tl with
    | Sum.inr (j', b', n) :: rest =>
      if j = j' ∧ b = b' then Sum.inr (j', b', n + 1) :: rest
      else Sum.inr (j, b, 0) :: Sum.inr (j', b', n) :: rest
    | rest => Sum.inr (j, b, 0) :: rest

private def blockAdjOk {γ β₂ : Type u} :
    List (γ × Bool) ⊕ (β₂ × Bool × ℕ) → List (γ × Bool) ⊕ (β₂ × Bool × ℕ) → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr s₁, Sum.inr s₂ => s₁.1 ≠ s₂.1
  | _, _ => True

private def evalBlockWord {γ β₂ : Type u} [DecidableEq γ] [DecidableEq β₂]
    (q : β₂ → FreeGroup (γ ⊕ β₂)) :
    List (γ × Bool) ⊕ (β₂ × Bool × ℕ) → List ((γ ⊕ β₂) × Bool)
  | Sum.inl L => L.map (Prod.map Sum.inl id)
  | Sum.inr (j, b, n) =>
    ((q j) ^ (if b then (n + 1 : ℤ) else -((n + 1 : ℤ)))).toWord

private lemma isReduced_map_inl {γ β₂ : Type u} {L : List (γ × Bool)}
    (hred : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map (Prod.map (Sum.inl : γ → γ ⊕ β₂) id)) := by
  induction L with
  | nil => exact List.IsChain.nil
  | cons hd tl ih =>
    cases tl with
    | nil => exact List.IsChain.singleton _
    | cons hd₂ tl₂ =>
      have h12 := (List.isChain_cons_cons.mp hred).1
      have hred₂ := (List.isChain_cons_cons.mp hred).2
      refine List.isChain_cons_cons.mpr ⟨fun h ↦ ?_, ih hred₂⟩
      exact h12 (Sum.inl.inj h)

private lemma mk_evalBlockWord_eq {γ β₂ : Type u} [DecidableEq γ] [DecidableEq β₂]
    (q : β₂ → FreeGroup (γ ⊕ β₂)) (B : List (γ × Bool) ⊕ (β₂ × Bool × ℕ)) :
    FreeGroup.mk (evalBlockWord q B) =
      match B with
      | Sum.inl L => FreeGroup.map Sum.inl (FreeGroup.mk L)
      | Sum.inr (j, b, n) => (q j) ^ (if b then (n + 1 : ℤ) else -((n + 1 : ℤ))) := by
  cases B with
  | inl L => exact (freeGroup_map_inl_mk L).symm
  | inr s =>
    rcases s with ⟨j, b, n⟩
    simp [evalBlockWord, FreeGroup.mk_toWord]

private lemma splitBlocks_spec {γ β₂ : Type u} [DecidableEq γ] [DecidableEq β₂]
    (q : β₂ → FreeGroup (γ ⊕ β₂)) :
    ∀ {L : List ((γ ⊕ β₂) × Bool)}, FreeGroup.IsReduced L →
      ((splitBlocks L).map fun B ↦ FreeGroup.mk (evalBlockWord q B)).prod =
        FreeGroup.lift (Sum.elim (fun c ↦ FreeGroup.of (Sum.inl c)) q) (FreeGroup.mk L) ∧
      (∀ B ∈ splitBlocks L, match B with
        | Sum.inl Lγ => Lγ ≠ [] ∧ FreeGroup.IsReduced Lγ
        | Sum.inr _ => True) ∧
      (splitBlocks L).IsChain blockAdjOk ∧
      (L = [] ↔ splitBlocks L = [])
  | [], _ => by simp [splitBlocks]
  | (Sum.inl c, b) :: tl, hred => by
    have hred_tl : FreeGroup.IsReduced tl := by
      cases tl with
      | nil => exact List.IsChain.nil
      | cons _ _ => exact (List.isChain_cons_cons.mp hred).2
    obtain ⟨hprod, hvalid, hchain, hnil⟩ := splitBlocks_spec q hred_tl
    have hcons : FreeGroup.mk ((Sum.inl c, b) :: tl) =
        (cond b (FreeGroup.of (Sum.inl c)) (FreeGroup.of (Sum.inl c))⁻¹) * FreeGroup.mk tl := by
      cases b <;> rfl
    have heval_hd : FreeGroup.lift (Sum.elim (fun c : γ ↦ FreeGroup.of (Sum.inl c)) q)
        (cond b (FreeGroup.of (Sum.inl c)) (FreeGroup.of (Sum.inl c))⁻¹) =
        FreeGroup.map Sum.inl (cond b (FreeGroup.of c) (FreeGroup.of c)⁻¹) := by
      cases b <;> simp
    rw [splitBlocks.eq_2]
    cases hs : splitBlocks tl with
    | nil =>
      have htl_nil : tl = [] := hnil.mpr hs
      subst htl_nil
      refine ⟨?_, ?_, List.IsChain.singleton _, by simp⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          mk_evalBlockWord_eq]
        rw [hcons, map_mul, heval_hd, ← FreeGroup.one_eq_mk, map_one, mul_one]
        congr 1
        cases b <;> rfl
      · intro B hB
        rw [List.mem_singleton.mp hB]
        exact ⟨by simp, List.IsChain.singleton _⟩
    | cons B₀ rest =>
      cases B₀ with
      | inl Lγ =>
        have htl_ne : tl ≠ [] := fun h0 ↦ by rw [hnil.mp h0] at hs; simp at hs
        have hhd_tl : ∃ c' b', tl.head? = some (Sum.inl c', b') := by
          cases tl with
          | nil => exact (htl_ne rfl).elim
          | cons hd₂ tl₂ =>
            rcases hd₂ with ⟨x₂, b₂⟩
            cases x₂ with
            | inl c₂ => exact ⟨c₂, b₂, rfl⟩
            | inr j₂ =>
              exfalso
              rw [splitBlocks.eq_3] at hs
              cases hrec : splitBlocks tl₂ with
              | nil => simp [hrec] at hs
              | cons hdR tlR =>
                cases hdR with
                | inl _ => simp [hrec] at hs
                | inr sR =>
                  rcases sR with ⟨j', b', n'⟩
                  simp [hrec] at hs
                  split_ifs at hs <;> simp at hs
        rcases hhd_tl with ⟨c', b', hhd⟩
        have hLγ_ne : Lγ ≠ [] ∧ FreeGroup.IsReduced Lγ := hvalid (Sum.inl Lγ) (by rw [hs]; simp)
        have hred_new : FreeGroup.IsReduced ((c, b) :: Lγ) := by
          cases Lγ with
          | nil => exact (hLγ_ne.1 rfl).elim
          | cons hdL tlL =>
            have hcb : (c, b).1 = hdL.1 → (c, b).2 = hdL.2 := by
              have hhdL : hdL = (c', b') := by
                cases htl : tl with
                | nil => rw [htl] at hhd; simp at hhd
                | cons hd₂ tl₂ =>
                  rw [htl] at hhd hs
                  simp only [List.head?_cons, Option.some.injEq] at hhd
                  subst hhd
                  rw [splitBlocks.eq_2] at hs
                  cases hrec : splitBlocks tl₂ with
                  | nil =>
                    simp only [hrec, List.cons.injEq, Sum.inl.injEq] at hs
                    rcases hs with ⟨⟨h1, _⟩, _⟩; exact h1.symm
                  | cons hdR tlR =>
                    cases hdR <;>
                      simp only [hrec, List.cons.injEq, Sum.inl.injEq] at hs <;>
                      rcases hs with ⟨⟨h1, _⟩, _⟩ <;> exact h1.symm
              cases htl : tl with
              | nil => rw [htl] at hhd; simp at hhd
              | cons hd₂ tl₂ =>
                rw [htl] at hhd hred
                simp only [List.head?_cons, Option.some.injEq] at hhd
                subst hhd
                rw [hhdL]
                exact fun hc ↦ (List.isChain_cons_cons.mp hred).1 (congrArg Sum.inl hc)
            exact List.isChain_cons_cons.mpr ⟨hcb, hLγ_ne.2⟩
        refine ⟨?_, ?_, ?_, by simp⟩
        · have heval_tl := hprod
          rw [hs, List.map_cons, List.prod_cons] at heval_tl
          conv_lhs at heval_tl => arg 1; rw [mk_evalBlockWord_eq]
          simp only [List.map_cons, List.prod_cons]
          conv_lhs => arg 1; rw [mk_evalBlockWord_eq]
          rw [hcons, map_mul, heval_hd, ← heval_tl, ← mul_assoc, ← map_mul]
          congr 2
          cases b <;> rfl
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact ⟨by simp, hred_new⟩
          · exact hvalid B (by rw [hs]; exact List.mem_cons_of_mem _ hB')
        · rw [hs] at hchain
          cases rest with
          | nil => exact List.IsChain.singleton _
          | cons B₁ rest' =>
            have hch1 := (List.isChain_cons_cons.mp hchain).1
            have hch2 := (List.isChain_cons_cons.mp hchain).2
            refine List.isChain_cons_cons.mpr ⟨?_, hch2⟩
            cases B₁ with
            | inl _ => exact hch1.elim
            | inr _ => exact trivial
      | inr s =>
        refine ⟨?_, ?_, ?_, by simp⟩
        · have heval_tl := hprod
          rw [hs] at heval_tl
          simp only [List.map_cons, List.prod_cons] at heval_tl ⊢
          conv_lhs => arg 1; rw [mk_evalBlockWord_eq]
          rw [hcons, map_mul, heval_hd, ← heval_tl]
          congr 2
          cases b <;> rfl
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact ⟨by simp, List.IsChain.singleton _⟩
          · exact hvalid B (hs ▸ hB')
        · rw [hs] at hchain
          exact List.isChain_cons_cons.mpr ⟨trivial, hchain⟩
  | (Sum.inr j, b) :: tl, hred => by
    have hred_tl : FreeGroup.IsReduced tl := by
      cases tl with
      | nil => exact List.IsChain.nil
      | cons _ _ => exact (List.isChain_cons_cons.mp hred).2
    obtain ⟨hprod, hvalid, hchain, hnil⟩ := splitBlocks_spec q hred_tl
    have hcons : FreeGroup.mk ((Sum.inr j, b) :: tl) =
        (cond b (FreeGroup.of (Sum.inr j)) (FreeGroup.of (Sum.inr j))⁻¹) * FreeGroup.mk tl := by
      cases b <;> rfl
    have heval_hd : FreeGroup.lift (Sum.elim (fun c : γ ↦ FreeGroup.of (Sum.inl c)) q)
        (cond b (FreeGroup.of (Sum.inr j)) (FreeGroup.of (Sum.inr j))⁻¹) =
        cond b (q j) (q j)⁻¹ := by
      cases b <;> simp
    rw [splitBlocks.eq_3]
    cases hs : splitBlocks tl with
    | nil =>
      refine ⟨?_, ?_, List.IsChain.singleton _, by simp⟩
      · have htl_nil : tl = [] := hnil.mpr hs
        subst htl_nil
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          mk_evalBlockWord_eq]
        rw [hcons, map_mul, heval_hd, ← FreeGroup.one_eq_mk, map_one, mul_one]
        cases b <;> simp
      · intro B hB
        rw [List.mem_singleton.mp hB]
        trivial
    | cons B₀ rest =>
      cases B₀ with
      | inl Lγ =>
        refine ⟨?_, ?_, ?_, by simp⟩
        · have heval_tl := hprod
          rw [hs] at heval_tl
          simp only [List.map_cons, List.prod_cons] at heval_tl ⊢
          conv_lhs => arg 1; rw [mk_evalBlockWord_eq]
          rw [hcons, map_mul, heval_hd, ← heval_tl]
          cases b <;> simp
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · trivial
          · exact hvalid B (hs ▸ hB')
        · rw [hs] at hchain
          exact List.isChain_cons_cons.mpr ⟨trivial, hchain⟩
      | inr s =>
        rcases s with ⟨j', b', n⟩
        have htl_hd : ∃ c' : Bool, tl.head? = some (Sum.inr j', c') ∧ b' = c' := by
          cases htl : tl with
          | nil => rw [htl] at hs; simp [splitBlocks] at hs
          | cons hd₂ tl₂ =>
            rcases hd₂ with ⟨x₂, c₂⟩
            cases x₂ with
            | inl c₀ =>
              rw [htl, splitBlocks.eq_2] at hs
              cases hrec : splitBlocks tl₂ with
              | nil => simp [hrec] at hs
              | cons hdR tlR => cases hdR <;> simp [hrec] at hs
            | inr j₀ =>
              rw [htl, splitBlocks.eq_3] at hs
              cases hrec : splitBlocks tl₂ with
              | nil =>
                simp only [hrec, List.cons.injEq, Sum.inr.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨⟨rfl, rfl, rfl⟩, _⟩
                exact ⟨c₂, rfl, rfl⟩
              | cons hdR tlR =>
                cases hdR with
                | inl _ =>
                  simp only [hrec, List.cons.injEq, Sum.inr.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨⟨rfl, rfl, rfl⟩, _⟩
                  exact ⟨c₂, rfl, rfl⟩
                | inr sR =>
                  rcases sR with ⟨jR, bR, nR⟩
                  simp only [hrec] at hs
                  split_ifs at hs with hif
                  · simp only [List.cons.injEq, Sum.inr.injEq, Prod.mk.injEq] at hs
                    rcases hif with ⟨rfl, rfl⟩
                    rcases hs with ⟨⟨rfl, rfl, rfl⟩, _⟩
                    exact ⟨c₂, rfl, rfl⟩
                  · simp only [List.cons.injEq, Sum.inr.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨⟨rfl, rfl, rfl⟩, _⟩
                    exact ⟨c₂, rfl, rfl⟩
        have hj'_eq : j' = j → b = b' := by
          intro hj_eq
          subst hj_eq
          rcases htl_hd with ⟨c', hc', rfl⟩
          cases htl : tl with
          | nil => rw [htl] at hc'; simp at hc'
          | cons hd₂ tl₂ =>
            rw [htl] at hc' hred
            simp only [List.head?_cons, Option.some.injEq] at hc'
            subst hc'
            exact (List.isChain_cons_cons.mp hred).1 rfl
        by_cases hj : j = j'
        · subst hj
          have hb_eq : b = b' := hj'_eq rfl
          subst hb_eq
          simp only [and_self, ↓reduceIte]
          refine ⟨?_, ?_, ?_, by simp⟩
          · have heval_tl := hprod
            rw [hs, List.map_cons, List.prod_cons] at heval_tl
            conv_lhs at heval_tl => arg 1; rw [mk_evalBlockWord_eq]
            simp only [List.map_cons, List.prod_cons]
            conv_lhs => arg 1; rw [mk_evalBlockWord_eq]
            rw [hcons, map_mul, heval_hd, ← heval_tl, ← mul_assoc]
            congr 1
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
              push_cast
              have hexp : -((n : ℤ) + 1 + 1) = -1 + -((n : ℤ) + 1) := by ring
              rw [hexp, zpow_add, zpow_neg_one]
            · simp only [↓reduceIte, Bool.cond_true]
              push_cast
              have hexp : (n : ℤ) + 1 + 1 = 1 + ((n : ℤ) + 1) := by ring
              rw [hexp, zpow_add, zpow_one]
          · intro B hB
            rcases List.mem_cons.mp hB with rfl | hB'
            · trivial
            · exact hvalid B (by rw [hs]; exact List.mem_cons_of_mem _ hB')
          · rw [hs] at hchain
            cases rest with
            | nil => exact List.IsChain.singleton _
            | cons B₁ rest' =>
              have hch1 := (List.isChain_cons_cons.mp hchain).1
              have hch2 := (List.isChain_cons_cons.mp hchain).2
              refine List.isChain_cons_cons.mpr ⟨?_, hch2⟩
              cases B₁ with
              | inl _ => exact trivial
              | inr _ => exact hch1
        · simp only [hj, false_and, ↓reduceIte]
          refine ⟨?_, ?_, ?_, by simp⟩
          · have heval_tl := hprod
            rw [hs] at heval_tl
            simp only [List.map_cons, List.prod_cons] at heval_tl ⊢
            conv_lhs => arg 1; rw [mk_evalBlockWord_eq]
            rw [hcons, map_mul, heval_hd, ← heval_tl]
            cases b <;> simp
          · intro B hB
            rcases List.mem_cons.mp hB with rfl | hB'
            · trivial
            · exact hvalid B (hs ▸ hB')
          · rw [hs] at hchain
            exact List.isChain_cons_cons.mpr ⟨hj, hchain⟩

/-- Given a family `q : β₂ → FreeGroup (γ ⊕ β₂)` such that each `q j` contains the private letter
`Sum.inr j` (and no `Sum.inr k` for `k ≠ j`), the extension `FreeGroup.lift (Sum.elim (of ∘ inl) q)`
is injective. -/
theorem freeSplit_lift_injective {γ β₂ : Type u} [DecidableEq γ] [DecidableEq β₂]
    {q : β₂ → FreeGroup (γ ⊕ β₂)}
    (hq_mem : ∀ j : β₂, Sum.inr j ∈ letterSet (q j))
    (hq_priv : ∀ j k : β₂, k ≠ j → Sum.inr k ∉ letterSet (q j)) :
    Function.Injective (FreeGroup.lift (Sum.elim (fun c ↦ FreeGroup.of (Sum.inl c)) q)) := by
  have hsplit : ∀ j : β₂, ∃ (gL gR : FreeGroup γ) (q' : FreeGroup (γ ⊕ β₂)),
      q j = FreeGroup.map Sum.inl gL * q' * FreeGroup.map Sum.inl gR ∧
      (q'.toWord.head?).map Prod.fst = some (Sum.inr j) ∧
      (q'.toWord.getLast?).map Prod.fst = some (Sum.inr j) :=
    fun j ↦ split_ends_of_private_inr (hq_mem j) (fun k hne ↦ hq_priv j k hne)
  choose gL gR q' hq'_eq hq'_head hq'_last using hsplit
  let fwd : γ ⊕ β₂ → FreeGroup (γ ⊕ β₂)
    | Sum.inl c => FreeGroup.of (Sum.inl c)
    | Sum.inr j =>
      (FreeGroup.map Sum.inl (gL j))⁻¹ * FreeGroup.of (Sum.inr j) *
        (FreeGroup.map Sum.inl (gR j))⁻¹
  let bwd : γ ⊕ β₂ → FreeGroup (γ ⊕ β₂)
    | Sum.inl c => FreeGroup.of (Sum.inl c)
    | Sum.inr j =>
      FreeGroup.map Sum.inl (gL j) * FreeGroup.of (Sum.inr j) * FreeGroup.map Sum.inl (gR j)
  let Θ : FreeGroup (γ ⊕ β₂) ≃* FreeGroup (γ ⊕ β₂) :=
    MonoidHom.toMulEquiv (FreeGroup.lift fwd) (FreeGroup.lift bwd)
      (by
        have hcomp_inl : (FreeGroup.lift bwd).comp (FreeGroup.map (Sum.inl : γ → γ ⊕ β₂)) =
            FreeGroup.map Sum.inl := by ext c; simp [bwd]
        apply FreeGroup.ext_hom; intro x
        cases x with
        | inl c => simp [fwd, bwd]
        | inr j =>
          rw [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
          simp only [fwd, map_mul, map_inv, FreeGroup.lift_apply_of]
          have hgL : FreeGroup.lift bwd (FreeGroup.map Sum.inl (gL j)) =
              FreeGroup.map Sum.inl (gL j) := DFunLike.congr_fun hcomp_inl (gL j)
          have hgR : FreeGroup.lift bwd (FreeGroup.map Sum.inl (gR j)) =
              FreeGroup.map Sum.inl (gR j) := DFunLike.congr_fun hcomp_inl (gR j)
          rw [hgL, hgR]
          dsimp only [bwd]
          group)
      (by
        have hcomp_inl : (FreeGroup.lift fwd).comp (FreeGroup.map (Sum.inl : γ → γ ⊕ β₂)) =
            FreeGroup.map Sum.inl := by ext c; simp [fwd]
        apply FreeGroup.ext_hom; intro x
        cases x with
        | inl c => simp [fwd, bwd]
        | inr j =>
          rw [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
          simp only [bwd, map_mul, FreeGroup.lift_apply_of]
          have hgL : FreeGroup.lift fwd (FreeGroup.map Sum.inl (gL j)) =
              FreeGroup.map Sum.inl (gL j) := DFunLike.congr_fun hcomp_inl (gL j)
          have hgR : FreeGroup.lift fwd (FreeGroup.map Sum.inl (gR j)) =
              FreeGroup.map Sum.inl (gR j) := DFunLike.congr_fun hcomp_inl (gR j)
          rw [hgL, hgR]
          dsimp only [fwd]
          group)
  let f₀ := FreeGroup.lift (Sum.elim (fun c : γ ↦ FreeGroup.of (Sum.inl c)) q)
  let f' := FreeGroup.lift (Sum.elim (fun c : γ ↦ FreeGroup.of (Sum.inl c)) q')
  have hcomp_f : f₀.comp Θ.toMonoidHom = f' := by
    have hf₀_inl : f₀.comp (FreeGroup.map (Sum.inl : γ → γ ⊕ β₂)) = FreeGroup.map Sum.inl := by
      ext c; simp [f₀]
    apply FreeGroup.ext_hom; intro x
    cases x with
    | inl c => simp [f₀, f', Θ, fwd]
    | inr j =>
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      change f₀ (FreeGroup.lift fwd (FreeGroup.of (Sum.inr j))) = f' (FreeGroup.of (Sum.inr j))
      rw [FreeGroup.lift_apply_of]
      simp only [fwd, map_mul, map_inv, f₀, FreeGroup.lift_apply_of, Sum.elim_inr]
      have hgL : FreeGroup.lift (Sum.elim (fun c : γ ↦ FreeGroup.of (Sum.inl c)) q)
          (FreeGroup.map Sum.inl (gL j)) = FreeGroup.map Sum.inl (gL j) :=
        DFunLike.congr_fun hf₀_inl (gL j)
      have hgR : FreeGroup.lift (Sum.elim (fun c : γ ↦ FreeGroup.of (Sum.inl c)) q)
          (FreeGroup.map Sum.inl (gR j)) = FreeGroup.map Sum.inl (gR j) :=
        DFunLike.congr_fun hf₀_inl (gR j)
      rw [hgL, hgR, hq'_eq j]
      simp only [f', FreeGroup.lift_apply_of, Sum.elim_inr]
      group
  suffices hf'_inj : Function.Injective f' by
    have hcomp_eq : f₀ = f'.comp Θ.symm.toMonoidHom := by
      ext x; simp [← hcomp_f]
    change Function.Injective f₀
    rw [hcomp_eq]
    exact hf'_inj.comp Θ.symm.injective
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw_ne
  obtain ⟨hprod, hvalid, hchain, hnil⟩ := splitBlocks_spec q' (FreeGroup.isReduced_toWord (x := w))
  have hw_nil : w.toWord ≠ [] := by rwa [Ne, FreeGroup.toWord_eq_nil_iff]
  have hblocks_ne : splitBlocks w.toWord ≠ [] := fun h0 ↦ hw_nil (hnil.mpr h0)
  let Wlist := (splitBlocks w.toWord).map (evalBlockWord q')
  have hblock_ne : ∀ B ∈ splitBlocks w.toWord, evalBlockWord q' B ≠ [] := by
    intro B hB
    cases B with
    | inl Lγ =>
      simp only [evalBlockWord, Ne, List.map_eq_nil_iff]
      exact (hvalid (Sum.inl Lγ) hB).1
    | inr s =>
      rcases s with ⟨j, b, n⟩
      have hk0 : (if b then (n + 1 : ℤ) else -((n + 1 : ℤ))) ≠ 0 := by cases b <;> omega
      obtain ⟨hh, _⟩ := head_getLast_zpow_of_head_getLast (hq'_head j) (hq'_last j) _ hk0
      intro h0
      change ((q' j) ^ (if b then (n + 1 : ℤ) else -((n + 1 : ℤ)))).toWord = [] at h0
      rw [h0] at hh
      simp at hh
  have hW_no_nil : [] ∉ Wlist := by
    intro h0
    rcases List.mem_map.mp h0 with ⟨B, hB, hBeq⟩
    exact hblock_ne B hB hBeq
  have hW_red : FreeGroup.IsReduced Wlist.flatten := by
    refine (List.isChain_flatten hW_no_nil).mpr ⟨?_, ?_⟩
    · intro L hL
      rcases List.mem_map.mp hL with ⟨B, hB, rfl⟩
      cases B with
      | inl Lγ => exact isReduced_map_inl (hvalid (Sum.inl Lγ) hB).2
      | inr s => exact FreeGroup.isReduced_toWord
    · rw [List.isChain_map]
      refine hchain.imp fun {A B} hAB ↦ ?_
      intro x hx y hy hfst
      cases A with
      | inl LA =>
        cases B with
        | inl LB => exact hAB.elim
        | inr sB =>
          rcases sB with ⟨j, b, n⟩
          have hk0 : (if b then (n + 1 : ℤ) else -((n + 1 : ℤ))) ≠ 0 := by cases b <;> omega
          obtain ⟨hh, _⟩ := head_getLast_zpow_of_head_getLast (hq'_head j) (hq'_last j) _ hk0
          have hy_fst : y.1 = Sum.inr j := by
            change ((evalBlockWord q' (Sum.inr (j, b, n))).head?).map Prod.fst =
              some (Sum.inr j) at hh
            rw [Option.mem_def] at hy
            rw [hy] at hh
            exact Option.some.inj hh
          have hx_mem : x ∈ evalBlockWord q' (Sum.inl LA) := List.mem_of_mem_getLast? hx
          rcases List.mem_map.mp hx_mem with ⟨⟨c, _⟩, _, hxc⟩
          have hx_fst : x.1 = Sum.inl c := by rw [← hxc]; rfl
          rw [hx_fst, hy_fst] at hfst
          cases hfst
      | inr sA =>
        rcases sA with ⟨jA, bA, nA⟩
        have hkA : (if bA then (nA + 1 : ℤ) else -((nA + 1 : ℤ))) ≠ 0 := by
          cases bA <;> omega
        obtain ⟨_, hlA⟩ := head_getLast_zpow_of_head_getLast (hq'_head jA) (hq'_last jA) _ hkA
        have hx_fst : x.1 = Sum.inr jA := by
          change ((evalBlockWord q' (Sum.inr (jA, bA, nA))).getLast?).map Prod.fst =
            some (Sum.inr jA) at hlA
          rw [Option.mem_def] at hx
          rw [hx] at hlA
          exact Option.some.inj hlA
        cases B with
        | inl LB =>
          have hy_mem : y ∈ evalBlockWord q' (Sum.inl LB) := List.mem_of_mem_head? hy
          rcases List.mem_map.mp hy_mem with ⟨⟨c, _⟩, _, hyc⟩
          have hy_fst : y.1 = Sum.inl c := by rw [← hyc]; rfl
          rw [hx_fst, hy_fst] at hfst
          cases hfst
        | inr sB =>
          rcases sB with ⟨jB, bB, nB⟩
          have hkB : (if bB then (nB + 1 : ℤ) else -((nB + 1 : ℤ))) ≠ 0 := by
            cases bB <;> omega
          obtain ⟨hhB, _⟩ := head_getLast_zpow_of_head_getLast (hq'_head jB) (hq'_last jB) _ hkB
          have hy_fst : y.1 = Sum.inr jB := by
            change ((evalBlockWord q' (Sum.inr (jB, bB, nB))).head?).map Prod.fst =
              some (Sum.inr jB) at hhB
            rw [Option.mem_def] at hy
            rw [hy] at hhB
            exact Option.some.inj hhB
          rw [hx_fst, hy_fst] at hfst
          exact (hAB (Sum.inr.inj hfst)).elim
  have hmk_flat : FreeGroup.mk Wlist.flatten = f' w := by
    have hmk_map : ∀ M : List (List ((γ ⊕ β₂) × Bool)),
        (M.map FreeGroup.mk).prod = FreeGroup.mk M.flatten := by
      intro M
      induction M with
      | nil => rfl
      | cons l ls ihl =>
        rw [List.map_cons, List.prod_cons, ihl, FreeGroup.mul_mk, List.flatten_cons]
    rw [← hmk_map, List.map_map]
    change ((splitBlocks w.toWord).map fun B ↦ FreeGroup.mk (evalBlockWord q' B)).prod = f' w
    rw [hprod, FreeGroup.mk_toWord]
  have hflat_nil : Wlist.flatten = [] := by
    have htw : (FreeGroup.mk Wlist.flatten).toWord = Wlist.flatten := by
      rw [FreeGroup.toWord_mk, hW_red.reduce_eq]
    rw [← htw, hmk_flat, hw, FreeGroup.toWord_one]
  cases hsb : splitBlocks w.toWord with
  | nil => exact hblocks_ne hsb
  | cons B₀ rest =>
    have hB₀_nil : evalBlockWord q' B₀ = [] := by
      have h0 : Wlist.flatten = evalBlockWord q' B₀ ++ (rest.map (evalBlockWord q')).flatten := by
        simp [Wlist, hsb]
      rw [hflat_nil] at h0
      exact (List.append_eq_nil_iff.mp h0.symm).1
    exact hblock_ne B₀ (by rw [hsb]; exact List.mem_cons_self) hB₀_nil

end Papers.arxiv_2103_02995
end
