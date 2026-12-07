module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Algebra
   of Data Reconciliation", arXiv:2110.06313 (v3), https://arxiv.org/abs/2110.06313. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_06313.NodeTree
public import «Papers».arxiv_2110_06313.Defs
public import «Papers».arxiv_2110_06313.Rewriting
public import «Papers».arxiv_2110_06313.SimpleSeqBasics
public import «Papers».arxiv_2110_06313.StructuralTheorem

import «Papers».arxiv_2110_06313.OrderChains
import «Papers».arxiv_2110_06313.Completeness
import Mathlib.Data.Finset.Card

/-!
# Refluent Command Sequences

This module formalizes the first part of Section 7 (``, lines 1289–1395) of
*Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms, building on
`NodeTree`, `Defs`, `Rewriting`, `SimpleSeqBasics`, `OrderChains`, `StructuralTheorem`, and
`Completeness` (see `Papers.arxiv_2110_06313.RefluentReduction` for the remainder of Section 7):
1. **Node-disjoint refluence characterization (Theorem ``)**: necessary and
   sufficient leader-level conditions for two node-disjoint non-breaking simple sequences to be
   refluent (`refluent_iff_of_disjoint_nodes`).
2. **Independence propagation along `≪` (Lemma ``)**: `orderRel_seqIndepCmd_left`.

## Main declarations

* `refluent_iff_of_disjoint_nodes`.
* `orderRel_seqIndepCmd_left`.

## Source correspondence

* Theorem ``: `refluent_iff_of_disjoint_nodes`.
* Lemma ``: `orderRel_seqIndepCmd_left`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section SharedHelpers

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem not_wequiv_zero_of_evalSeq_ne_none {T : NodeStructure N}
    {α : CommandSeq N D F E} {Φ : Filesystem T D F E} (h : evalSeq T α Φ ≠ none) :
    ¬ Wequiv T (↑α : CommandWord N D F E) 0 := by
  intro h0
  have hsem := (semEquiv_def _ _ _).mp (Wequiv.semEquiv h0) Φ
  simp only [evalWord_coe, evalWord_zero] at hsem
  exact h hsem

private theorem not_wequiv_zero_tail_of_of_mul {T : NodeStructure N}
    {τ : Command N D F E} {α : CommandSeq N D F E}
    (hnz : ¬ Wequiv T (↑(FreeMonoid.of τ * α) : CommandWord N D F E) 0) :
    ¬ Wequiv T (↑α : CommandWord N D F E) 0 := by
  intro h0
  apply hnz
  rw [WithZero.coe_mul]
  simpa using (Wequiv.refl T (↑(FreeMonoid.of τ) : CommandWord N D F E)).mul_congr h0

private theorem indepNodes_or_lt_or_lt' (T : NodeStructure N) {a b : N} (hne : a ≠ b) :
    T.IndepNodes a b ∨ T.lt a b ∨ T.lt b a := by
  by_cases hab : T.le a b
  · exact (T.le_iff_eq_or_lt.mp hab).elim (fun h ↦ absurd h hne) (Or.inr ∘ Or.inl)
  · by_cases hba : T.le b a
    · exact (T.le_iff_eq_or_lt.mp hba).elim (fun h ↦ absurd h.symm hne) (Or.inr ∘ Or.inr)
    · exact Or.inl (T.indepNodes_iff.mpr ⟨hab, hba⟩)

private theorem isTree_update_iff' {T : NodeStructure N} (Φ : Filesystem T D F E) (n : N)
    (x : FsValue D F E) [DecidableEq N] :
    T.IsTree (Function.update Φ n x) ↔
      (x.tp ≠ .empty → ∀ p, T.parent n = some p → (Φ p).tp = .dir) ∧
      (x.tp ≠ .dir → ∀ c, T.parent c = some n → (Φ c).tp = .empty) := by
  have hup : (fun m ↦ (Function.update Φ n x m).tp) =
      Function.update (fun m ↦ (Φ m).tp) n x.tp := by
    ext m
    by_cases hm : m = n
    · subst hm; simp [Function.update_self]
    · simp [Function.update_of_ne hm]
  rw [T.isTree_iff_isTreeTp, hup]
  exact T.isTreeTp_update_iff ((T.isTree_iff_isTreeTp Φ).mp Φ.isTree) n x.tp

private theorem nodup_of_orderChain' {T : NodeStructure N}
    {l : List (Command N D F E)} (hchain : OrderChain T l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ ?_, ih (orderChain_iff.mpr (orderChain_iff.mp hchain).tail)⟩
    obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem ha
    have hsplit : ((a :: r₁) ++ a :: r₂).IsChain (OrderRel T) := by simpa using hchain
    have hpref : OrderChain T (a :: r₁ ++ [a]) := by
      rw [orderChain_iff]; simpa using (List.isChain_split.mp hsplit).1
    exact OrderRel.no_cycle a (hpref.transGen_of_ends (by simp) rfl List.getLast?_concat)

private theorem exists_leader_chain_of_mem {T : NodeStructure N} {α : CommandSeq N D F E}
    {τ : Command N D F E} (hτ : τ ∈ α.toList) :
    ∃ σ, IsLeader T α σ ∧ (σ = τ ∨ Relation.TransGen (OrderRel T) σ τ) := by
  classical
  by_cases hlead : IsLeader T α τ
  · exact ⟨τ, hlead, Or.inl rfl⟩
  · have hstep : ∀ k : ℕ,
        (∃ σ, IsLeader T α σ ∧ Relation.TransGen (OrderRel T) σ τ) ∨
          ∃ l : List (Command N D F E), l.length = k + 1 ∧
            (∀ ω ∈ l, ω ∈ α.toList) ∧ OrderChain T l ∧ l.getLast? = some τ := by
      intro k
      induction k with
      | zero =>
        refine Or.inr ⟨[τ], rfl, fun ω hω ↦ ?_, OrderChain.singleton T τ, rfl⟩
        simp only [List.mem_singleton] at hω; subst hω; exact hτ
      | succ k ih =>
        rcases ih with hex | ⟨l, hlen, hlmem, hlchain, hlast⟩
        · exact Or.inl hex
        · cases l with
          | nil => simp at hlen
          | cons a l' =>
            by_cases hlead_a : IsLeader T α a
            · have hk_pos : 1 ≤ k := by
                by_contra hk0
                have hk_eq : k = 0 := by omega
                subst hk_eq
                cases l' with
                | cons _ _ => simp at hlen
                | nil =>
                  simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                  subst hlast; exact hlead hlead_a
              exact Or.inl ⟨a, hlead_a, hlchain.transGen_of_ends (by omega) rfl hlast⟩
            · rw [isLeader_iff] at hlead_a; push Not at hlead_a
              obtain ⟨ρ, hρ_mem, hord⟩ := hlead_a (hlmem a (by simp))
              refine Or.inr ⟨ρ :: a :: l', by simp [hlen], fun ω hω ↦ ?_,
                hlchain.cons_cons hord, by simpa using hlast⟩
              rcases List.mem_cons.mp hω with rfl | hω' <;> [exact hρ_mem; exact hlmem ω hω']
    rcases hstep α.toList.length with ⟨σ, hσ, htr⟩ | ⟨l, hlen, hlmem, hlchain, _⟩
    · exact ⟨σ, hσ, Or.inr htr⟩
    · exfalso
      have hcard := Finset.card_le_card (s := l.toFinset) (t := α.toList.toFinset) fun x hx ↦
        List.mem_toFinset.mpr (hlmem x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup (nodup_of_orderChain' hlchain), hlen] at hcard
      have hle := List.toFinset_card_le α.toList
      omega

private theorem ancestor_dir_of_isLeader_isUp {T : NodeStructure N} {α : CommandSeq N D F E}
    {Φ : Filesystem T D F E} (hcond : NonBreakingCond T α Φ)
    {σ : Command N D F E} (hlead : IsLeader T α σ) (hup : σ.IsUp)
    {a : N} (hlt : T.lt a σ.node) :
    (Φ a).tp = .dir := by
  obtain ⟨hσ_in, hσ_up, _⟩ := (nonBreakingCond_iff.mp hcond) σ (isLeader_iff.mp hlead).1
  rw [Command.isUp_iff] at hup
  cases hin : σ.inType with
  | empty =>
    have hout : σ.outType = .file ∨ σ.outType = .dir := by
      rw [hin] at hup
      cases ho : σ.outType <;> rw [ho] at hup <;> simp_all
    exact hσ_up hlead ⟨hin, hout⟩ a hlt
  | file => exact Φ.isTree.tp_eq_dir_of_lt hlt (by rw [hσ_in, hin]; decide)
  | dir => rw [hin] at hup; cases ho : σ.outType <;> rw [ho] at hup <;> exact absurd hup (by decide)

private theorem isUp_leader_chain {T : NodeStructure N} {α : CommandSeq N D F E}
    {ω : Command N D F E} (hω : ω ∈ α.toList) (hup : ω.IsUp) :
    ∃ ω₀, IsLeader T α ω₀ ∧ ω₀.IsUp ∧ T.le ω₀.node ω.node ∧
      (ω₀ = ω ∨ Relation.TransGen (OrderRel T) ω₀ ω) := by
  obtain ⟨ω₀, hlead, hrel⟩ := exists_leader_chain_of_mem (T := T) hω
  rcases hrel with rfl | htr
  · exact ⟨ω₀, hlead, hup, T.le_refl _, Or.inl rfl⟩
  · rcases transGen_orderRel_dir htr with ⟨_, hωd, _⟩ | ⟨h0u, _, hlt⟩
    · exact absurd ⟨hup, hωd⟩ (Command.not_isUp_and_isDown ω)
    · exact ⟨ω₀, hlead, h0u, T.le_of_lt hlt, Or.inr htr⟩

private theorem no_orderChain_ending_at_leader' {T : NodeStructure N}
    {α : CommandSeq N D F E} {σ : Command N D F E} (hlead : IsLeader T α σ)
    {l : List (Command N D F E)} (hchain : OrderChain T l) (hl2 : 2 ≤ l.length)
    (hlmem : ∀ ω ∈ l, ω ∈ α.toList) (hlast : l.getLast? = some σ) : False := by
  obtain ⟨l_pre, rfl⟩ := list_split_last hlast
  cases l_pre using List.reverseRecOn with
  | nil => simp at hl2
  | append_singleton l_init prev =>
    rw [orderChain_iff] at hchain
    have hsplit : (l_init ++ prev :: σ :: []).IsChain (OrderRel T) := by simpa using hchain
    exact (isLeader_iff.mp hlead).2 prev (hlmem prev (by simp))
      (List.isChain_append_cons_cons.mp hsplit).2.1

private theorem orderRel_of_parent_of_not_indep {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α)
    (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    {σ τ : Command N D F E} (hσ : σ ∈ α.toList) (hτ : τ ∈ α.toList)
    (hpar : T.parent σ.node = some τ.node ∨ T.parent τ.node = some σ.node)
    (hnind : ¬ Indep T σ τ) :
    OrderRel T σ τ ∨ OrderRel T τ σ := by
  have hne : σ.node ≠ τ.node := hpar.elim
    (fun hp heq ↦ T.lt_irrefl _ (heq ▸ T.lt_of_parent hp))
    (fun hp heq ↦ T.lt_irrefl _ (heq ▸ T.lt_of_parent hp))
  obtain ⟨l, hl2, _, hchain, hends⟩ :=
    exists_orderChain_of_not_indep hsim hnz hσ hτ hne hnind
  have len_two : ∀ {a b : Command N D F E},
      l.head? = some a → l.getLast? = some b →
      (T.parent a.node = some b.node ∨ T.parent b.node = some a.node) → OrderRel T a b := by
    intro a b hh hl hab
    cases l with
    | nil => simp at hl2
    | cons x l' =>
      cases l' with
      | nil => simp at hl2
      | cons y l'' =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst x
        rw [orderChain_iff, List.isChain_cons_cons] at hchain
        cases l'' with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          subst y; exact hchain.1
        | cons _ _ =>
          exfalso
          have htr := OrderChain.transGen_of_ends (orderChain_iff.mpr hchain.2) (by simp) rfl
            (by simpa using hl)
          rcases hchain.1.same_direction with ⟨_, hyd, hp1⟩ | ⟨_, hyu, hp1⟩
          · rcases transGen_orderRel_dir htr with ⟨_, _, hlt_by⟩ | ⟨hyu, _, _⟩
            · rcases hab with hp2 | hp2
              · exact T.lt_irrefl y.node (Option.some.inj (hp1.symm.trans hp2) ▸ hlt_by)
              · exact T.lt_asymm (T.lt_trans hlt_by (T.lt_of_parent hp1)) (T.lt_of_parent hp2)
            · exact Command.not_isUp_and_isDown y ⟨hyu, hyd⟩
          · rcases transGen_orderRel_dir htr with ⟨hyd, _, _⟩ | ⟨_, _, hlt_yb⟩
            · exact Command.not_isUp_and_isDown y ⟨hyu, hyd⟩
            · rcases hab with hp2 | hp2
              · exact T.lt_asymm (T.lt_trans (T.lt_of_parent hp1) hlt_yb) (T.lt_of_parent hp2)
              · exact T.lt_irrefl _
                  (T.lt_of_lt_of_le (T.lt_of_parent hp1) (T.le_parent_of_lt hlt_yb hp2))
  exact hends.elim (fun ⟨hh, hl⟩ ↦ Or.inl (len_two hh hl hpar))
    (fun ⟨hh, hl⟩ ↦ Or.inr (len_two hh hl hpar.symm))

private theorem apply_ne_none_of_isLeader_of_evalSeq {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α)
    {σ : Command N D F E} (hlead : IsLeader T α σ)
    {Φ : Filesystem T D F E} (heval : evalSeq T α Φ ≠ none) :
    σ.apply T Φ ≠ none := by
  have hnz := not_wequiv_zero_of_evalSeq_ne_none heval
  obtain ⟨l₁, l₂, ha_eq⟩ := List.append_of_mem (isLeader_iff.mp hlead).1
  have hα_of : α = FreeMonoid.ofList (l₁ ++ σ :: l₂) :=
    freeMonoid_eq_of_toList_eq (by simpa using ha_eq)
  have hweq := wequiv_cons_of_isLeader (hα_of ▸ hsim) (hα_of ▸ hlead) (hα_of ▸ hnz)
  have hsem := (semEquiv_def _ _ _).mp (Wequiv.semEquiv hweq) Φ
  rw [← hα_of, evalWord_coe, evalWord_coe] at hsem
  have heq_cons : FreeMonoid.ofList (σ :: l₁ ++ l₂) =
      FreeMonoid.of σ * FreeMonoid.ofList (l₁ ++ l₂) :=
    freeMonoid_eq_of_toList_eq (by simp)
  rw [hsem, heq_cons, evalSeq_of_mul] at heval
  intro hnone; rw [hnone] at heval; exact heval rfl

private theorem evalSeq_val_of_not_mem_nodes' {T : NodeStructure N}
    {α : CommandSeq N D F E} {Φ ψ : Filesystem T D F E}
    (heval : evalSeq T α Φ = some ψ) {n : N}
    (hnot : n ∉ α.toList.map Command.node) :
    ψ n = Φ n := by
  induction α using FreeMonoid.inductionOn' generalizing Φ with
  | one => rw [evalSeq_one, Option.some.injEq] at heval; subst heval; rfl
  | of_mul σ α' ih =>
    rw [evalSeq_of_mul] at heval
    cases happ : σ.apply T Φ with
    | none => rw [happ] at heval; cases heval
    | some Φ' =>
      rw [happ, Option.bind_some] at heval
      rw [FreeMonoid.toList_of_mul, List.map_cons, List.mem_cons, not_or] at hnot
      exact (ih heval hnot.2).trans (Command.apply_val_of_ne happ hnot.1)

private theorem evalSeq_val_of_mem_of_simple' {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α) {Φ ψ : Filesystem T D F E}
    (heval : evalSeq T α Φ = some ψ) {σ : Command N D F E} (hσ : σ ∈ α.toList) :
    ψ σ.node = σ.outVal := by
  induction α using FreeMonoid.inductionOn' generalizing Φ with
  | one => simp at hσ
  | of_mul τ α' ih =>
    rw [evalSeq_of_mul] at heval
    cases happ : τ.apply T Φ with
    | none => rw [happ] at heval; cases heval
    | some Φ' =>
      rw [happ, Option.bind_some] at heval
      obtain ⟨hdisj, hsim'⟩ := Simple.of_mul.mp hsim
      rw [FreeMonoid.toList_of_mul, List.mem_cons] at hσ
      rcases hσ with rfl | hσ'
      · have hnot : σ.node ∉ α'.toList.map Command.node := by
          simp only [List.mem_map, not_exists, not_and]
          exact fun x hx hnode ↦ hdisj x hx hnode
        exact (evalSeq_val_of_not_mem_nodes' heval hnot).trans (Command.apply_val_self happ)
      · exact ih hsim' heval hσ'

end SharedHelpers

section RefluentDisjoint

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private def ActiveLeader (T : NodeStructure N) (α : CommandSeq N D F E)
    (σ : Command N D F E) : Prop :=
  IsLeader T α σ ∧ ¬ (σ.inType = .empty ∧ σ.outType = .empty)

private theorem activeLeader_lt_inType_dir {T : NodeStructure N} {α : CommandSeq N D F E}
    (hsim : Simple α) (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    {σ₁ σ₂ : Command N D F E} (ha₁ : ActiveLeader T α σ₁) (ha₂ : ActiveLeader T α σ₂)
    (hlt : T.lt σ₁.node σ₂.node) :
    σ₁.inType = .dir := by
  by_contra hne_dir
  have hne : σ₁.node ≠ σ₂.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt)
  have hnind : ¬ Indep T σ₁ σ₂ := by
    intro hind
    rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨h1, _⟩ | h2⟩ | ⟨hlt', _⟩
    · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
    · exact hne_dir h1
    · exact ha₂.2 h2
    · exact T.lt_asymm hlt hlt'
  obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
    exists_orderChain_of_not_indep hsim hnz (isLeader_iff.mp ha₁.1).1
      (isLeader_iff.mp ha₂.1).1 hne hnind
  exact hlends.elim (fun ⟨_, hl⟩ ↦ no_orderChain_ending_at_leader' ha₂.1 hlchain hl2 hlmem hl)
    (fun ⟨_, hl⟩ ↦ no_orderChain_ending_at_leader' ha₁.1 hlchain hl2 hlmem hl)

private theorem exists_activeLeader_chain {T : NodeStructure N} {α : CommandSeq N D F E}
    {τ : Command N D F E} (hτ : τ ∈ α.toList) (hnlead : ¬ IsLeader T α τ) :
    ∃ σ, ActiveLeader T α σ ∧ Relation.TransGen (OrderRel T) σ τ := by
  obtain ⟨σ, hlead, hrel⟩ := exists_leader_chain_of_mem (T := T) hτ
  rcases hrel with rfl | htr
  · exact absurd hlead hnlead
  · have hstr := (transGen_orderRel_prop htr).2.1
    exact ⟨σ, ⟨hlead, fun ⟨h1, h2⟩ ↦ Command.isStructural_iff.mp hstr (h1.trans h2.symm)⟩, htr⟩

private noncomputable def combinedWitnessFsFn [Nonempty D] [Nonempty F] [Nonempty E]
    (T : NodeStructure N) (α β : CommandSeq N D F E) (k : N) : FsValue D F E := by
  classical
  exact if (∃ σ, ActiveLeader T α σ ∧ T.lt k σ.node) ∨
      (∃ τ, ActiveLeader T β τ ∧ T.lt k τ.node) then
    FsValue.defaultOfType .dir
  else if hα : ∃ σ, ActiveLeader T α σ ∧ σ.node = k then
    FsValue.defaultOfType (Classical.choose hα).inType
  else if hβ : ∃ τ, ActiveLeader T β τ ∧ τ.node = k then
    FsValue.defaultOfType (Classical.choose hβ).inType
  else
    FsValue.defaultOfType .empty

private noncomputable def combinedWitnessFs [Nonempty D] [Nonempty F] [Nonempty E]
    (T : NodeStructure N) (α β : CommandSeq N D F E) : Filesystem T D F E where
  toFun := combinedWitnessFsFn T α β
  isTree := by
    classical
    refine NodeStructure.IsTree.of_finite_le_support (fun m p hmp hm ↦ ?_)
      ((α.toList ++ β.toList).map Command.node).toFinset fun x hx ↦ ?_
    · change (combinedWitnessFsFn T α β m).tp ≠ .empty at hm
      have hpm : T.lt p m := T.lt_of_parent hmp
      have hdir : (∃ σ, ActiveLeader T α σ ∧ T.lt p σ.node) ∨
          (∃ τ, ActiveLeader T β τ ∧ T.lt p τ.node) := by
        unfold combinedWitnessFsFn at hm
        split_ifs at hm with h1 h2 h3
        · rcases h1 with ⟨σ, ha, hlt⟩ | ⟨τ, ha, hlt⟩
          · exact Or.inl ⟨σ, ha, T.lt_trans hpm hlt⟩
          · exact Or.inr ⟨τ, ha, T.lt_trans hpm hlt⟩
        · obtain ⟨ha, hnode⟩ := Classical.choose_spec h2; exact Or.inl ⟨_, ha, hnode.symm ▸ hpm⟩
        · obtain ⟨ha, hnode⟩ := Classical.choose_spec h3; exact Or.inr ⟨_, ha, hnode.symm ▸ hpm⟩
        · simp only [FsValue.tp_defaultOfType] at hm; exact absurd rfl hm
      change (combinedWitnessFsFn T α β p).tp = .dir
      unfold combinedWitnessFsFn; simp [hdir]
    · unfold combinedWitnessFsFn at hx
      split_ifs at hx with h1 h2 h3
      · rcases h1 with ⟨σ, ha, hlt⟩ | ⟨τ, ha, hlt⟩
        · exact ⟨σ.node, List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨σ, List.mem_append_left _ (isLeader_iff.mp ha.1).1, rfl⟩), T.le_of_lt hlt⟩
        · exact ⟨τ.node, List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨τ, List.mem_append_right _ (isLeader_iff.mp ha.1).1, rfl⟩), T.le_of_lt hlt⟩
      · obtain ⟨ha, hnode⟩ := Classical.choose_spec h2
        refine ⟨(Classical.choose h2).node, List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨Classical.choose h2, List.mem_append_left _ (isLeader_iff.mp ha.1).1, rfl⟩), ?_⟩
        rw [hnode]; exact T.le_refl x
      · obtain ⟨ha, hnode⟩ := Classical.choose_spec h3
        refine ⟨(Classical.choose h3).node, List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨Classical.choose h3, List.mem_append_right _ (isLeader_iff.mp ha.1).1, rfl⟩), ?_⟩
        rw [hnode]; exact T.le_refl x
      · simp only [FsValue.tp_defaultOfType] at hx; exact absurd rfl hx

private theorem combinedWitnessFs_tp_of_lt_left [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {α β : CommandSeq N D F E} {σ : Command N D F E}
    (ha : ActiveLeader T α σ) {a : N} (hlt : T.lt a σ.node) :
    (combinedWitnessFs T α β a).tp = .dir := by
  classical
  change (combinedWitnessFsFn T α β a).tp = .dir
  unfold combinedWitnessFsFn
  have hex : (∃ σ', ActiveLeader T α σ' ∧ T.lt a σ'.node) ∨
      (∃ τ, ActiveLeader T β τ ∧ T.lt a τ.node) := Or.inl ⟨σ, ha, hlt⟩
  simp [hex]

private theorem combinedWitnessFs_tp_symm [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {α β : CommandSeq N D F E} (_hsimβ : Simple β)
    (hdisj : ∀ σ ∈ α.toList, ∀ τ ∈ β.toList, σ.node ≠ τ.node) (n : N) :
    (combinedWitnessFs T β α n).tp = (combinedWitnessFs T α β n).tp := by
  classical
  change (combinedWitnessFsFn T β α n).tp = (combinedWitnessFsFn T α β n).tp
  unfold combinedWitnessFsFn
  by_cases h1 : (∃ σ, ActiveLeader T α σ ∧ T.lt n σ.node) ∨
      (∃ τ, ActiveLeader T β τ ∧ T.lt n τ.node)
  · have h1' : (∃ σ, ActiveLeader T β σ ∧ T.lt n σ.node) ∨
        (∃ τ, ActiveLeader T α τ ∧ T.lt n τ.node) := h1.symm
    simp [h1, h1']
  · have h1' : ¬ ((∃ σ, ActiveLeader T β σ ∧ T.lt n σ.node) ∨
        (∃ τ, ActiveLeader T α τ ∧ T.lt n τ.node)) := fun h ↦ h1 h.symm
    simp only [h1, h1', ↓reduceIte]
    by_cases hα : ∃ σ, ActiveLeader T α σ ∧ σ.node = n
    · have hnβ : ¬ ∃ τ, ActiveLeader T β τ ∧ τ.node = n := by
        rintro ⟨τ, haτ, hτn⟩; obtain ⟨σ, haσ, hσn⟩ := hα
        exact hdisj σ (isLeader_iff.mp haσ.1).1 τ (isLeader_iff.mp haτ.1).1 (hσn.trans hτn.symm)
      simp [hα, hnβ]
    · by_cases hβ : ∃ τ, ActiveLeader T β τ ∧ τ.node = n
      · simp only [hα, hβ, ↓reduceDIte, FsValue.tp_defaultOfType]
      · simp [hα, hβ]

private def RefluentLeaderCond (T : NodeStructure N) (α β : CommandSeq N D F E) : Prop :=
  ∀ σ, IsLeader T α σ →
    SeqIndepCmd T β σ ∨
    (σ.inType = .empty ∧ (σ.outType = .file ∨ σ.outType = .dir) ∧
      ∃ p, T.parent σ.node = some p ∧ ∃ τ ∈ β.toList, τ.node = p ∧ τ.inType = .dir ∧
        (τ.outType = .file ∨ τ.outType = .empty)) ∨
    (∃ c, T.parent c = some σ.node ∧ σ.inType = .dir ∧ (σ.outType = .file ∨ σ.outType = .empty) ∧
      ∃ τ, IsLeader T β τ ∧ τ.node = c ∧ τ.inType = .empty ∧
        (τ.outType = .file ∨ τ.outType = .dir))

private theorem no_activeLeader_below_of_cond {T : NodeStructure N}
    {α β : CommandSeq N D F E} (hsimβ : Simple β)
    (hdisj : ∀ σ ∈ α.toList, ∀ τ ∈ β.toList, σ.node ≠ τ.node)
    (hnzβ : ¬ Wequiv T (↑β : CommandWord N D F E) 0)
    (hcondα : RefluentLeaderCond T α β)
    {σ : Command N D F E} (hleadσ : IsLeader T α σ) (hσ_ndir : σ.inType ≠ .dir)
    {τ : Command N D F E} (haτ : ActiveLeader T β τ) (hlt : T.lt σ.node τ.node) :
    False := by
  rcases hcondα σ hleadσ with hind | ⟨_, _, p, hp, ω, hω, hωn, _, hωo⟩ | ⟨_, _, hσd, _⟩
  · rcases (indep_iff.mp ((seqIndepCmd_iff.mp hind τ (isLeader_iff.mp haτ.1).1).symm)).2 with
      hinc | ⟨_, ⟨h1, _⟩ | h2⟩ | ⟨hlt', _⟩
    · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
    · exact hσ_ndir h1
    · exact haτ.2 h2
    · exact T.lt_asymm hlt hlt'
  · have hωτ_lt : T.lt ω.node τ.node := hωn ▸ T.lt_trans (T.lt_of_parent hp) hlt
    have hnind : ¬ Indep T ω τ := by
      intro hind
      rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨_, h1⟩ | h2⟩ | ⟨hlt', _⟩
      · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hωτ_lt)
      · rcases hωo with h | h <;> rw [h] at h1 <;> cases h1
      · exact haτ.2 h2
      · exact T.lt_asymm hωτ_lt hlt'
    obtain ⟨_, _, hcov, _⟩ := structural_chain_of_not_indep hsimβ hnzβ hω
      (isLeader_iff.mp haτ.1).1 (fun h ↦ T.lt_irrefl _ (h ▸ hωτ_lt)) hnind
    obtain ⟨γ, hγ, hγn, _⟩ := hcov σ.node (Or.inl ⟨hωn ▸ T.lt_of_parent hp, hlt⟩)
    exact hdisj σ (isLeader_iff.mp hleadσ).1 γ hγ hγn.symm
  · exact hσ_ndir hσd

private theorem combinedWitnessFs_nonBreakingCond [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (hdisj : ∀ σ ∈ α.toList, ∀ τ ∈ β.toList, σ.node ≠ τ.node)
    (hnzα : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    (hnzβ : ¬ Wequiv T (↑β : CommandWord N D F E) 0)
    (hcondα : RefluentLeaderCond T α β) (hcondβ : RefluentLeaderCond T β α) :
    NonBreakingCond T α (combinedWitnessFs T α β) := by
  classical
  rw [nonBreakingCond_iff]
  intro σ hσ
  refine ⟨?_, ?_, ?_⟩
  · by_cases hlead : IsLeader T α σ
    · by_cases hemp : σ.inType = .empty ∧ σ.outType = .empty
      · change (combinedWitnessFsFn T α β σ.node).tp = σ.inType
        unfold combinedWitnessFsFn
        split_ifs with h1 h2 h3
        · exfalso
          rcases h1 with ⟨σ', ha', hlt⟩ | ⟨τ, haτ, hlt⟩
          · have hnind : ¬ Indep T σ σ' := by
              intro hind
              rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨h1, _⟩ | h2⟩ | ⟨hlt', _⟩
              · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
              · rw [hemp.1] at h1; cases h1
              · exact ha'.2 h2
              · exact T.lt_asymm hlt hlt'
            obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ := exists_orderChain_of_not_indep hsimα hnzα
              hσ (isLeader_iff.mp ha'.1).1 (fun h ↦ T.lt_irrefl _ (h ▸ hlt)) hnind
            rcases hlends with ⟨_, hl⟩ | ⟨hh, hl⟩
            · exact no_orderChain_ending_at_leader' ha'.1 hlchain hl2 hlmem hl
            · rcases transGen_orderRel_dir (hlchain.transGen_of_ends hl2 hh hl) with
                ⟨_, hσd, _⟩ | ⟨_, _, hlt_στ⟩
              · rw [Command.isDown_iff, hemp.1] at hσd; cases hσd
              · exact T.lt_asymm hlt hlt_στ
          · exact no_activeLeader_below_of_cond hsimβ hdisj hnzβ hcondα hlead
              (by simp [hemp.1]) haτ hlt
        · obtain ⟨ha_c, hnode_c⟩ := Classical.choose_spec h2
          rw [hsimα.eq_of_mem_of_node_eq (isLeader_iff.mp ha_c.1).1 hσ hnode_c] at ha_c
          exact absurd hemp ha_c.2
        · obtain ⟨ha_c, hnode_c⟩ := Classical.choose_spec h3
          exact absurd hnode_c.symm (hdisj σ hσ _ (isLeader_iff.mp ha_c.1).1)
        · simp [hemp.1]
      · have haσ : ActiveLeader T α σ := ⟨hlead, hemp⟩
        change (combinedWitnessFsFn T α β σ.node).tp = σ.inType
        unfold combinedWitnessFsFn
        split_ifs with h1 h2
        · simp only [FsValue.tp_defaultOfType]
          rcases h1 with ⟨σ', ha', hlt⟩ | ⟨τ, haτ, hlt⟩
          · exact (activeLeader_lt_inType_dir hsimα hnzα haσ ha' hlt).symm
          · by_contra hne_dir
            exact no_activeLeader_below_of_cond hsimβ hdisj hnzβ hcondα hlead
              (fun h ↦ hne_dir h.symm) haτ hlt
        · obtain ⟨ha_c, hnode_c⟩ := Classical.choose_spec h2
          have heq := hsimα.eq_of_mem_of_node_eq (isLeader_iff.mp ha_c.1).1 hσ hnode_c
          simp only [FsValue.tp_defaultOfType, heq]
        · exact absurd ⟨σ, haσ, rfl⟩ h2
        · exact absurd ⟨σ, haσ, rfl⟩ h2
    · obtain ⟨σ₀, ha₀, htr⟩ := exists_activeLeader_chain hσ hlead
      obtain ⟨_, _, hyσ⟩ := Relation.TransGen.tail'_iff.mp htr
      rcases transGen_orderRel_dir htr with ⟨_, hσd, hlt_σ0⟩ | ⟨h0u, hσu, hlt_0σ⟩
      · have hσid : σ.inType = .dir := by
          rcases orderRel_iff.mp hyσ with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h2, h3⟩
          · exact h1
          · exfalso
            have hup : σ.IsUp := by
              rw [Command.isUp_iff, h2]; rcases h3 with h | h <;> rw [h] <;> decide
            exact Command.not_isUp_and_isDown σ ⟨hup, hσd⟩
        rw [hσid]
        exact combinedWitnessFs_tp_of_lt_left ha₀ hlt_σ0
      · have hσie : σ.inType = .empty := by
          rcases orderRel_iff.mp hyσ with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h3, _⟩
          · exfalso
            have hdown : σ.IsDown := by
              rw [Command.isDown_iff, h1]; rcases h2 with h | h <;> rw [h] <;> decide
            exact Command.not_isUp_and_isDown σ ⟨hσu, hdown⟩
          · exact h3
        rw [hσie]
        change (combinedWitnessFsFn T α β σ.node).tp = .empty
        unfold combinedWitnessFsFn
        split_ifs with h1 h2 h3
        · exfalso
          rcases h1 with ⟨ρ, haρ, hlt_σρ⟩ | ⟨τ, haτ, hlt_στ⟩
          · have hdir := activeLeader_lt_inType_dir hsimα hnzα ha₀ haρ (T.lt_trans hlt_0σ hlt_σρ)
            rw [Command.isUp_iff, hdir] at h0u
            cases h : σ₀.outType <;> rw [h] at h0u <;> exact absurd h0u (by decide)
          · have h0_ndir : σ₀.inType ≠ .dir := fun hd ↦ by
              rw [Command.isUp_iff, hd] at h0u
              cases h : σ₀.outType <;> rw [h] at h0u <;> exact absurd h0u (by decide)
            exact no_activeLeader_below_of_cond hsimβ hdisj hnzβ hcondα ha₀.1 h0_ndir
              haτ (T.lt_trans hlt_0σ hlt_στ)
        · exfalso
          obtain ⟨ha_c, hnode_c⟩ := Classical.choose_spec h2
          rw [hsimα.eq_of_mem_of_node_eq (isLeader_iff.mp ha_c.1).1 hσ hnode_c] at ha_c
          exact hlead ha_c.1
        · exfalso
          obtain ⟨ha_c, hnode_c⟩ := Classical.choose_spec h3
          exact hdisj σ hσ _ (isLeader_iff.mp ha_c.1).1 hnode_c.symm
        · simp only [FsValue.tp_defaultOfType]
  · intro hlead ⟨_, hσoe⟩ a hlt_aσ
    have hemp : ¬ (σ.inType = .empty ∧ σ.outType = .empty) := fun ⟨_, h⟩ ↦ by
      rcases hσoe with h' | h' <;> rw [h'] at h <;> cases h
    exact combinedWitnessFs_tp_of_lt_left ⟨hlead, hemp⟩ hlt_aσ
  · intro ⟨_, hσod⟩ b hlt_σb hb_not
    have below_β_impossible : ∀ {τ : Command N D F E}, ActiveLeader T β τ → T.lt σ.node τ.node →
        RefluentLeaderCond T β α →
        (∃ p, T.parent τ.node = some p ∧ ∃ ω ∈ α.toList, ω.node = p ∧ ω.inType = .dir ∧
          (ω.outType = .file ∨ ω.outType = .empty)) ∧ τ.inType = .empty := by
      intro τ haτ hlt_στ hcβ
      rcases hcβ τ haτ.1 with hind | ⟨hτi, _, p, hp, ω, hω, hωn, hωi, hωo⟩ |
          ⟨_, hc, _, _, ρ, hleadρ, hρn, _, hρo⟩
      · exfalso
        rcases (indep_iff.mp (seqIndepCmd_iff.mp hind σ hσ)).2 with
          hinc | ⟨_, ⟨_, h1⟩ | h2⟩ | ⟨hlt', _⟩
        · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_στ)
        · rcases hσod with h | h <;> rw [h] at h1 <;> cases h1
        · exact haτ.2 h2
        · exact T.lt_asymm hlt_στ hlt'
      · exact ⟨⟨p, hp, ω, hω, hωn, hωi, hωo⟩, hτi⟩
      · exfalso
        have hlt_σρ : T.lt σ.node ρ.node := T.lt_trans hlt_στ (hρn ▸ T.lt_of_parent hc)
        have hnind : ¬ Indep T σ ρ := by
          intro hind
          rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨_, h1⟩ | ⟨_, h2⟩⟩ | ⟨hlt', _⟩
          · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_σρ)
          · rcases hσod with h | h <;> rw [h] at h1 <;> cases h1
          · rcases hρo with h | h <;> rw [h] at h2 <;> cases h2
          · exact T.lt_asymm hlt_σρ hlt'
        obtain ⟨_, _, hmid, _⟩ := structural_chain_of_not_indep hsimα hnzα hσ
          (isLeader_iff.mp hleadρ).1 (fun h ↦ T.lt_irrefl _ (h ▸ hlt_σρ)) hnind
        obtain ⟨γ, hγ, hγn, _⟩ := hmid τ.node (Or.inl ⟨hlt_στ, hρn ▸ T.lt_of_parent hc⟩)
        exact hdisj γ hγ τ (isLeader_iff.mp haτ.1).1 hγn
    change (combinedWitnessFsFn T α β b).tp = .empty
    unfold combinedWitnessFsFn
    split_ifs with h1 h2 h3
    · exfalso
      rcases h1 with ⟨σ', ha', hlt_bσ'⟩ | ⟨τ, haτ, hlt_bτ⟩
      · have hlt_σσ' : T.lt σ.node σ'.node := T.lt_trans hlt_σb hlt_bσ'
        have hnind : ¬ Indep T σ σ' := by
          intro hind
          rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨_, h1⟩ | h2⟩ | ⟨hlt', _⟩
          · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_σσ')
          · rcases hσod with h | h <;> rw [h] at h1 <;> cases h1
          · exact ha'.2 h2
          · exact T.lt_asymm hlt_σσ' hlt'
        obtain ⟨_, _, hmid, _⟩ := structural_chain_of_not_indep hsimα hnzα hσ
          (isLeader_iff.mp ha'.1).1 (fun h ↦ T.lt_irrefl _ (h ▸ hlt_σσ')) hnind
        obtain ⟨ω, hω_mem, hω_node, _⟩ := hmid b (Or.inl ⟨hlt_σb, hlt_bσ'⟩)
        exact hb_not (List.mem_map.mpr ⟨ω, hω_mem, hω_node⟩)
      · obtain ⟨⟨p, hp, ω, hω, hωn, hωi, _⟩, _⟩ :=
          below_β_impossible haτ (T.lt_trans hlt_σb hlt_bτ) hcondβ
        have hbω : T.le b ω.node := hωn ▸ T.le_parent_of_lt hlt_bτ hp
        rcases T.le_iff_eq_or_lt.mp hbω with rfl | hlt_bω
        · exact hb_not (List.mem_map.mpr ⟨ω, hω, rfl⟩)
        · have hlt_σω : T.lt σ.node ω.node := T.lt_trans hlt_σb hlt_bω
          have hnind : ¬ Indep T σ ω := by
            intro hind
            rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩ | ⟨hlt', _⟩
            · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_σω)
            · rcases hσod with h | h <;> rw [h] at h1 <;> cases h1
            · rw [hωi] at h2; cases h2
            · exact T.lt_asymm hlt_σω hlt'
          obtain ⟨_, _, hmid, _⟩ := structural_chain_of_not_indep hsimα hnzα hσ hω
            (fun h ↦ T.lt_irrefl _ (h ▸ hlt_σω)) hnind
          obtain ⟨γ, hγ, hγn, _⟩ := hmid b (Or.inl ⟨hlt_σb, hlt_bω⟩)
          exact hb_not (List.mem_map.mpr ⟨γ, hγ, hγn⟩)
    · exfalso
      obtain ⟨ha_c, hnode_c⟩ := Classical.choose_spec h2
      exact hb_not (List.mem_map.mpr ⟨Classical.choose h2, (isLeader_iff.mp ha_c.1).1, hnode_c⟩)
    · obtain ⟨ha_c, hnode_c⟩ := Classical.choose_spec h3
      simp only [FsValue.tp_defaultOfType]
      exact (below_β_impossible ha_c (hnode_c.symm ▸ hlt_σb) hcondβ).2
    · simp only [FsValue.tp_defaultOfType]

private theorem refluentLeaderCond_of_refluent {T : NodeStructure N}
    {α β : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (hdisj : ∀ σ ∈ α.toList, ∀ τ ∈ β.toList, σ.node ≠ τ.node)
    {Φ : Filesystem T D F E}
    (hevalα : evalSeq T α Φ ≠ none) (hevalβ : evalSeq T β Φ ≠ none) :
    RefluentLeaderCond T α β := by
  classical
  have hnzα := not_wequiv_zero_of_evalSeq_ne_none hevalα
  have hnzβ := not_wequiv_zero_of_evalSeq_ne_none hevalβ
  have hcondα := (nonBreaking_evalSeq_iff hsimα hnzα Φ).mp hevalα
  have hcondβ := (nonBreaking_evalSeq_iff hsimβ hnzβ Φ).mp hevalβ
  intro σ hleadσ
  by_cases hind : SeqIndepCmd T β σ
  · exact Or.inl hind
  · right
    rw [seqIndepCmd_iff] at hind; push Not at hind
    obtain ⟨τ, hτ, hnind⟩ := hind
    have hne : σ.node ≠ τ.node := hdisj σ (isLeader_iff.mp hleadσ).1 τ hτ
    rcases indepNodes_or_lt_or_lt' T hne with hinc | hlt_στ | hlt_τσ
    · exact absurd (indep_iff.mpr ⟨hne.symm, Or.inl (T.indepNodes_symm hinc)⟩) hnind
    · right
      have hτ_act : ¬ (τ.inType = .empty ∧ τ.outType = .empty) := fun ⟨h1, h2⟩ ↦
        hnind (indep_iff.mpr ⟨hne.symm, Or.inr (Or.inr ⟨hlt_στ, Or.inr ⟨h1, h2⟩⟩)⟩)
      have hσ_app := apply_ne_none_of_isLeader_of_evalSeq hsimα hleadσ hevalα
      rw [Command.apply_ne_none_iff] at hσ_app
      have hτ_in_e : τ.inType = .empty := by
        by_contra hne_e
        have hdir := Φ.isTree.tp_eq_dir_of_lt hlt_στ
          (by rw [((nonBreakingCond_iff.mp hcondβ) τ hτ).1]; exact hne_e)
        have hσid : σ.inType = .dir := by
          rw [← ((nonBreakingCond_iff.mp hcondα) σ (isLeader_iff.mp hleadσ).1).1, hdir]
        have hσod : σ.outType = .dir := by
          by_contra hndir
          obtain ⟨c, hpc, hcm⟩ := T.exists_child_le_of_lt hlt_στ
          have hce := ((isTree_update_iff' Φ _ _).mp hσ_app.2).2
            (by rwa [← Command.outType_def]) c hpc
          have hτe : (Φ τ.node).tp = .empty := (T.le_iff_eq_or_lt.mp hcm).elim
            (fun h ↦ h ▸ hce) (fun hlt_cm ↦ Φ.isTree.tp_eq_empty_of_lt hlt_cm (by rw [hce]; decide))
          exact hne_e (((nonBreakingCond_iff.mp hcondβ) τ hτ).1.symm.trans hτe)
        exact hnind (indep_iff.mpr ⟨hne.symm, Or.inr (Or.inr ⟨hlt_στ, Or.inl ⟨hσid, hσod⟩⟩)⟩)
      have hτ_up : τ.IsUp := by
        rw [Command.isUp_iff, hτ_in_e]
        cases ho : τ.outType with
        | empty => exact absurd ⟨hτ_in_e, ho⟩ hτ_act
        | file | dir => decide
      obtain ⟨τ', hleadτ', hτ'u, hτ'le, hrel⟩ := isUp_leader_chain hτ hτ_up
      have hlt_στ' : T.lt σ.node τ'.node := by
        rcases T.comparable_of_le_of_le (T.le_of_lt hlt_στ) hτ'le with hle | hle
        · exact (T.le_iff_eq_or_lt.mp hle).elim
            (fun h ↦ absurd h (hdisj σ (isLeader_iff.mp hleadσ).1 τ' (isLeader_iff.mp hleadτ').1))
            id
        · exfalso
          rcases hrel with rfl | htr
          · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_στ hle)
          · rcases T.le_iff_eq_or_lt.mp hle with h | hlt'
            · exact hdisj σ (isLeader_iff.mp hleadσ).1 τ' (isLeader_iff.mp hleadτ').1 h.symm
            · obtain ⟨_, _, hmid, _⟩ := structural_chain_of_not_indep hsimβ hnzβ
                (isLeader_iff.mp hleadτ').1 hτ
                (transGen_orderRel_prop htr).1 (transGen_orderRel_prop htr).2.2.2.2.1
              obtain ⟨ω, hω, hωn, _⟩ := hmid σ.node (Or.inl ⟨hlt', hlt_στ⟩)
              exact hdisj σ (isLeader_iff.mp hleadσ).1 ω hω hωn.symm
      have hσid : σ.inType = .dir := by
        rw [← ((nonBreakingCond_iff.mp hcondα) σ (isLeader_iff.mp hleadσ).1).1]
        exact ancestor_dir_of_isLeader_isUp hcondβ hleadτ' hτ'u hlt_στ'
      have hσ_ndir : σ.outType ≠ .dir := fun hσod ↦
        hnind (indep_iff.mpr ⟨hne.symm, Or.inr (Or.inr ⟨hlt_στ, Or.inl ⟨hσid, hσod⟩⟩)⟩)
      have hσ_empty_below : ∀ k, T.lt σ.node k → (Φ k).tp = .empty := by
        intro k hk
        obtain ⟨c, hpc, hck⟩ := T.exists_child_le_of_lt hk
        have hce := ((isTree_update_iff' Φ _ _).mp hσ_app.2).2
          (by rwa [← Command.outType_def]) c hpc
        exact (T.le_iff_eq_or_lt.mp hck).elim (fun h ↦ h ▸ hce)
          (fun hlt_ck ↦ Φ.isTree.tp_eq_empty_of_lt hlt_ck (by rw [hce]; decide))
      have hpar : T.parent τ'.node = some σ.node := by
        obtain ⟨c, hpc, hct⟩ := T.exists_child_le_of_lt hlt_στ'
        rcases T.le_iff_eq_or_lt.mp hct with rfl | hlt_cτ'
        · exact hpc
        · exfalso
          have hc_dir := ancestor_dir_of_isLeader_isUp hcondβ hleadτ' hτ'u hlt_cτ'
          have hc_emp := hσ_empty_below c (T.lt_of_parent hpc)
          rw [hc_dir] at hc_emp; cases hc_emp
      have hτ'ie : τ'.inType = .empty := by
        rw [← ((nonBreakingCond_iff.mp hcondβ) τ' (isLeader_iff.mp hleadτ').1).1]
        exact hσ_empty_below τ'.node hlt_στ'
      have hσo_or : σ.outType = .file ∨ σ.outType = .empty := by
        cases h : σ.outType with
        | dir => exact absurd h hσ_ndir
        | file => exact Or.inl rfl
        | empty => exact Or.inr rfl
      have hτ'o_or : τ'.outType = .file ∨ τ'.outType = .dir := by
        have hup := Command.isUp_iff.mp hτ'u
        rw [hτ'ie] at hup
        cases h : τ'.outType with
        | empty => rw [h] at hup; exact absurd hup (by decide)
        | file => exact Or.inl rfl
        | dir => exact Or.inr rfl
      exact ⟨τ'.node, hpar, hσid, hσo_or, τ', hleadτ', rfl, hτ'ie, hτ'o_or⟩
    · left
      have hσie : σ.inType = .empty := by
        by_contra hne_e
        have hτid : τ.inType = .dir := by
          rw [← ((nonBreakingCond_iff.mp hcondβ) τ hτ).1]
          exact Φ.isTree.tp_eq_dir_of_lt hlt_τσ
            (by rw [((nonBreakingCond_iff.mp hcondα) σ (isLeader_iff.mp hleadσ).1).1]; exact hne_e)
        have hτo_or : τ.outType = .file ∨ τ.outType = .empty := by
          cases h : τ.outType with
          | dir =>
            exact absurd (indep_iff.mpr
              ⟨hne.symm, Or.inr (Or.inl ⟨hlt_τσ, Or.inl ⟨hτid, h⟩⟩)⟩) hnind
          | file => exact Or.inl rfl
          | empty => exact Or.inr rfl
        have hσe := ((nonBreakingCond_iff.mp hcondβ) τ hτ).2.2 ⟨hτid, hτo_or⟩ σ.node hlt_τσ
          (fun hmem ↦ by
            obtain ⟨ω, hω, hωn⟩ := List.mem_map.mp hmem
            exact hdisj σ (isLeader_iff.mp hleadσ).1 ω hω hωn.symm)
        exact hne_e
          (((nonBreakingCond_iff.mp hcondα) σ (isLeader_iff.mp hleadσ).1).1.symm.trans hσe)
      have hσo_or : σ.outType = .file ∨ σ.outType = .dir := by
        cases h : σ.outType with
        | empty =>
          exact absurd (indep_iff.mpr
            ⟨hne.symm, Or.inr (Or.inl ⟨hlt_τσ, Or.inr ⟨hσie, h⟩⟩)⟩) hnind
        | file => exact Or.inl rfl
        | dir => exact Or.inr rfl
      let ancSet : Finset (Command N D F E) :=
        β.toList.toFinset.filter fun ω ↦ T.lt ω.node σ.node
      have hanc_ne : ancSet.Nonempty :=
        ⟨τ, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, hlt_τσ⟩⟩
      let S_nodes : Finset N := ancSet.image Command.node
      obtain ⟨m, hmS, hm_max⟩ := T.exists_maximal_of_finset (s := S_nodes)
        (Finset.image_nonempty.mpr hanc_ne)
      obtain ⟨τ', hτ'a, hτ'n⟩ := Finset.mem_image.mp hmS
      obtain ⟨hτ'_mem_f, hlt_τ'σ⟩ := Finset.mem_filter.mp hτ'a
      have hτ'_mem := List.mem_toFinset.mp hτ'_mem_f
      have hτ'id : τ'.inType = .dir := by
        rw [← ((nonBreakingCond_iff.mp hcondβ) τ' hτ'_mem).1]
        exact ((nonBreakingCond_iff.mp hcondα) σ (isLeader_iff.mp hleadσ).1).2.1
          hleadσ ⟨hσie, hσo_or⟩ τ'.node hlt_τ'σ
      have hτ_ndir : τ.outType ≠ .dir := by
        intro hτod
        have hτid : τ.inType = .dir := by
          rw [← ((nonBreakingCond_iff.mp hcondβ) τ hτ).1]
          exact ((nonBreakingCond_iff.mp hcondα) σ (isLeader_iff.mp hleadσ).1).2.1
            hleadσ ⟨hσie, hσo_or⟩ τ.node hlt_τσ
        exact hnind (indep_iff.mpr ⟨hne.symm, Or.inr (Or.inl ⟨hlt_τσ, Or.inl ⟨hτid, hτod⟩⟩)⟩)
      have hτ'o_or : τ'.outType = .file ∨ τ'.outType = .empty := by
        have hτ'ndir : τ'.outType ≠ .dir := by
          intro hτ'od
          rcases T.comparable_of_le_of_le (T.le_of_lt hlt_τσ) (T.le_of_lt hlt_τ'σ) with hle | hle
          · rcases T.le_iff_eq_or_lt.mp hle with heq | hlt_ττ'
            · exact hτ_ndir (hsimβ.eq_of_mem_of_node_eq hτ hτ'_mem heq ▸ hτ'od)
            · have hnind_τ : ¬ Indep T τ τ' := by
                intro hind
                rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩ | ⟨hlt', _⟩
                · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_ττ')
                · exact hτ_ndir h1
                · rw [hτ'id] at h2; cases h2
                · exact T.lt_asymm hlt_ττ' hlt'
              obtain ⟨hτ_str, hτ'_str, _⟩ := structural_chain_of_not_indep hsimβ hnzβ hτ hτ'_mem
                (fun h ↦ T.lt_irrefl _ (h ▸ hlt_ττ')) hnind_τ
              exact Command.isStructural_iff.mp hτ'_str (hτ'id.trans hτ'od.symm)
          · have heq' : τ.node = τ'.node := by
              rw [hτ'n]
              exact hm_max τ.node (Finset.mem_image.mpr ⟨τ,
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, hlt_τσ⟩, rfl⟩) (hτ'n ▸ hle)
            exact hτ_ndir (hsimβ.eq_of_mem_of_node_eq hτ hτ'_mem heq' ▸ hτ'od)
        cases h : τ'.outType with
        | dir => exact absurd h hτ'ndir
        | file => exact Or.inl rfl
        | empty => exact Or.inr rfl
      have hpar_m : ∃ p, T.parent σ.node = some p := by
        cases hp : T.parent σ.node with
        | none =>
          exact absurd ((T.isRoot_iff_minimal σ.node).mp (T.isRoot_iff.mpr hp) τ'.node
            (T.le_of_lt hlt_τ'σ)) (fun h ↦ T.lt_irrefl _ (h ▸ hlt_τ'σ))
        | some p => exact ⟨p, rfl⟩
      obtain ⟨p, hp⟩ := hpar_m
      have hp_eq : p = τ'.node := by
        by_contra hne_p
        have hlt_τ'p : T.lt τ'.node p :=
          (T.le_iff_eq_or_lt.mp (T.le_parent_of_lt hlt_τ'σ hp)).elim
            (fun h ↦ absurd h.symm hne_p) id
        have hp_not_β : p ∉ β.toList.map Command.node := by
          intro hmem
          obtain ⟨ω, hω, hωn⟩ := List.mem_map.mp hmem
          have hω_in : ω.node ∈ S_nodes := Finset.mem_image.mpr
            ⟨ω, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hω, hωn ▸ T.lt_of_parent hp⟩, rfl⟩
          exact hne_p (hωn.symm.trans
            (hm_max ω.node hω_in (hτ'n ▸ hωn ▸ T.le_of_lt hlt_τ'p) |>.trans hτ'n.symm))
        have hp_emp := ((nonBreakingCond_iff.mp hcondβ) τ' hτ'_mem).2.2
          ⟨hτ'id, hτ'o_or⟩ p hlt_τ'p hp_not_β
        have hp_dir := ((nonBreakingCond_iff.mp hcondα) σ (isLeader_iff.mp hleadσ).1).2.1
          hleadσ ⟨hσie, hσo_or⟩ p (T.lt_of_parent hp)
        rw [hp_dir] at hp_emp; cases hp_emp
      exact ⟨hσie, hσo_or, p, hp, τ', hτ'_mem, hp_eq.symm, hτ'id, hτ'o_or⟩

/-- Theorem ``: two node-disjoint non-breaking simple sequences `α` and `β`
are refluent iff every leader `σ` of `α` either commutes with all of `β` (`SeqIndepCmd T β σ`),
creates a node below a down-command of `β` on its parent, or deletes/replaces a directory above an
up-leader of `β` on a child, and symmetrically for every leader of `β`. -/
theorem refluent_iff_of_disjoint_nodes [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (hdisj : ∀ σ ∈ α.toList, ∀ τ ∈ β.toList, σ.node ≠ τ.node)
    (hnzα : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    (hnzβ : ¬ Wequiv T (↑β : CommandWord N D F E) 0) :
    Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) ↔
      (∀ σ, IsLeader T α σ →
        SeqIndepCmd T β σ ∨
        (σ.inType = .empty ∧ (σ.outType = .file ∨ σ.outType = .dir) ∧
          ∃ p, T.parent σ.node = some p ∧ ∃ τ ∈ β.toList, τ.node = p ∧ τ.inType = .dir ∧
            (τ.outType = .file ∨ τ.outType = .empty)) ∨
        (∃ c, T.parent c = some σ.node ∧ σ.inType = .dir ∧
          (σ.outType = .file ∨ σ.outType = .empty) ∧
          ∃ τ, IsLeader T β τ ∧ τ.node = c ∧ τ.inType = .empty ∧
            (τ.outType = .file ∨ τ.outType = .dir))) ∧
      (∀ τ, IsLeader T β τ →
        SeqIndepCmd T α τ ∨
        (τ.inType = .empty ∧ (τ.outType = .file ∨ τ.outType = .dir) ∧
          ∃ p, T.parent τ.node = some p ∧ ∃ σ ∈ α.toList, σ.node = p ∧ σ.inType = .dir ∧
            (σ.outType = .file ∨ σ.outType = .empty)) ∨
        (∃ c, T.parent c = some τ.node ∧ τ.inType = .dir ∧
          (τ.outType = .file ∨ τ.outType = .empty) ∧
          ∃ σ, IsLeader T α σ ∧ σ.node = c ∧ σ.inType = .empty ∧
            (σ.outType = .file ∨ σ.outType = .dir))) := by
  constructor
  · intro href
    rw [refluent_iff] at href
    obtain ⟨Φ, hevalα, hevalβ⟩ := href
    rw [evalWord_coe] at hevalα hevalβ
    exact ⟨refluentLeaderCond_of_refluent hsimα hsimβ hdisj hevalα hevalβ,
      refluentLeaderCond_of_refluent hsimβ hsimα (fun τ hτ σ hσ ↦ (hdisj σ hσ τ hτ).symm)
        hevalβ hevalα⟩
  · rintro ⟨hcondα, hcondβ⟩
    let Φ := combinedWitnessFs T α β
    have hdisj' : ∀ τ ∈ β.toList, ∀ σ ∈ α.toList, τ.node ≠ σ.node :=
      fun τ hτ σ hσ ↦ (hdisj σ hσ τ hτ).symm
    have hnbα := combinedWitnessFs_nonBreakingCond hsimα hsimβ hdisj hnzα hnzβ hcondα hcondβ
    have hnbβ := combinedWitnessFs_nonBreakingCond hsimβ hsimα hdisj' hnzβ hnzα hcondβ hcondα
    have hevalα : evalSeq T α Φ ≠ none := (nonBreaking_evalSeq_iff hsimα hnzα Φ).mpr hnbα
    have hevalβ' : evalSeq T β (combinedWitnessFs T β α) ≠ none :=
      (nonBreaking_evalSeq_iff hsimβ hnzβ _).mpr hnbβ
    have hevalβ : evalSeq T β Φ ≠ none := (evalSeq_ne_none_iff_of_agree_tp hsimβ _ Φ
      (fun n _ ↦ combinedWitnessFs_tp_symm hsimβ hdisj n)).mp hevalβ'
    rw [refluent_iff]
    exact ⟨Φ, by simpa only [evalWord_coe] using hevalα,
      by simpa only [evalWord_coe] using hevalβ⟩

end RefluentDisjoint

section LemmasAndReduction

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Lemma ``: if `α, β` are refluent simple sequences and `τ₁, τ₂ ∈ β` satisfy
`OrderRel T τ₁ τ₂` and `SeqIndepCmd T α τ₂`, then `SeqIndepCmd T α τ₁`. -/
theorem orderRel_seqIndepCmd_left {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    {τ₁ τ₂ : Command N D F E} (hτ₁ : τ₁ ∈ β.toList) (_hτ₂ : τ₂ ∈ β.toList)
    (hord : OrderRel T τ₁ τ₂) (hind : SeqIndepCmd T α τ₂) :
    SeqIndepCmd T α τ₁ := by
  rw [refluent_iff] at href
  obtain ⟨Φ, hevalα, hevalβ⟩ := href
  rw [evalWord_coe] at hevalα hevalβ
  have hnzα := not_wequiv_zero_of_evalSeq_ne_none hevalα
  have hnzβ := not_wequiv_zero_of_evalSeq_ne_none hevalβ
  have hcondα := (nonBreaking_evalSeq_iff hsimα hnzα Φ).mp hevalα
  have hcondβ := (nonBreaking_evalSeq_iff hsimβ hnzβ Φ).mp hevalβ
  rw [seqIndepCmd_iff] at hind ⊢
  intro σ hσ
  have hind₂ : Indep T σ τ₂ := hind σ hσ
  rcases orderRel_iff.mp hord with
    ⟨hp, hτ₁i, _, hτ₂i, hτ₂o⟩ | ⟨hp, hτ₁i, _, hτ₂i, hτ₂o⟩
  · have hne₁ : σ.node ≠ τ₁.node := by
      intro heq
      have hσ_in : σ.inType = τ₁.inType := by
        rw [← ((nonBreakingCond_iff.mp hcondα) σ hσ).1, heq,
          ((nonBreakingCond_iff.mp hcondβ) τ₁ hτ₁).1]
      have hlt : T.lt τ₂.node σ.node := heq ▸ T.lt_of_parent hp
      rcases (indep_iff.mp hind₂).2 with hinc | ⟨hlt', _⟩ | ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩
      · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt)
      · exact T.lt_asymm hlt hlt'
      · rcases hτ₂o with h | h <;> rw [h] at h1 <;> cases h1
      · rw [← hσ_in, h2] at hτ₁i; rcases hτ₁i with h | h <;> cases h
    rcases (indep_iff.mp hind₂).2 with
      hinc | ⟨hlt, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨hlt, ⟨_, h2⟩ | ⟨h1, h2⟩⟩
    · refine indep_iff.mpr ⟨hne₁, Or.inl ?_⟩
      rw [T.indepNodes_iff] at hinc ⊢
      refine ⟨fun h ↦ ?_, fun h ↦ hinc.2 (T.le_trans (T.le_of_parent hp) h)⟩
      exact (T.comparable_of_le_of_le h (T.le_of_parent hp)).elim hinc.1 hinc.2
    · exact indep_iff.mpr
        ⟨hne₁, Or.inr (Or.inl ⟨T.lt_trans hlt (T.lt_of_parent hp), Or.inl ⟨h1, h2⟩⟩)⟩
    · rw [hτ₂i] at h1; cases h1
    · rcases hτ₂o with h | h <;> rw [h] at h2 <;> cases h2
    · rcases indepNodes_or_lt_or_lt' T hne₁ with hinc | hlt' | hlt'
      · exact indep_iff.mpr ⟨hne₁, Or.inl hinc⟩
      · exact absurd (T.lt_of_lt_of_le hlt (T.le_parent_of_lt hlt' hp)) (T.lt_irrefl _)
      · exact indep_iff.mpr ⟨hne₁, Or.inr (Or.inr ⟨hlt', Or.inr ⟨h1, h2⟩⟩)⟩
  · have h_no_node : ∀ ω ∈ α.toList, ω.node ≠ τ₁.node := by
      intro ω hω heq
      have hω_in : ω.inType = τ₁.inType := by
        rw [← ((nonBreakingCond_iff.mp hcondα) ω hω).1, heq,
          ((nonBreakingCond_iff.mp hcondβ) τ₁ hτ₁).1]
      have hlt : T.lt ω.node τ₂.node := heq ▸ T.lt_of_parent hp
      rcases (indep_iff.mp (hind ω hω)).2 with hinc | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨hlt', _⟩
      · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
      · rw [← hω_in, h1] at hτ₁i; rcases hτ₁i with h | h <;> cases h
      · rcases hτ₂o with h | h <;> rw [h] at h2 <;> cases h2
      · exact T.lt_asymm hlt hlt'
    have hne₁ := h_no_node σ hσ
    rcases indepNodes_or_lt_or_lt' T hne₁ with hinc | hlt_στ₁ | hlt_τ₁σ
    · exact indep_iff.mpr ⟨hne₁, Or.inl hinc⟩
    · have hlt_στ₂ : T.lt σ.node τ₂.node := T.lt_trans hlt_στ₁ (T.lt_of_parent hp)
      rcases (indep_iff.mp hind₂).2 with hinc | ⟨_, ⟨h1, h2⟩ | ⟨_, h2⟩⟩ | ⟨hlt', _⟩
      · exact absurd (T.le_of_lt hlt_στ₂) (T.indepNodes_iff.mp hinc).1
      · exact indep_iff.mpr ⟨hne₁, Or.inr (Or.inl ⟨hlt_στ₁, Or.inl ⟨h1, h2⟩⟩)⟩
      · rcases hτ₂o with h | h <;> rw [h] at h2 <;> cases h2
      · exact absurd hlt' (T.lt_asymm hlt_στ₂)
    · have hτ₁_ndir : (Φ τ₁.node).tp ≠ .dir := by
        rw [((nonBreakingCond_iff.mp hcondβ) τ₁ hτ₁).1]
        rcases hτ₁i with h | h <;> rw [h] <;> decide
      have hσie : σ.inType = .empty := by
        rw [← ((nonBreakingCond_iff.mp hcondα) σ hσ).1]
        exact Φ.isTree.tp_eq_empty_of_lt hlt_τ₁σ hτ₁_ndir
      cases hσo : σ.outType with
      | empty => exact indep_iff.mpr ⟨hne₁, Or.inr (Or.inr ⟨hlt_τ₁σ, Or.inr ⟨hσie, hσo⟩⟩)⟩
      | file | dir =>
        exfalso
        have hσ_up : σ.IsUp := by rw [Command.isUp_iff, hσie, hσo]; decide
        obtain ⟨σ₀, hleadσ₀, hσ₀u, hσ₀le, hrel⟩ := isUp_leader_chain hσ hσ_up
        rcases T.comparable_of_le_of_le (T.le_of_lt hlt_τ₁σ) hσ₀le with hle | hle
        · rcases T.le_iff_eq_or_lt.mp hle with h | hlt'
          · exact h_no_node σ₀ (isLeader_iff.mp hleadσ₀).1 h.symm
          · exact hτ₁_ndir (ancestor_dir_of_isLeader_isUp hcondα hleadσ₀ hσ₀u hlt')
        · rcases hrel with rfl | htr
          · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_τ₁σ hle)
          · rcases T.le_iff_eq_or_lt.mp hle with h | hlt'
            · exact h_no_node σ₀ (isLeader_iff.mp hleadσ₀).1 h
            · obtain ⟨_, _, hmid, _⟩ := structural_chain_of_not_indep hsimα hnzα
                (isLeader_iff.mp hleadσ₀).1 hσ
                (transGen_orderRel_prop htr).1 (transGen_orderRel_prop htr).2.2.2.2.1
              obtain ⟨ω, hω, hωn, _⟩ := hmid τ₁.node (Or.inl ⟨hlt', hlt_τ₁σ⟩)
              exact h_no_node ω hω hωn

end LemmasAndReduction

end

end Papers.arxiv_2110_06313
