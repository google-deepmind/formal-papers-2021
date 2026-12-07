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
public import Mathlib.Data.List.Chain

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic

/-!
# Simple Sequences, Ordering, Leaders, and Permutation Equivalence

This module formalizes the first part of Section 5 (``) of *Algebra of
Data Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms, covering:
1. **Simple sequences, ordering, and leaders**: node-duplicate-free sequences `Simple`, the
   `≪`-honoring condition `HonorsOrder`, and `≪`-minimal commands `IsLeader`.
2. **Leader commutation and order-violation breaking (Lemma ``)**: moving a leader
   to the front of a non-breaking simple sequence (`wequiv_cons_of_isLeader`), breaking simple
   sequences that violate `≪` (`wequiv_zero_of_not_honorsOrder`), and equivalence of `≪`-honoring
   permutations (`wequiv_of_perm_of_honorsOrder`).

## Main declarations

* `Simple`, `HonorsOrder`, `IsLeader`, `Command.IsTransient.isLeader_of_mem`,
  `exists_isLeader_of_ne_one`, `freeMonoid_eq_of_toList_eq`.
* `wequiv_cons_of_isLeader`, `wequiv_zero_of_not_honorsOrder`, `wequiv_of_perm_of_honorsOrder`.

## Source correspondence

* Section 5 definitions (`simple`, `honors`, `leader`): `Simple`, `HonorsOrder`, `IsLeader`.
* Lemma ``: `wequiv_cons_of_isLeader`, `wequiv_zero_of_not_honorsOrder`,
  `wequiv_of_perm_of_honorsOrder`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section SimpleAndLeaders

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Command word coercion `(α : CommandWord N D F E)` for a command sequence `α`. -/
abbrev wordOf (α : CommandSeq N D F E) : CommandWord N D F E :=
  (α : CommandWord N D F E)

/-- Command word obtained from a command list `l` via `FreeMonoid.ofList l`. -/
abbrev listW (l : List (Command N D F E)) : CommandWord N D F E :=
  ((FreeMonoid.ofList l : CommandSeq N D F E) : CommandWord N D F E)

/-- Two command sequences `α, β` are equal whenever their underlying command lists agree. -/
theorem freeMonoid_eq_of_toList_eq {α β : CommandSeq N D F E}
    (h : α.toList = β.toList) : α = β := by
  rw [← FreeMonoid.ofList_toList α, ← FreeMonoid.ofList_toList β, h]

theorem list_split_last {α : Type*} {l : List α} {x : α}
    (h : l.getLast? = some x) : ∃ l_pre, l = l_pre ++ [x] := by
  cases l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l_pre a =>
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.some.injEq] at h
    subst h; exact ⟨l_pre, rfl⟩

/-- A command sequence `α` is simple if it contains at most one command on each node. -/
def Simple (α : CommandSeq N D F E) : Prop :=
  (α.toList.map Command.node).Nodup

theorem simple_def (α : CommandSeq N D F E) :
    Simple α = (α.toList.map Command.node).Nodup := by
  unfold Simple; rfl

@[simp]
theorem simple_iff {α : CommandSeq N D F E} :
    Simple α ↔ (α.toList.map Command.node).Nodup := by
  unfold Simple; rfl

theorem simple_ofList_iff {l : List (Command N D F E)} :
    Simple (FreeMonoid.ofList l) ↔ (l.map Command.node).Nodup := by
  simp

theorem Simple.one : Simple (1 : CommandSeq N D F E) := by simp

theorem Simple.of (σ : Command N D F E) : Simple (FreeMonoid.of σ) := by simp

theorem Simple.of_mul {σ : Command N D F E} {α : CommandSeq N D F E} :
    Simple (FreeMonoid.of σ * α) ↔ (∀ τ ∈ α.toList, τ.node ≠ σ.node) ∧ Simple α := by
  simp only [simple_iff, FreeMonoid.toList_of_mul, List.map_cons, List.nodup_cons, List.mem_map,
    not_exists, not_and]

theorem Simple.mul_of {α : CommandSeq N D F E} {σ : Command N D F E} :
    Simple (α * FreeMonoid.of σ) ↔ Simple α ∧ (∀ τ ∈ α.toList, τ.node ≠ σ.node) := by
  simp only [simple_iff, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.map_append,
    List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons, List.nodup_nil,
    List.not_mem_nil, not_false_eq_true, and_self, true_and, List.mem_map, List.mem_singleton,
    forall_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem Simple.sublist {α β : CommandSeq N D F E}
    (hsub : α.toList.Sublist β.toList) (hβ : Simple β) : Simple α :=
  (hsub.map Command.node).nodup hβ

theorem Simple.perm {α β : CommandSeq N D F E}
    (hperm : α.toList.Perm β.toList) (hα : Simple α) : Simple β :=
  (hperm.map Command.node).nodup_iff.mp hα

theorem Simple.nodup_commands {α : CommandSeq N D F E} (hα : Simple α) : α.toList.Nodup :=
  List.Nodup.of_map Command.node hα

theorem Simple.eq_of_mem_of_node_eq {α : CommandSeq N D F E} (hα : Simple α)
    {σ τ : Command N D F E} (hσ : σ ∈ α.toList) (hτ : τ ∈ α.toList)
    (hnode : σ.node = τ.node) : σ = τ :=
  (List.nodup_map_iff_inj_on hα.nodup_commands).mp hα σ hσ τ hτ hnode

theorem Simple.of_append_left {l₁ l₂ : List (Command N D F E)}
    (h : Simple (FreeMonoid.ofList (l₁ ++ l₂))) : Simple (FreeMonoid.ofList l₁) :=
  Simple.sublist (by simp) h

theorem Simple.of_append_right {l₁ l₂ : List (Command N D F E)}
    (h : Simple (FreeMonoid.ofList (l₁ ++ l₂))) : Simple (FreeMonoid.ofList l₂) :=
  Simple.sublist (by simp) h

theorem Simple.disjoint_nodes_of_append {l₁ l₂ : List (Command N D F E)}
    (h : Simple (FreeMonoid.ofList (l₁ ++ l₂))) {σ τ : Command N D F E}
    (hσ : σ ∈ l₁) (hτ : τ ∈ l₂) : σ.node ≠ τ.node := by
  rw [simple_ofList_iff, List.map_append, List.nodup_append] at h
  exact h.2.2 σ.node (List.mem_map_of_mem hσ) τ.node (List.mem_map_of_mem hτ)

theorem Simple.of_erase_middle {l₁ l₂ : List (Command N D F E)} {σ : Command N D F E}
    (h : Simple (FreeMonoid.ofList (l₁ ++ σ :: l₂))) :
    Simple (FreeMonoid.ofList (l₁ ++ l₂)) :=
  Simple.sublist (by simp) h

/-- A sequence `α` honors `≪` (`OrderRel`) when no command `τ` is preceded by a command `σ`
with `τ ≪ σ`. For simple sequences, this is equivalent to `σ ≪ τ` implying `σ` precedes `τ`. -/
def HonorsOrder (T : NodeStructure N) (α : CommandSeq N D F E) : Prop :=
  α.toList.Pairwise (fun σ τ ↦ ¬ OrderRel T τ σ)

theorem honorsOrder_def (T : NodeStructure N) (α : CommandSeq N D F E) :
    HonorsOrder T α = α.toList.Pairwise (fun σ τ ↦ ¬ OrderRel T τ σ) := by
  unfold HonorsOrder; rfl

@[simp]
theorem honorsOrder_iff {T : NodeStructure N} {α : CommandSeq N D F E} :
    HonorsOrder T α ↔ α.toList.Pairwise (fun σ τ ↦ ¬ OrderRel T τ σ) := by
  unfold HonorsOrder; rfl

theorem honorsOrder_ofList_iff {T : NodeStructure N} {l : List (Command N D F E)} :
    HonorsOrder T (FreeMonoid.ofList l) ↔ l.Pairwise (fun σ τ ↦ ¬ OrderRel T τ σ) := by
  simp

theorem HonorsOrder.one (T : NodeStructure N) : HonorsOrder T (1 : CommandSeq N D F E) := by simp

theorem HonorsOrder.of (T : NodeStructure N) (σ : Command N D F E) :
    HonorsOrder T (FreeMonoid.of σ) := by simp

theorem HonorsOrder.sublist {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsub : α.toList.Sublist β.toList) (hβ : HonorsOrder T β) : HonorsOrder T α :=
  List.Pairwise.sublist hsub hβ

theorem list_split_two_of_mem {α : Type*} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ l₁ l₂ l₃, l = l₁ ++ a :: l₂ ++ b :: l₃) ∨
      (∃ l₁ l₂ l₃, l = l₁ ++ b :: l₂ ++ a :: l₃) := by
  obtain ⟨l₁, r, rfl⟩ := List.append_of_mem ha
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with hb₁ | rfl | hbr
  · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hb₁
    exact Or.inr ⟨l₂, l₃, r, by simp⟩
  · exact absurd rfl hne
  · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hbr
    exact Or.inl ⟨l₁, l₂, l₃, by simp⟩

theorem HonorsOrder.precedes_of_orderRel {T : NodeStructure N} {α : CommandSeq N D F E}
    (hhon : HonorsOrder T α) {σ τ : Command N D F E}
    (hσ : σ ∈ α.toList) (hτ : τ ∈ α.toList) (hord : OrderRel T σ τ) :
    ∃ l₁ l₂ l₃, α.toList = l₁ ++ σ :: l₂ ++ τ :: l₃ := by
  have hne : σ ≠ τ := fun h ↦ hord.ne_node (congrArg Command.node h)
  rcases list_split_two_of_mem hσ hτ hne with h1 | ⟨l₁, l₂, l₃, heq⟩
  · exact h1
  · rw [honorsOrder_iff, heq, List.pairwise_append] at hhon
    exact absurd hord (hhon.2.2 τ (by simp) σ (by simp))

theorem honorsOrder_iff_precedes_of_simple {T : NodeStructure N} {α : CommandSeq N D F E}
    (hα : Simple α) :
    HonorsOrder T α ↔
      ∀ ⦃σ τ⦄, σ ∈ α.toList → τ ∈ α.toList → OrderRel T σ τ →
        ∃ l₁ l₂ l₃, α.toList = l₁ ++ σ :: l₂ ++ τ :: l₃ := by
  refine ⟨fun hhon _ _ hσ hτ hord ↦ hhon.precedes_of_orderRel hσ hτ hord, fun hprec ↦ ?_⟩
  rw [honorsOrder_iff]
  suffices h : ∀ l : List (Command N D F E), l.Nodup →
      (∀ ⦃σ τ⦄, σ ∈ l → τ ∈ l → OrderRel T σ τ →
        ∃ l₁ l₂ l₃, l = l₁ ++ σ :: l₂ ++ τ :: l₃) →
      l.Pairwise (fun σ τ ↦ ¬ OrderRel T τ σ) from h α.toList hα.nodup_commands hprec
  intro l
  induction l with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons x xs ih =>
    intro hl hpl
    rw [List.nodup_cons] at hl
    rw [List.pairwise_cons]
    refine ⟨fun y hy hord ↦ ?_, ih hl.2 fun a b ha hb hor ↦ ?_⟩
    · obtain ⟨l₁, l₂, l₃, heq⟩ :=
        hpl (List.mem_cons_of_mem x hy) (List.mem_cons_self ..) hord
      cases l₁ with
      | nil =>
        simp only [List.nil_append] at heq
        exact hl.1 ((List.cons.inj heq).1 ▸ hy)
      | cons z zs =>
        simp only [List.cons_append] at heq
        have hxmem : x ∈ zs ++ y :: l₂ ++ x :: l₃ := by simp
        rw [← (List.cons.inj heq).2] at hxmem
        exact hl.1 hxmem
    · obtain ⟨l₁, l₂, l₃, heq⟩ :=
        hpl (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb) hor
      cases l₁ with
      | nil =>
        simp only [List.nil_append] at heq
        exact absurd ((List.cons.inj heq).1 ▸ ha) hl.1
      | cons z zs =>
        simp only [List.cons_append] at heq
        exact ⟨zs, l₂, l₃, (List.cons.inj heq).2⟩

private theorem pairwise_swap_adj {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} {a b : α}
    (hpw : (l₁ ++ a :: b :: l₂).Pairwise R) (hr : R b a) :
    (l₁ ++ b :: a :: l₂).Pairwise R := by
  rw [List.pairwise_append] at hpw ⊢
  rcases hpw with ⟨h1, hmid, hcross⟩
  rw [List.pairwise_cons] at hmid ⊢
  rcases hmid with ⟨hab_l2, hb_l2⟩
  rw [List.pairwise_cons] at hb_l2
  refine ⟨h1, ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ hab_l2 x
    (List.mem_cons_of_mem b hx), hb_l2.2⟩⟩, fun x hx y hy ↦ hcross x hx y ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hy'
    · exact hr
    · exact hb_l2.1 y hy'
  · simp only [List.mem_cons] at hy ⊢; tauto

/-- A command `σ ∈ α` is a leader in `α` if it is `≪`-minimal among commands of `α`. -/
def IsLeader (T : NodeStructure N) (α : CommandSeq N D F E)
    (σ : Command N D F E) : Prop :=
  σ ∈ α.toList ∧ ∀ τ ∈ α.toList, ¬ OrderRel T τ σ

theorem isLeader_def (T : NodeStructure N) (α : CommandSeq N D F E)
    (σ : Command N D F E) :
    IsLeader T α σ = (σ ∈ α.toList ∧ ∀ τ ∈ α.toList, ¬ OrderRel T τ σ) := by
  unfold IsLeader; rfl

@[simp]
theorem isLeader_iff {T : NodeStructure N} {α : CommandSeq N D F E}
    {σ : Command N D F E} :
    IsLeader T α σ ↔ σ ∈ α.toList ∧ ∀ τ ∈ α.toList, ¬ OrderRel T τ σ := by
  unfold IsLeader; rfl

theorem Command.IsTransient.isLeader_of_mem {T : NodeStructure N}
    {α : CommandSeq N D F E} {σ : Command N D F E}
    (htr : σ.IsTransient) (hmem : σ ∈ α.toList) : IsLeader T α σ :=
  ⟨hmem, fun _ _ hord ↦
    Command.isStructural_iff.mp hord.isStructural_right (Command.isTransient_iff.mp htr)⟩

private theorem transGen_of_isChain_cons {α : Type*} {r : α → α → Prop} {a b : α}
    {l : List α} (hchain : (a :: l).IsChain r) (hne : l ≠ [])
    (hlast : (a :: l).getLast (List.cons_ne_nil _ _) = b) :
    Relation.TransGen r a b := by
  cases l with
  | nil => exact absurd rfl hne
  | cons c l' =>
    rw [List.isChain_cons_cons] at hchain
    exact Relation.TransGen.head' hchain.1 <|
      List.relationReflTransGen_of_exists_isChain_cons l' hchain.2
        (by simpa [List.getLast_cons_cons] using hlast)

private theorem nodup_of_isChain_orderRel {T : NodeStructure N}
    {l : List (Command N D F E)} (hchain : l.IsChain (OrderRel T)) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ ?_, ih hchain.tail⟩
    obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem ha
    have hsplit : ((a :: r₁) ++ a :: r₂).IsChain (OrderRel T) := by simpa using hchain
    have hpref : (a :: r₁ ++ [a]).IsChain (OrderRel T) := by
      simpa using (List.isChain_split.mp hsplit).1
    exact OrderRel.no_cycle a (transGen_of_isChain_cons hpref (by simp) (by simp))

private theorem exists_leader_of_finite_subset {T : NodeStructure N}
    (l : List (Command N D F E)) (hl : l ≠ []) :
    ∃ σ ∈ l, ∀ τ ∈ l, ¬ OrderRel T τ σ := by
  classical
  have hex : ∀ (k : ℕ) (σ : Command N D F E), σ ∈ l →
      (∃ τ ∈ l, ∀ ρ ∈ l, ¬ OrderRel T ρ τ) ∨
        ∃ c : List (Command N D F E), c ≠ [] ∧ c.length = k + 2 ∧
          (∀ x ∈ c, x ∈ l) ∧ c.IsChain (OrderRel T) := by
    intro k
    induction k with
    | zero =>
      intro σ hσ
      by_cases hmin : ∀ ρ ∈ l, ¬ OrderRel T ρ σ
      · exact Or.inl ⟨σ, hσ, hmin⟩
      · push Not at hmin
        obtain ⟨ρ, hρ, hord⟩ := hmin
        refine Or.inr ⟨[ρ, σ], by simp, rfl, fun x hx ↦ ?_,
          List.isChain_cons_cons.mpr ⟨hord, List.isChain_singleton σ⟩⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hρ
        · exact hσ
    | succ k ih =>
      intro σ hσ
      rcases ih σ hσ with hlead | ⟨c, hcne, hlen, hmem, hchain⟩
      · exact Or.inl hlead
      · cases c with
        | nil => exact absurd rfl hcne
        | cons a c' =>
          by_cases hmin : ∀ ρ ∈ l, ¬ OrderRel T ρ a
          · exact Or.inl ⟨a, hmem a (by simp), hmin⟩
          · push Not at hmin
            obtain ⟨ρ, hρ, hord⟩ := hmin
            refine Or.inr ⟨ρ :: a :: c', by simp, by simp [hlen], fun x hx ↦ ?_,
              List.isChain_cons_cons.mpr ⟨hord, hchain⟩⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hρ
            · exact hmem x hx'
  cases h : l with
  | nil => exact absurd h hl
  | cons σ₀ rest =>
    have hex' : (∃ τ ∈ σ₀ :: rest, ∀ ρ ∈ σ₀ :: rest, ¬ OrderRel T ρ τ) ∨
        ∃ c : List (Command N D F E), c ≠ [] ∧ c.length = (σ₀ :: rest).length + 2 ∧
          (∀ x ∈ c, x ∈ σ₀ :: rest) ∧ c.IsChain (OrderRel T) := by
      simpa [h] using hex l.length σ₀ (by simp [h])
    rcases hex' with hlead | ⟨c, _, hlen, hmem, hchain⟩
    · exact hlead
    · exfalso
      have hcard := Finset.card_le_card (s := c.toFinset) (t := (σ₀ :: rest).toFinset) fun x hx ↦
        List.mem_toFinset.mpr (hmem x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup (nodup_of_isChain_orderRel hchain), hlen] at hcard
      have hle := List.toFinset_card_le (σ₀ :: rest)
      omega

theorem exists_isLeader_of_ne_one {T : NodeStructure N} {α : CommandSeq N D F E}
    (hne : α ≠ 1) : ∃ σ, IsLeader T α σ := by
  have hlist_ne : α.toList ≠ [] := fun h ↦
    hne (freeMonoid_eq_of_toList_eq (by simpa using h))
  obtain ⟨σ, hmem, hmin⟩ := exists_leader_of_finite_subset (T := T) α.toList hlist_ne
  exact ⟨σ, hmem, hmin⟩

end SimpleAndLeaders

section Lemma7

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

theorem listW_append (l₁ l₂ : List (Command N D F E)) :
    listW (l₁ ++ l₂) = listW l₁ * listW l₂ := by
  rw [listW, FreeMonoid.ofList_append, WithZero.coe_mul]

theorem wequiv_ofList_congr_mid {T : NodeStructure N}
    (pre mid₁ mid₂ post : List (Command N D F E))
    (h : Wequiv T (listW mid₁) (listW mid₂)) :
    Wequiv T (listW (pre ++ mid₁ ++ post)) (listW (pre ++ mid₂ ++ post)) := by
  rw [listW_append, listW_append, listW_append, listW_append]
  exact ((Wequiv.refl T _).mul_congr h).mul_congr (Wequiv.refl T _)

theorem wequiv_zero_of_subword {T : NodeStructure N}
    (pre mid post : List (Command N D F E))
    (h : Wequiv T (listW mid) 0) :
    Wequiv T (listW (pre ++ mid ++ post)) 0 := by
  rw [listW_append, listW_append]
  simpa using ((Wequiv.refl T (listW pre)).mul_congr h).mul_congr (Wequiv.refl T (listW post))

theorem wxle_ofList_congr_mid {T : NodeStructure N}
    (pre mid₁ mid₂ post : List (Command N D F E))
    (h : Wxle T (listW mid₁) (listW mid₂)) :
    Wxle T (listW (pre ++ mid₁ ++ post)) (listW (pre ++ mid₂ ++ post)) := by
  rw [listW_append, listW_append, listW_append, listW_append]
  exact ((Wxle.refl T _).mul_congr h).mul_congr (Wxle.refl T _)

private theorem listW_pair_eq_pairW (σ τ : Command N D F E) :
    listW [σ, τ] = pairW σ τ := rfl

private theorem listW_singleton_eq_singleW (σ : Command N D F E) :
    listW [σ] = singleW σ := rfl

private theorem wequiv_swap_of_not_orderRel {T : NodeStructure N}
    {σ τ : Command N D F E} (hne : σ.node ≠ τ.node)
    (h1 : ¬ OrderRel T σ τ) (h2 : ¬ OrderRel T τ σ) :
    Wequiv T (pairW σ τ) (pairW τ σ) := by
  by_cases hind : Indep T σ τ
  · exact Wequiv.swap hind
  · exact (Wequiv.break_diff hne h1 hind).trans
      (Wequiv.break_diff hne.symm h2 (fun h ↦ hind h.symm)).symm

theorem transGen_orderRel_dir {T : NodeStructure N}
    {σ τ : Command N D F E} (h : Relation.TransGen (OrderRel T) σ τ) :
    (σ.IsDown ∧ τ.IsDown ∧ T.lt τ.node σ.node) ∨
      (σ.IsUp ∧ τ.IsUp ∧ T.lt σ.node τ.node) := by
  induction h with
  | single h1 =>
    rcases h1.same_direction with ⟨hd1, hd2, hp⟩ | ⟨hu1, hu2, hp⟩
    · exact Or.inl ⟨hd1, hd2, T.lt_of_parent hp⟩
    · exact Or.inr ⟨hu1, hu2, T.lt_of_parent hp⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hd1, hdb, hlt1⟩ | ⟨hu1, hub, hlt1⟩
    · rcases hbc.same_direction with ⟨_, hdc, hp⟩ | ⟨hub', _, _⟩
      · exact Or.inl ⟨hd1, hdc, T.lt_trans (T.lt_of_parent hp) hlt1⟩
      · exact absurd ⟨hub', hdb⟩ (Command.not_isUp_and_isDown b)
    · rcases hbc.same_direction with ⟨hdb', _, _⟩ | ⟨_, huc, hp⟩
      · exact absurd ⟨hub, hdb'⟩ (Command.not_isUp_and_isDown b)
      · exact Or.inr ⟨hu1, huc, T.lt_trans hlt1 (T.lt_of_parent hp)⟩

theorem transGen_orderRel_prop {T : NodeStructure N}
    {σ τ : Command N D F E} (h : Relation.TransGen (OrderRel T) σ τ) :
    σ.node ≠ τ.node ∧ σ.IsStructural ∧ τ.IsStructural ∧
      (T.lt τ.node σ.node ∨ T.lt σ.node τ.node) ∧ ¬ Indep T σ τ ∧ ¬ OrderRel T τ σ := by
  obtain ⟨x, hσx, _⟩ := Relation.TransGen.head'_iff.mp h
  obtain ⟨y, _, hyτ⟩ := Relation.TransGen.tail'_iff.mp h
  have hσs := hσx.isStructural_left
  have hτs := hyτ.isStructural_right
  have hdir := transGen_orderRel_dir h
  have hlt_or : T.lt τ.node σ.node ∨ T.lt σ.node τ.node :=
    hdir.elim (fun z ↦ Or.inl z.2.2) (fun z ↦ Or.inr z.2.2)
  have hne : σ.node ≠ τ.node :=
    hlt_or.elim (fun hlt heq ↦ T.lt_irrefl _ (heq ▸ hlt))
      (fun hlt heq ↦ T.lt_irrefl _ (heq ▸ hlt))
  have hnind : ¬ Indep T σ τ := by
    intro hind
    rcases (indep_iff.mp hind).2 with
      hinc | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hlt_or.elim (fun hlt ↦ (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt))
        (fun hlt ↦ (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt))
    · exact Command.isStructural_iff.mp hσs (h1.trans h2.symm)
    · exact Command.isStructural_iff.mp hτs (h1.trans h2.symm)
    · exact Command.isStructural_iff.mp hτs (h1.trans h2.symm)
    · exact Command.isStructural_iff.mp hσs (h1.trans h2.symm)
  exact ⟨hne, hσs, hτs, hlt_or, hnind, fun hτσ ↦ OrderRel.no_cycle σ (h.tail hτσ)⟩

private theorem wequiv_cons_of_comm_left {T : NodeStructure N}
    (σ : Command N D F E) (P : List (Command N D F E) → Prop)
    (hswapP : ∀ {l₁ l₂ τ}, P (l₁ ++ τ :: σ :: l₂) → P (l₁ ++ σ :: τ :: l₂))
    (hcomm : ∀ {l₁ l₂ τ}, P (l₁ ++ τ :: σ :: l₂) → Wequiv T (pairW τ σ) (pairW σ τ)) :
    ∀ (l₁ l₂ : List (Command N D F E)),
      P (l₁ ++ σ :: l₂) → Wequiv T (listW (l₁ ++ σ :: l₂)) (listW (σ :: l₁ ++ l₂)) := by
  intro l₁
  induction l₁ using List.reverseRecOn with
  | nil => intro l₂ _; exact Wequiv.refl T _
  | append_singleton l₁' τ ih =>
    intro l₂ hP
    have hP1 : P (l₁' ++ τ :: σ :: l₂) := by simpa [List.append_assoc] using hP
    have hswap : Wequiv T (listW ((l₁' ++ [τ]) ++ σ :: l₂))
        (listW (l₁' ++ σ :: (τ :: l₂))) := by
      have heq₁ : (l₁' ++ [τ]) ++ σ :: l₂ = l₁' ++ [τ, σ] ++ l₂ := by simp
      have heq₂ : l₁' ++ σ :: (τ :: l₂) = l₁' ++ [σ, τ] ++ l₂ := by simp
      rw [heq₁, heq₂]
      exact wequiv_ofList_congr_mid l₁' [τ, σ] [σ, τ] l₂ (hcomm hP1)
    have hrec := ih (τ :: l₂) (hswapP hP1)
    have hcomb := hswap.trans hrec
    simpa [List.append_assoc] using hcomb

/-- Lemma `` (a): in a non-breaking simple sequence, any leader can be commuted to
the front up to `≡ʷ`. -/
theorem wequiv_cons_of_isLeader {T : NodeStructure N}
    {l₁ l₂ : List (Command N D F E)} {σ : Command N D F E}
    (hsim : Simple (FreeMonoid.ofList (l₁ ++ σ :: l₂)))
    (hlead : IsLeader T (FreeMonoid.ofList (l₁ ++ σ :: l₂)) σ)
    (hnz : ¬ Wequiv T (↑(FreeMonoid.ofList (l₁ ++ σ :: l₂)) : CommandWord N D F E) 0) :
    Wequiv T (↑(FreeMonoid.ofList (l₁ ++ σ :: l₂)) : CommandWord N D F E)
      (↑(FreeMonoid.ofList (σ :: l₁ ++ l₂)) : CommandWord N D F E) := by
  let P (l : List (Command N D F E)) : Prop :=
    Simple (FreeMonoid.ofList l) ∧ IsLeader T (FreeMonoid.ofList l) σ ∧ ¬ Wequiv T (listW l) 0
  have hcomm : ∀ {a b τ}, P (a ++ τ :: σ :: b) → Wequiv T (pairW τ σ) (pairW σ τ) := by
    intro a b τ ⟨hs, hl, hz⟩
    have hs' : Simple (FreeMonoid.ofList ((a ++ [τ]) ++ (σ :: b))) := by
      simpa [List.append_assoc] using hs
    have hne : τ.node ≠ σ.node :=
      Simple.disjoint_nodes_of_append hs' (by simp) (List.mem_cons_self ..)
    have hnot : ¬ OrderRel T τ σ := (isLeader_iff.mp hl).2 τ (by simp)
    by_cases hind : Indep T τ σ
    · exact Wequiv.swap hind
    · have h0 := wequiv_zero_of_subword a [τ, σ] b (Wequiv.break_diff hne hnot hind)
      have heq : a ++ [τ, σ] ++ b = a ++ τ :: σ :: b := by simp
      rw [heq] at h0; exact absurd h0 hz
  refine wequiv_cons_of_comm_left σ P (fun {a b τ} hP ↦ ?_) hcomm l₁ l₂ ⟨hsim, hlead, hnz⟩
  have hperm : (a ++ τ :: σ :: b).Perm (a ++ σ :: τ :: b) :=
    List.Perm.append_left a (List.Perm.append_right b (List.Perm.swap σ τ []))
  refine ⟨hP.1.perm (by simpa using hperm), ?_, fun h0 ↦ hP.2.2 ?_⟩
  · dsimp only [P] at hP ⊢
    rw [isLeader_iff] at hP ⊢
    exact ⟨hperm.mem_iff.mp hP.2.1.1, fun x hx ↦ hP.2.1.2 x (by simpa using hperm.mem_iff.mpr hx)⟩
  · have hswap := wequiv_ofList_congr_mid a [τ, σ] [σ, τ] b (hcomm hP)
    have heq₁ : a ++ [τ, σ] ++ b = a ++ τ :: σ :: b := by simp
    have heq₂ : a ++ [σ, τ] ++ b = a ++ σ :: τ :: b := by simp
    rw [heq₁, heq₂] at hswap
    exact hswap.trans h0

private theorem wequiv_zero_of_transGen_ends {T : NodeStructure N} :
    ∀ (n : ℕ) (mid : List (Command N D F E)) (τ σ : Command N D F E),
      mid.length = n →
      Simple (FreeMonoid.ofList (τ :: mid ++ [σ])) →
      Relation.TransGen (OrderRel T) σ τ →
      Wequiv T (listW (τ :: mid ++ [σ])) 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mid τ σ hlen hsim htr
    cases mid using List.reverseRecOn with
    | nil =>
      obtain ⟨hne, _, _, _, hnind, hnord⟩ := transGen_orderRel_prop htr
      exact Wequiv.break_diff hne.symm hnord (fun h ↦ hnind h.symm)
    | append_singleton mid' σ₁ =>
      have heq_list : τ :: (mid' ++ [σ₁]) ++ [σ] = (τ :: mid') ++ [σ₁, σ] ++ [] := by simp
      have hσ₁_ne_σ : σ₁.node ≠ σ.node := by
        have hsim_suf : Simple (FreeMonoid.ofList ((τ :: mid' ++ [σ₁]) ++ [σ])) := by
          simpa using hsim
        exact Simple.disjoint_nodes_of_append hsim_suf (by simp) (by simp)
      by_cases hind : Indep T σ₁ σ
      · have hswap : Wequiv T (listW (τ :: (mid' ++ [σ₁]) ++ [σ]))
            (listW ((τ :: mid' ++ [σ]) ++ [σ₁])) := by
          have heq₂ : (τ :: mid' ++ [σ]) ++ [σ₁] = (τ :: mid') ++ [σ, σ₁] ++ [] := by simp
          rw [heq_list, heq₂]
          exact wequiv_ofList_congr_mid (τ :: mid') [σ₁, σ] [σ, σ₁] [] (Wequiv.swap hind)
        have hsim' : Simple (FreeMonoid.ofList (τ :: mid' ++ [σ])) :=
          Simple.sublist (by simp) hsim
        have hrec := ih mid'.length (by simp at hlen; omega) mid' τ σ rfl hsim' htr
        exact hswap.trans (by simpa [List.append_assoc] using
          wequiv_zero_of_subword [] (τ :: mid' ++ [σ]) [σ₁] hrec)
      · by_cases hord : OrderRel T σ₁ σ
        · have hsim' : Simple (FreeMonoid.ofList (τ :: mid' ++ [σ₁])) :=
            Simple.sublist (by simp) hsim
          have hrec := ih mid'.length (by simp at hlen; omega) mid' τ σ₁ rfl hsim'
            (Relation.TransGen.head hord htr)
          simpa [List.append_assoc] using wequiv_zero_of_subword [] (τ :: mid' ++ [σ₁]) [σ] hrec
        · rw [heq_list]
          exact wequiv_zero_of_subword (τ :: mid') [σ₁, σ] []
            (Wequiv.break_diff hσ₁_ne_σ hord hind)

private theorem exists_split_of_not_pairwise {α : Type*} {R : α → α → Prop}
    {l : List α} (h : ¬ l.Pairwise R) :
    ∃ (pre mid post : List α) (a b : α), l = pre ++ a :: mid ++ b :: post ∧ ¬ R a b := by
  induction l with
  | nil => exact absurd List.Pairwise.nil h
  | cons x xs ih =>
    rw [List.pairwise_cons, not_and_or] at h
    rcases h with hhead | htail
    · push Not at hhead
      obtain ⟨b, hb, hnb⟩ := hhead
      obtain ⟨mid, post, rfl⟩ := List.append_of_mem hb
      exact ⟨[], mid, post, x, b, by simp, hnb⟩
    · obtain ⟨pre, mid, post, a, b, rfl, hnb⟩ := ih htail
      exact ⟨x :: pre, mid, post, a, b, by simp, hnb⟩

/-- Lemma `` (b): if a simple sequence `α` does not honor `≪`, then `α ≡ʷ 0`. -/
theorem wequiv_zero_of_not_honorsOrder {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α) (hnhon : ¬ HonorsOrder T α) :
    Wequiv T (↑α : CommandWord N D F E) 0 := by
  rw [honorsOrder_iff] at hnhon
  obtain ⟨pre, mid, post, τ, σ, heq, hord⟩ := exists_split_of_not_pairwise hnhon
  push Not at hord
  have hα_eq : α = FreeMonoid.ofList (pre ++ (τ :: mid ++ [σ]) ++ post) :=
    freeMonoid_eq_of_toList_eq (by simpa [List.append_assoc] using heq)
  have hsim_sub : Simple (FreeMonoid.ofList (τ :: mid ++ [σ])) :=
    Simple.sublist (by rw [heq]; simp) hsim
  rw [hα_eq]
  exact wequiv_zero_of_subword pre (τ :: mid ++ [σ]) post
    (wequiv_zero_of_transGen_ends mid.length mid τ σ rfl hsim_sub (Relation.TransGen.single hord))

private theorem wequiv_cons_of_isLeader_of_honorsOrder {T : NodeStructure N}
    {l₁ l₂ : List (Command N D F E)} {σ : Command N D F E}
    (hsim : Simple (FreeMonoid.ofList (l₁ ++ σ :: l₂)))
    (hlead : IsLeader T (FreeMonoid.ofList (l₁ ++ σ :: l₂)) σ)
    (hhon : HonorsOrder T (FreeMonoid.ofList (l₁ ++ σ :: l₂))) :
    Wequiv T (listW (l₁ ++ σ :: l₂)) (listW (σ :: l₁ ++ l₂)) := by
  let P (l : List (Command N D F E)) : Prop :=
    Simple (FreeMonoid.ofList l) ∧ IsLeader T (FreeMonoid.ofList l) σ ∧
      HonorsOrder T (FreeMonoid.ofList l)
  have hcomm : ∀ {a b τ}, P (a ++ τ :: σ :: b) → Wequiv T (pairW τ σ) (pairW σ τ) := by
    intro a b τ ⟨hs, hl, hh⟩
    have hs' : Simple (FreeMonoid.ofList ((a ++ [τ]) ++ (σ :: b))) := by
      simpa [List.append_assoc] using hs
    have hne : τ.node ≠ σ.node :=
      Simple.disjoint_nodes_of_append hs' (by simp) (List.mem_cons_self ..)
    have hnot_τσ : ¬ OrderRel T τ σ := (isLeader_iff.mp hl).2 τ (by simp)
    rw [honorsOrder_ofList_iff, List.pairwise_append] at hh
    have hcons := hh.2.1
    rw [List.pairwise_cons] at hcons
    exact wequiv_swap_of_not_orderRel hne hnot_τσ (hcons.1 σ (List.mem_cons_self ..))
  refine wequiv_cons_of_comm_left σ P (fun {a b τ} hP ↦ ?_) hcomm l₁ l₂ ⟨hsim, hlead, hhon⟩
  have hperm : (a ++ τ :: σ :: b).Perm (a ++ σ :: τ :: b) :=
    List.Perm.append_left a (List.Perm.append_right b (List.Perm.swap σ τ []))
  have hnot_τσ : ¬ OrderRel T τ σ := (isLeader_iff.mp hP.2.1).2 τ (by simp)
  dsimp only [P] at hP ⊢
  refine ⟨hP.1.perm (by simpa using hperm), ?_, ?_⟩
  · rw [isLeader_iff] at hP ⊢
    exact ⟨hperm.mem_iff.mp hP.2.1.1, fun x hx ↦ hP.2.1.2 x (by simpa using hperm.mem_iff.mpr hx)⟩
  · rw [honorsOrder_ofList_iff] at hP ⊢
    exact pairwise_swap_adj (by simpa using hP.2.2) hnot_τσ

/-- Lemma `` (c): if `α` is a non-breaking simple sequence and `β` is a permutation
of `α` that honors `≪`, then `α ≡ʷ β`. -/
theorem wequiv_of_perm_of_honorsOrder {T : NodeStructure N}
    {α β : CommandSeq N D F E} (hsim : Simple α)
    (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    (hperm : α.toList.Perm β.toList) (hhon : HonorsOrder T β) :
    Wequiv T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) := by
  suffices hmain : ∀ (k : ℕ) (α β : CommandSeq N D F E),
      α.toList.length = k →
      Simple α → ¬ Wequiv T (wordOf α) 0 → α.toList.Perm β.toList → HonorsOrder T β →
      Wequiv T (wordOf α) (wordOf β) from
    hmain α.toList.length α β rfl hsim hnz hperm hhon
  intro k
  induction k with
  | zero =>
    intro α β hlen _ _ hperm _
    have ha_nil : α.toList = [] := List.eq_nil_of_length_eq_zero hlen
    have hb_nil : β.toList = [] :=
      List.eq_nil_of_length_eq_zero (hperm.length_eq.symm.trans hlen)
    have ha_one : α = 1 := freeMonoid_eq_of_toList_eq
      (by simpa using ha_nil : α.toList = (1 : CommandSeq N D F E).toList)
    have hb_one : β = 1 := freeMonoid_eq_of_toList_eq
      (by simpa using hb_nil : β.toList = (1 : CommandSeq N D F E).toList)
    rw [ha_one, hb_one]
    exact Wequiv.refl T _
  | succ k ih =>
    intro α β hlen hsim hnz hperm hhon
    obtain ⟨σ, hlead_α⟩ := exists_isLeader_of_ne_one (T := T) (α := α) fun h1 ↦ by
      rw [h1, FreeMonoid.toList_one, List.length_nil] at hlen
      exact Nat.succ_ne_zero k hlen.symm
    obtain ⟨a₁, a₂, ha_eq⟩ := List.append_of_mem hlead_α.1
    have hσ_mem_β : σ ∈ β.toList := hperm.mem_iff.mp hlead_α.1
    obtain ⟨b₁, b₂, hb_eq⟩ := List.append_of_mem hσ_mem_β
    have hα_of : α = FreeMonoid.ofList (a₁ ++ σ :: a₂) :=
      freeMonoid_eq_of_toList_eq (by simpa using ha_eq)
    have hβ_of : β = FreeMonoid.ofList (b₁ ++ σ :: b₂) :=
      freeMonoid_eq_of_toList_eq (by simpa using hb_eq)
    have hlead_β : IsLeader T β σ :=
      ⟨hσ_mem_β, fun τ hτ ↦ hlead_α.2 τ (hperm.mem_iff.mpr hτ)⟩
    have hweq_α : Wequiv T (wordOf α) (listW (σ :: a₁ ++ a₂)) := by
      rw [hα_of]; exact wequiv_cons_of_isLeader (hα_of ▸ hsim) (hα_of ▸ hlead_α) (hα_of ▸ hnz)
    have hweq_β : Wequiv T (wordOf β) (listW (σ :: b₁ ++ b₂)) := by
      rw [hβ_of]
      exact wequiv_cons_of_isLeader_of_honorsOrder
        (hβ_of ▸ hsim.perm hperm) (hβ_of ▸ hlead_β) (hβ_of ▸ hhon)
    let α' : CommandSeq N D F E := FreeMonoid.ofList (a₁ ++ a₂)
    let β' : CommandSeq N D F E := FreeMonoid.ofList (b₁ ++ b₂)
    have hlen' : α'.toList.length = k := by
      rw [ha_eq, List.length_append, List.length_cons] at hlen
      simp only [α', List.length_append]; omega
    have heq_cons_α : listW (σ :: a₁ ++ a₂) = wordOf (FreeMonoid.of σ) * wordOf α' := by
      rw [listW, wordOf, wordOf, ← WithZero.coe_mul]
      exact congrArg WithZero.coe (freeMonoid_eq_of_toList_eq (by simp [α']))
    have heq_cons_β : listW (σ :: b₁ ++ b₂) = wordOf (FreeMonoid.of σ) * wordOf β' := by
      rw [listW, wordOf, wordOf, ← WithZero.coe_mul]
      exact congrArg WithZero.coe (freeMonoid_eq_of_toList_eq (by simp [β']))
    have hnz' : ¬ Wequiv T (wordOf α') 0 := fun h0' ↦ hnz <|
      hweq_α.trans (by rw [heq_cons_α]; simpa using (Wequiv.refl T _).mul_congr h0')
    have hperm' : α'.toList.Perm β'.toList := by
      have hp1 : (σ :: (a₁ ++ a₂)).Perm α.toList := by
        rw [ha_eq]; exact List.perm_cons_append_cons σ List.Perm.rfl
      have hp2 : β.toList.Perm (σ :: (b₁ ++ b₂)) := by
        rw [hb_eq]; exact (List.perm_cons_append_cons σ List.Perm.rfl).symm
      exact List.Perm.cons_inv (a := σ) (by simpa [α', β'] using (hp1.trans hperm).trans hp2)
    have hcons_weq : Wequiv T (listW (σ :: a₁ ++ a₂)) (listW (σ :: b₁ ++ b₂)) := by
      rw [heq_cons_α, heq_cons_β]
      exact (Wequiv.refl T _).mul_congr
        (ih α' β' hlen' (Simple.of_erase_middle (hα_of ▸ hsim)) hnz' hperm'
          (HonorsOrder.sublist (by rw [hb_eq]; simp [β']) hhon))
    exact (hweq_α.trans hcons_weq).trans hweq_β.symm

end Lemma7

end

end Papers.arxiv_2110_06313
