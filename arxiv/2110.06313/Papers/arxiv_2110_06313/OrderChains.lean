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
public import Mathlib.Data.List.Chain

/-!
# Order Chains and Intermediate Structural Paths

This module formalizes `≪`-chains (`OrderChain`) and Lemma `` of *Algebra of Data
Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms: in any non-breaking simple
sequence, two commands on distinct comparable nodes that are not independent (`¬ Indep`) are
structural commands connected by a `≪`-chain in the sequence covering every intermediate node.

## Main declarations

* `OrderChain`, `OrderChain.isStructural_of_mem`, `OrderChain.transGen_of_ends`,
  `OrderChain.nodes_between`.
* `exists_orderChain_of_not_indep`, `structural_chain_of_not_indep`.

## Source correspondence

* Section 5 definition (`≪`-chain): `OrderChain`.
* Lemma ``: `exists_orderChain_of_not_indep`, `structural_chain_of_not_indep`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section Lemma1AndChains

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- A `≪`-chain is a list of commands consecutive pairs of which satisfy `OrderRel T`. -/
def OrderChain (T : NodeStructure N) (l : List (Command N D F E)) : Prop :=
  l.IsChain (OrderRel T)

theorem orderChain_def (T : NodeStructure N) (l : List (Command N D F E)) :
    OrderChain T l = l.IsChain (OrderRel T) := by
  unfold OrderChain; rfl

@[simp]
theorem orderChain_iff {T : NodeStructure N} {l : List (Command N D F E)} :
    OrderChain T l ↔ l.IsChain (OrderRel T) := by
  unfold OrderChain; rfl

theorem OrderChain.nil (T : NodeStructure N) :
    OrderChain T ([] : List (Command N D F E)) :=
  List.isChain_nil

theorem OrderChain.singleton (T : NodeStructure N) (σ : Command N D F E) :
    OrderChain T [σ] :=
  List.isChain_singleton σ

theorem OrderChain.cons_cons {T : NodeStructure N} {σ τ : Command N D F E}
    {l : List (Command N D F E)} (hrel : OrderRel T σ τ) (hchain : OrderChain T (τ :: l)) :
    OrderChain T (σ :: τ :: l) :=
  List.isChain_cons_cons.mpr ⟨hrel, hchain⟩

theorem OrderChain.append_singleton {T : NodeStructure N}
    {l : List (Command N D F E)} {σ τ : Command N D F E}
    (hchain : OrderChain T (l ++ [σ])) (hrel : OrderRel T σ τ) :
    OrderChain T (l ++ [σ, τ]) := by
  rw [orderChain_iff] at hchain ⊢
  have h1 : (l ++ [σ, τ]) = (l ++ [σ]) ++ [τ] := by simp
  rw [h1]
  exact hchain.append (List.isChain_singleton τ) fun x hx y hy ↦ by
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy; exact hrel

theorem OrderChain.isStructural_of_mem {T : NodeStructure N}
    {l : List (Command N D F E)} (hchain : OrderChain T l) (hlen : 2 ≤ l.length)
    {ω : Command N D F E} (hω : ω ∈ l) : ω.IsStructural := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hω
  cases l₂ with
  | nil =>
    cases l₁ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton l₁' x =>
      rw [orderChain_iff] at hchain
      have hsplit : (l₁' ++ x :: ω :: []).IsChain (OrderRel T) := by simpa using hchain
      exact (List.isChain_append_cons_cons.mp hsplit).2.1.isStructural_right
  | cons y l₂' =>
    rw [orderChain_iff, List.isChain_append_cons_cons] at hchain
    exact hchain.2.1.isStructural_left

theorem OrderChain.transGen_of_ends {T : NodeStructure N}
    {l : List (Command N D F E)} (hchain : OrderChain T l) (hlen : 2 ≤ l.length)
    {σ τ : Command N D F E} (hhead : l.head? = some σ) (hlast : l.getLast? = some τ) :
    Relation.TransGen (OrderRel T) σ τ := by
  cases l with
  | nil => simp at hlen
  | cons a l' =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have hne : l' ≠ [] := fun h ↦ by subst h; simp at hlen
    have hlast' : (a :: l').getLast (List.cons_ne_nil _ _) = τ := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
      exact Option.some.inj hlast
    cases l' with
    | nil => exact absurd rfl hne
    | cons c l'' =>
      rw [orderChain_iff, List.isChain_cons_cons] at hchain
      exact Relation.TransGen.head' hchain.1 <|
        List.relationReflTransGen_of_exists_isChain_cons l'' hchain.2
          (by simpa [List.getLast_cons_cons] using hlast')

private theorem nodes_between_of_down_chain {T : NodeStructure N}
    {σ τ : Command N D F E} :
    ∀ (l : List (Command N D F E)),
      (σ :: l).IsChain (OrderRel T) →
      (σ :: l).getLast? = some τ →
      T.lt τ.node σ.node →
      ∀ k : N, T.lt τ.node k → T.lt k σ.node →
        ∃ ω ∈ σ :: l, ω.node = k := by
  intro l
  induction l generalizing σ with
  | nil =>
    intro _ hlast hlt
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
    exact absurd hlt (T.lt_irrefl _)
  | cons x l' ih =>
    intro hchain hlast hlt k hτk hkσ
    rw [List.isChain_cons_cons] at hchain
    have hlast' : (x :: l').getLast? = some τ := by simpa using hlast
    have htr := OrderChain.transGen_of_ends
      (orderChain_iff.mpr (List.isChain_cons_cons.mpr hchain)) (by simp) rfl hlast
    have hp : T.parent σ.node = some x.node := by
      rcases transGen_orderRel_dir htr with ⟨hσd, _, _⟩ | ⟨_, _, hlt_στ⟩
      · rcases hchain.1.same_direction with ⟨_, _, hp⟩ | ⟨hu1, _, _⟩
        · exact hp
        · exact absurd ⟨hu1, hσd⟩ (Command.not_isUp_and_isDown σ)
      · exact absurd (T.lt_trans hlt hlt_στ) (T.lt_irrefl _)
    by_cases hxk : x.node = k
    · exact ⟨x, by simp, hxk⟩
    · have hkx : T.lt k x.node :=
        (T.le_iff_eq_or_lt.mp (T.le_parent_of_lt hkσ hp)).elim (fun h ↦ absurd h.symm hxk) id
      obtain ⟨ω, hω, hωk⟩ := ih hchain.2 hlast' (T.lt_trans hτk hkx) k hτk hkx
      exact ⟨ω, List.mem_cons_of_mem σ hω, hωk⟩

private theorem nodes_between_of_up_chain {T : NodeStructure N}
    {σ τ : Command N D F E} :
    ∀ (l : List (Command N D F E)),
      (σ :: l).IsChain (OrderRel T) →
      (σ :: l).getLast? = some τ →
      T.lt σ.node τ.node →
      ∀ k : N, T.lt σ.node k → T.lt k τ.node →
        ∃ ω ∈ σ :: l, ω.node = k := by
  intro l
  induction l generalizing σ with
  | nil =>
    intro _ hlast hlt
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
    exact absurd hlt (T.lt_irrefl _)
  | cons x l' ih =>
    intro hchain hlast hlt k hσk hkτ
    rw [List.isChain_cons_cons] at hchain
    have hlast' : (x :: l').getLast? = some τ := by simpa using hlast
    have htr := OrderChain.transGen_of_ends
      (orderChain_iff.mpr (List.isChain_cons_cons.mpr hchain)) (by simp) rfl hlast
    have hp : T.parent x.node = some σ.node := by
      rcases transGen_orderRel_dir htr with ⟨_, _, hlt_τσ⟩ | ⟨hσu, _, _⟩
      · exact absurd (T.lt_trans hlt hlt_τσ) (T.lt_irrefl _)
      · rcases hchain.1.same_direction with ⟨hd1, _, _⟩ | ⟨_, _, hp⟩
        · exact absurd ⟨hσu, hd1⟩ (Command.not_isUp_and_isDown σ)
        · exact hp
    have hxτ : T.le x.node τ.node := by
      cases l' with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast'; subst hlast'
        exact T.le_refl _
      | cons y l'' =>
        have htr' := OrderChain.transGen_of_ends (orderChain_iff.mpr hchain.2) (by simp) rfl hlast'
        rcases transGen_orderRel_dir htr' with ⟨hxd, _, _⟩ | ⟨_, _, hlt_xτ⟩
        · rcases hchain.1.same_direction with ⟨_, hxd', _⟩ | ⟨_, hxu, _⟩
          · exfalso
            rcases transGen_orderRel_dir htr with ⟨_, _, hlt_τσ⟩ | ⟨hσu, _, _⟩
            · exact T.lt_irrefl _ (T.lt_trans hlt hlt_τσ)
            · rcases hchain.1.same_direction with ⟨hσd, _, _⟩ | ⟨_, hxu, _⟩
              · exact Command.not_isUp_and_isDown σ ⟨hσu, hσd⟩
              · exact Command.not_isUp_and_isDown x ⟨hxu, hxd⟩
          · exact absurd ⟨hxu, hxd⟩ (Command.not_isUp_and_isDown x)
        · exact T.le_of_lt hlt_xτ
    by_cases hxk : x.node = k
    · exact ⟨x, by simp, hxk⟩
    · have hxk_lt : T.lt x.node k := by
        rcases T.comparable_of_le_of_le hxτ (T.le_of_lt hkτ) with hle_xk | hle_kx
        · exact (T.le_iff_eq_or_lt.mp hle_xk).elim (fun h ↦ absurd h hxk) id
        · rcases T.le_iff_eq_or_lt.mp hle_kx with heq | hlt_kx
          · exact absurd heq.symm hxk
          · exact absurd (T.le_parent_of_lt hlt_kx hp)
              (fun hle_kσ ↦ T.lt_irrefl _ (T.lt_of_lt_of_le hσk hle_kσ))
      obtain ⟨ω, hω, hωk⟩ := ih hchain.2 hlast' (T.lt_trans hxk_lt hkτ) k hxk_lt hkτ
      exact ⟨ω, List.mem_cons_of_mem σ hω, hωk⟩

theorem OrderChain.nodes_between {T : NodeStructure N}
    {l : List (Command N D F E)} (hchain : OrderChain T l)
    {σ τ : Command N D F E} (hhead : l.head? = some σ) (hlast : l.getLast? = some τ)
    {k : N} (hk : (T.lt σ.node k ∧ T.lt k τ.node) ∨ (T.lt τ.node k ∧ T.lt k σ.node)) :
    ∃ ω ∈ l, ω.node = k := by
  cases l with
  | nil => simp at hhead
  | cons a l' =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact nodes_between_of_up_chain l' hchain hlast (T.lt_trans h1 h2) k h1 h2
    · exact nodes_between_of_down_chain l' hchain hlast (T.lt_trans h1 h2) k h1 h2

private theorem step_down_not_indep {T : NodeStructure N}
    {σ σ' τ : Command N D F E} (hord : OrderRel T σ σ')
    (hlt_τσ : T.lt τ.node σ.node) (hnind : ¬ Indep T σ τ) (hne' : σ'.node ≠ τ.node) :
    T.lt τ.node σ'.node ∧ ¬ Indep T σ' τ := by
  have hlt_τσ' : T.lt τ.node σ'.node := by
    rcases hord.same_direction with ⟨_, _, hp⟩ | ⟨_, _, hp⟩
    · exact (T.le_iff_eq_or_lt.mp (T.le_parent_of_lt hlt_τσ hp)).elim
        (fun h ↦ absurd h.symm hne') id
    · exact T.lt_trans hlt_τσ (T.lt_of_parent hp)
  refine ⟨hlt_τσ', fun hind' ↦ ?_⟩
  rcases (indep_iff.mp hind').2 with hinc | ⟨hlt', _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt_τσ')
  · exact T.lt_asymm hlt_τσ' hlt'
  · exact hnind (indep_iff.mpr ⟨fun heq ↦ T.lt_irrefl _ (heq ▸ hlt_τσ),
      Or.inr (Or.inr ⟨hlt_τσ, Or.inl ⟨h1, h2⟩⟩)⟩)
  · exact Command.isStructural_iff.mp hord.isStructural_right (h1.trans h2.symm)

private theorem step_up_not_indep {T : NodeStructure N}
    {σ τ' τ : Command N D F E} (hord : OrderRel T τ' τ)
    (hlt_στ : T.lt σ.node τ.node) (hnind : ¬ Indep T σ τ) (hne' : σ.node ≠ τ'.node) :
    T.lt σ.node τ'.node ∧ ¬ Indep T σ τ' := by
  have hlt_στ' : T.lt σ.node τ'.node := by
    rcases hord.same_direction with ⟨_, _, hp⟩ | ⟨_, _, hp⟩
    · exact T.lt_trans hlt_στ (T.lt_of_parent hp)
    · exact (T.le_iff_eq_or_lt.mp (T.le_parent_of_lt hlt_στ hp)).elim
        (fun h ↦ absurd h hne') id
  refine ⟨hlt_στ', fun hind' ↦ ?_⟩
  rcases (indep_iff.mp hind').2 with hinc | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hlt', _⟩
  · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_στ')
  · exact hnind (indep_iff.mpr ⟨fun heq ↦ T.lt_irrefl _ (heq ▸ hlt_στ),
      Or.inr (Or.inl ⟨hlt_στ, Or.inl ⟨h1, h2⟩⟩)⟩)
  · exact Command.isStructural_iff.mp hord.isStructural_left (h1.trans h2.symm)
  · exact T.lt_asymm hlt_στ' hlt'

private theorem exists_orderChain_of_ends_aux {T : NodeStructure N} :
    ∀ (n : ℕ) (mid : List (Command N D F E)) (σ τ : Command N D F E),
      mid.length = n →
      Simple (FreeMonoid.ofList (σ :: mid ++ [τ])) →
      ¬ Wequiv T (listW (σ :: mid ++ [τ])) 0 →
      σ.node ≠ τ.node →
      ¬ Indep T σ τ →
      ∃ l : List (Command N D F E),
        2 ≤ l.length ∧
        (∀ ω ∈ l, ω ∈ (σ :: mid ++ [τ])) ∧
        OrderChain T l ∧
        ((l.head? = some σ ∧ l.getLast? = some τ) ∨
          (l.head? = some τ ∧ l.getLast? = some σ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mid σ τ hlen hsim hnz hne hnind
    have hlt_or : T.lt τ.node σ.node ∨ T.lt σ.node τ.node := by
      by_cases h1 : T.le τ.node σ.node
      · exact (T.le_iff_eq_or_lt.mp h1).elim (fun h ↦ absurd h.symm hne) Or.inl
      · by_cases h2 : T.le σ.node τ.node
        · exact (T.le_iff_eq_or_lt.mp h2).elim (fun h ↦ absurd h hne) Or.inr
        · exact absurd (indep_iff.mpr ⟨hne, Or.inl (T.indepNodes_iff.mpr ⟨h2, h1⟩)⟩) hnind
    rcases hlt_or with hlt_τσ | hlt_στ
    · cases mid with
      | nil =>
        have hord : OrderRel T σ τ := by
          by_contra hnord; exact hnz (Wequiv.break_diff hne hnord hnind)
        exact ⟨[σ, τ], by simp, by simp, List.isChain_pair.mpr hord, Or.inl ⟨rfl, rfl⟩⟩
      | cons σ' mid' =>
        have hσ_ne_σ' : σ.node ≠ σ'.node := by
          have hsim_cons : Simple (FreeMonoid.ofList ([σ] ++ (σ' :: mid' ++ [τ]))) := by
            simpa using hsim
          exact Simple.disjoint_nodes_of_append hsim_cons (by simp) (by simp)
        by_cases hind : Indep T σ σ'
        · have hswap : Wequiv T (listW (σ :: σ' :: mid' ++ [τ]))
              (listW (σ' :: σ :: mid' ++ [τ])) := by
            have heq₁ : σ :: σ' :: mid' ++ [τ] = [] ++ [σ, σ'] ++ (mid' ++ [τ]) := by simp
            have heq₂ : σ' :: σ :: mid' ++ [τ] = [] ++ [σ', σ] ++ (mid' ++ [τ]) := by simp
            rw [heq₁, heq₂]
            exact wequiv_ofList_congr_mid [] [σ, σ'] [σ', σ] (mid' ++ [τ]) (Wequiv.swap hind)
          have hnz' : ¬ Wequiv T (listW (σ :: mid' ++ [τ])) 0 := fun h0 ↦ hnz <|
            hswap.trans (by simpa using wequiv_zero_of_subword [σ'] (σ :: mid' ++ [τ]) [] h0)
          obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ := ih mid'.length
            (by simp at hlen; omega) mid' σ τ rfl (Simple.sublist (by simp) hsim) hnz' hne hnind
          refine ⟨l, hl2, fun ω hω ↦ ?_, hlchain, hlends⟩
          have hm := hlmem ω hω
          simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
        · have hord : OrderRel T σ σ' := by
            by_contra hnord; apply hnz
            have heq₁ : σ :: σ' :: mid' ++ [τ] = [] ++ [σ, σ'] ++ (mid' ++ [τ]) := by simp
            rw [heq₁]
            exact wequiv_zero_of_subword [] [σ, σ'] (mid' ++ [τ])
              (Wequiv.break_diff hσ_ne_σ' hnord hind)
          have hsim' : Simple (FreeMonoid.ofList (σ' :: mid' ++ [τ])) :=
            Simple.sublist (by simp) hsim
          by_cases hσ'_eq_τ : σ'.node = τ.node
          · have hσ'τ : σ' = τ := hsim'.eq_of_mem_of_node_eq (by simp) (by simp) hσ'_eq_τ
            subst hσ'τ
            exact ⟨[σ, σ'], by simp, by simp, List.isChain_pair.mpr hord, Or.inl ⟨rfl, rfl⟩⟩
          · obtain ⟨hlt_τσ', hnind'⟩ := step_down_not_indep hord hlt_τσ hnind hσ'_eq_τ
            have hnz' : ¬ Wequiv T (listW (σ' :: mid' ++ [τ])) 0 := fun h0 ↦ hnz <| by
              simpa using wequiv_zero_of_subword [σ] (σ' :: mid' ++ [τ]) [] h0
            obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ := ih mid'.length
              (by simp at hlen; omega) mid' σ' τ rfl hsim' hnz' hσ'_eq_τ hnind'
            rcases hlends with ⟨hh, hl⟩ | ⟨hh, hl⟩
            · cases l with
              | nil => simp at hl2
              | cons a l'' =>
                simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
                refine ⟨σ :: a :: l'', by simp, fun ω hω ↦ ?_, hlchain.cons_cons hord,
                  Or.inl ⟨rfl, hl⟩⟩
                rcases List.mem_cons.mp hω with rfl | hω'
                · simp
                · exact List.mem_cons_of_mem σ (hlmem ω hω')
            · exfalso
              have htr := OrderChain.transGen_of_ends hlchain hl2 hh hl
              rcases transGen_orderRel_dir htr with ⟨_, _, hlt_σ'τ⟩ | ⟨_, hσ'u, _⟩
              · exact T.lt_asymm hlt_τσ' hlt_σ'τ
              · obtain ⟨l_pre, rfl⟩ := list_split_last hl
                cases l_pre using List.reverseRecOn with
                | nil => simp at hl2
                | append_singleton l_init p_cmd =>
                  rw [orderChain_iff] at hlchain
                  have hsplit : (l_init ++ p_cmd :: σ' :: []).IsChain (OrderRel T) := by
                    simpa using hlchain
                  have hrel_pσ' := (List.isChain_append_cons_cons.mp hsplit).2.1
                  rcases hord.same_direction with ⟨_, hσ'd, _⟩ | ⟨_, _, hp1⟩
                  · exact Command.not_isUp_and_isDown σ' ⟨hσ'u, hσ'd⟩
                  · rcases hrel_pσ'.same_direction with ⟨_, hσ'd, _⟩ | ⟨_, _, hp2⟩
                    · exact Command.not_isUp_and_isDown σ' ⟨hσ'u, hσ'd⟩
                    · rw [hp1, Option.some.injEq] at hp2
                      have hsim_cons :
                          Simple (FreeMonoid.ofList ([σ] ++ (σ' :: mid' ++ [τ]))) := by
                        simpa using hsim
                      exact Simple.disjoint_nodes_of_append hsim_cons
                        (List.mem_singleton.mpr rfl) (hlmem p_cmd (by simp)) hp2
    · cases mid using List.reverseRecOn with
      | nil =>
        have hord : OrderRel T σ τ := by
          by_contra hnord; exact hnz (Wequiv.break_diff hne hnord hnind)
        exact ⟨[σ, τ], by simp, by simp, List.isChain_pair.mpr hord, Or.inl ⟨rfl, rfl⟩⟩
      | append_singleton mid' τ' =>
        have hτ'_ne_τ : τ'.node ≠ τ.node := by
          have hsim_app : Simple (FreeMonoid.ofList ((σ :: mid' ++ [τ']) ++ [τ])) := by
            simpa using hsim
          exact Simple.disjoint_nodes_of_append hsim_app (by simp) (by simp)
        by_cases hind : Indep T τ' τ
        · have hswap : Wequiv T (listW (σ :: (mid' ++ [τ']) ++ [τ]))
              (listW ((σ :: mid' ++ [τ]) ++ [τ'])) := by
            have heq₁ : σ :: (mid' ++ [τ']) ++ [τ] = (σ :: mid') ++ [τ', τ] ++ [] := by simp
            have heq₂ : (σ :: mid' ++ [τ]) ++ [τ'] = (σ :: mid') ++ [τ, τ'] ++ [] := by simp
            rw [heq₁, heq₂]
            exact wequiv_ofList_congr_mid (σ :: mid') [τ', τ] [τ, τ'] [] (Wequiv.swap hind)
          have hnz' : ¬ Wequiv T (listW (σ :: mid' ++ [τ])) 0 := fun h0 ↦ hnz <|
            hswap.trans (by simpa using wequiv_zero_of_subword [] (σ :: mid' ++ [τ]) [τ'] h0)
          obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ := ih mid'.length
            (by simp at hlen; omega) mid' σ τ rfl (Simple.sublist (by simp) hsim) hnz' hne hnind
          refine ⟨l, hl2, fun ω hω ↦ ?_, hlchain, hlends⟩
          have hm := hlmem ω hω
          simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
        · have hord : OrderRel T τ' τ := by
            by_contra hnord; apply hnz
            have heq₁ : σ :: (mid' ++ [τ']) ++ [τ] = (σ :: mid') ++ [τ', τ] ++ [] := by simp
            rw [heq₁]
            exact wequiv_zero_of_subword (σ :: mid') [τ', τ] []
              (Wequiv.break_diff hτ'_ne_τ hnord hind)
          have hsim' : Simple (FreeMonoid.ofList (σ :: mid' ++ [τ'])) :=
            Simple.sublist (by simp) hsim
          by_cases hσ_eq_τ' : σ.node = τ'.node
          · have hστ' : σ = τ' := hsim'.eq_of_mem_of_node_eq (by simp) (by simp) hσ_eq_τ'
            subst hστ'
            exact ⟨[σ, τ], by simp, by simp, List.isChain_pair.mpr hord, Or.inl ⟨rfl, rfl⟩⟩
          · obtain ⟨hlt_στ', hnind'⟩ := step_up_not_indep hord hlt_στ hnind hσ_eq_τ'
            have hnz' : ¬ Wequiv T (listW (σ :: mid' ++ [τ'])) 0 := fun h0 ↦ hnz <| by
              simpa using wequiv_zero_of_subword [] (σ :: mid' ++ [τ']) [τ] h0
            obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ := ih mid'.length
              (by simp at hlen; omega) mid' σ τ' rfl hsim' hnz' hσ_eq_τ' hnind'
            rcases hlends with ⟨hh, hl⟩ | ⟨hh, hl⟩
            · obtain ⟨l_pre, rfl⟩ := list_split_last hl
              refine ⟨l_pre ++ [τ', τ], by simp, fun ω hω ↦ ?_,
                hlchain.append_singleton hord, Or.inl ⟨?_, by simp⟩⟩
              · have hm : ω ∈ (l_pre ++ [τ']) ∨ ω = τ := by
                  simp only [List.mem_append, List.mem_cons] at hω ⊢; tauto
                rcases hm with hm1 | rfl
                · have h1 := hlmem ω hm1
                  simp only [List.mem_cons, List.mem_append] at h1 ⊢; tauto
                · simp
              · cases l_pre with
                | nil => simp at hl2
                | cons a l_rest => simpa using hh
            · exfalso
              have htr := OrderChain.transGen_of_ends hlchain hl2 hh hl
              rcases transGen_orderRel_dir htr with ⟨hτ'd, _, _⟩ | ⟨_, _, hlt_τ'σ⟩
              · cases l with
                | nil => simp at hl2
                | cons head_l l_tail =>
                  simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
                  cases l_tail with
                  | nil => simp at hl2
                  | cons c_cmd l_rest =>
                    rw [orderChain_iff, List.isChain_cons_cons] at hlchain
                    rcases hord.same_direction with ⟨_, _, hp1⟩ | ⟨hτ'u, _, _⟩
                    · rcases hlchain.1.same_direction with ⟨_, _, hp2⟩ | ⟨hτ'u, _, _⟩
                      · rw [hp1, Option.some.injEq] at hp2
                        have hsim_app :
                            Simple (FreeMonoid.ofList ((σ :: mid' ++ [head_l]) ++ [τ])) := by
                          simpa using hsim
                        exact Simple.disjoint_nodes_of_append hsim_app
                          (hlmem c_cmd (by simp)) (List.mem_singleton.mpr rfl) hp2.symm
                      · exact Command.not_isUp_and_isDown head_l ⟨hτ'u, hτ'd⟩
                    · exact Command.not_isUp_and_isDown head_l ⟨hτ'u, hτ'd⟩
              · exact T.lt_asymm hlt_στ' hlt_τ'σ

/-- Existence form of Lemma ``: in a non-breaking simple sequence `α`, any two
commands `σ, τ ∈ α` on distinct nodes with `¬ Indep T σ τ` are connected by an `OrderChain` of
length `≥ 2` inside `α`. -/
theorem exists_orderChain_of_not_indep {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α)
    (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    {σ τ : Command N D F E} (hσ : σ ∈ α.toList) (hτ : τ ∈ α.toList)
    (hne : σ.node ≠ τ.node) (hnind : ¬ Indep T σ τ) :
    ∃ l : List (Command N D F E),
      2 ≤ l.length ∧
      (∀ ω ∈ l, ω ∈ α.toList) ∧
      OrderChain T l ∧
      ((l.head? = some σ ∧ l.getLast? = some τ) ∨
        (l.head? = some τ ∧ l.getLast? = some σ)) := by
  have hcmd_ne : σ ≠ τ := fun h ↦ hne (congrArg Command.node h)
  rcases list_split_two_of_mem hσ hτ hcmd_ne with
    ⟨pre, mid, post, heq⟩ | ⟨pre, mid, post, heq⟩
  · have hα_eq : α = FreeMonoid.ofList (pre ++ (σ :: mid ++ [τ]) ++ post) :=
      freeMonoid_eq_of_toList_eq (by simpa [List.append_assoc] using heq)
    have hsim_sub : Simple (FreeMonoid.ofList (σ :: mid ++ [τ])) :=
      Simple.sublist (by rw [heq]; simp) hsim
    have hnz_sub : ¬ Wequiv T (listW (σ :: mid ++ [τ])) 0 := fun h0 ↦
      hnz (hα_eq ▸ wequiv_zero_of_subword pre (σ :: mid ++ [τ]) post h0)
    obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
      exists_orderChain_of_ends_aux mid.length mid σ τ rfl hsim_sub hnz_sub hne hnind
    refine ⟨l, hl2, fun ω hω ↦ ?_, hlchain, hlends⟩
    rw [heq]; have hm := hlmem ω hω
    simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
  · have hα_eq : α = FreeMonoid.ofList (pre ++ (τ :: mid ++ [σ]) ++ post) :=
      freeMonoid_eq_of_toList_eq (by simpa [List.append_assoc] using heq)
    have hsim_sub : Simple (FreeMonoid.ofList (τ :: mid ++ [σ])) :=
      Simple.sublist (by rw [heq]; simp) hsim
    have hnz_sub : ¬ Wequiv T (listW (τ :: mid ++ [σ])) 0 := fun h0 ↦
      hnz (hα_eq ▸ wequiv_zero_of_subword pre (τ :: mid ++ [σ]) post h0)
    obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
      exists_orderChain_of_ends_aux mid.length mid τ σ rfl hsim_sub hnz_sub hne.symm
        (fun h ↦ hnind h.symm)
    refine ⟨l, hl2, fun ω hω ↦ ?_, hlchain, hlends.symm⟩
    rw [heq]; have hm := hlmem ω hω
    simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto

/-- Lemma ``: if `α ≢ʷ 0` is a simple sequence containing commands `σ` and `τ` on
distinct nodes with `¬ Indep T σ τ`, then `σ` and `τ` are structural commands and `α` contains a
structural command on every node strictly between `σ.node` and `τ.node` (and in fact a `≪`-chain
in `α` connects `σ` and `τ`). -/
theorem structural_chain_of_not_indep {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α)
    (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    {σ τ : Command N D F E} (hσ : σ ∈ α.toList) (hτ : τ ∈ α.toList)
    (hne : σ.node ≠ τ.node) (hnind : ¬ Indep T σ τ) :
    σ.IsStructural ∧ τ.IsStructural ∧
      (∀ k : N,
        (T.lt σ.node k ∧ T.lt k τ.node) ∨ (T.lt τ.node k ∧ T.lt k σ.node) →
          ∃ ω ∈ α.toList, ω.node = k ∧ ω.IsStructural) ∧
      ∃ l : List (Command N D F E),
        2 ≤ l.length ∧
        (∀ ω ∈ l, ω ∈ α.toList) ∧
        OrderChain T l ∧
        ((l.head? = some σ ∧ l.getLast? = some τ) ∨
          (l.head? = some τ ∧ l.getLast? = some σ)) := by
  obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
    exists_orderChain_of_not_indep hsim hnz hσ hτ hne hnind
  have hσ_mem_l : σ ∈ l := hlends.elim (fun h ↦ List.mem_of_head? h.1)
    (fun h ↦ List.mem_of_getLast? h.2)
  have hτ_mem_l : τ ∈ l := hlends.elim (fun h ↦ List.mem_of_getLast? h.2)
    (fun h ↦ List.mem_of_head? h.1)
  refine ⟨hlchain.isStructural_of_mem hl2 hσ_mem_l, hlchain.isStructural_of_mem hl2 hτ_mem_l,
    fun k hk ↦ ?_, l, hl2, hlmem, hlchain, hlends⟩
  rcases hlends with ⟨hh, hl⟩ | ⟨hh, hl⟩
  · obtain ⟨ω, hωl, hωk⟩ := hlchain.nodes_between hh hl hk
    exact ⟨ω, hlmem ω hωl, hωk, hlchain.isStructural_of_mem hl2 hωl⟩
  · obtain ⟨ω, hωl, hωk⟩ := hlchain.nodes_between hh hl hk.symm
    exact ⟨ω, hlmem ω hωl, hωk, hlchain.isStructural_of_mem hl2 hωl⟩

end Lemma1AndChains

end

end Papers.arxiv_2110_06313
