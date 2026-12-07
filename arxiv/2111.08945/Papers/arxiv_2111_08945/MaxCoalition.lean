module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "On the coalition number of trees", arXiv:2111.08945 (v3),
   https://arxiv.org/abs/2111.08945. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08945.Defs

import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Tactic.FinCases

/-!
# Characterization of Graphs and Trees with Maximum Coalition Number

Formalizes the characterizations of finite graphs $G$ of order $n$ with minimum degree
$\delta(G) \le 1$ and coalition number $\mathcal{C}(G) = n$, together with the complete
classification of trees $T$ of order $n$ satisfying $\mathcal{C}(T) = n$, under standard Lean
axioms:

1. **Minimum degree zero**: A nonempty finite graph $G$ of order $n$ with $\delta(G) = 0$ satisfies
   $\mathcal{C}(G) = n$ if and only if $G \cong K_1 \cup K_{n-1}$.
2. **Minimum degree one without universal vertices**: A finite graph $G$ with $\delta(G) = 1$ and
   no universal vertex satisfies $\mathcal{C}(G) = n$ if and only if $G \in \mathcal{F}_1$.
3. **Minimum degree one with a unique universal vertex**: A finite graph $G$ of order $n \ge 3$
   with $\delta(G) = 1$ and a unique universal vertex satisfies $\mathcal{C}(G) = n$ if and only if
   $G$ is obtained from $K_1 \cup K_{n-1}$ by adding a single bridge edge.
4. **Trees with $\mathcal{C}(T) = n$**: A finite tree $T$ of order $n$ satisfies
   $\mathcal{C}(T) = n$ if and only if $n \le 4$ and $T \cong P_n$.

## Main declarations

- `coalitionNumber_eq_card_iff_of_minDegree_eq_zero`: characterization of graphs with
  $\delta(G) = 0$ and $\mathcal{C}(G) = |V(G)|$ as $K_1 \cup K_{n-1}$.
- `coalitionNumber_eq_card_iff_of_minDegree_eq_one_of_not_isUniversal`: characterization of
  universal-vertex-free graphs with $\delta(G) = 1$ and $\mathcal{C}(G) = |V(G)|$ as
  $\mathcal{F}_1$.
- `coalitionNumber_eq_card_iff_of_minDegree_eq_one_of_existsUnique_isUniversal`: characterization
  of graphs of order $n \ge 3$ with $\delta(G) = 1$, a unique universal vertex, and
  $\mathcal{C}(G) = |V(G)|$ as $K_1 \cup K_{n-1}$ plus one edge.
- `IsTree.coalitionNumber_eq_card_iff`: characterization of trees $T$ with
  $\mathcal{C}(T) = |V(T)|$ as the paths $P_n$ with $n \le 4$.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`, Section 2:
- `\label{thmf0}`: `coalitionNumber_eq_card_iff_of_minDegree_eq_zero`.
- `\label{thmd1}`: `coalitionNumber_eq_card_iff_of_minDegree_eq_one_of_not_isUniversal`.
- `\label{col1}`: `coalitionNumber_eq_card_iff_of_minDegree_eq_one_of_existsUnique_isUniversal`.
- `\label{thmtree}`: `IsTree.coalitionNumber_eq_card_iff`.

## Formalization Notes

None in Section 2; see `README.md#formalization-notes` for source discrepancies in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

/-! ### 1. Coalition-Partition Helpers and Acyclicity Obstructions -/

section Helpers

private lemma isDominatingSet_singleton_iff_isUniversal {V : Type*} (G : SimpleGraph V) (u : V) :
    G.IsDominatingSet ({u} : Set V) ↔ G.IsUniversal u := by
  refine ⟨fun h w huw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨z, hz, hadj⟩ := h w (by simpa [eq_comm] using huw)
    rw [Set.mem_singleton_iff] at hz
    exact hz ▸ hadj.symm
  · exact ⟨u, Set.mem_singleton u, (h fun huw ↦ hw (Set.mem_singleton_iff.mpr huw.symm)).symm⟩

private lemma isDominatingSet_pair_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.IsDominatingSet (({u} : Set V) ∪ {v}) ↔
      ∀ w : V, w ≠ u → w ≠ v → G.Adj u w ∨ G.Adj v w := by
  refine ⟨fun h w hwu hwv ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨z, hz, hadj⟩ := h w (by simp [hwu, hwv])
    rcases hz with rfl | rfl
    · exact Or.inl hadj.symm
    · exact Or.inr hadj.symm
  · simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hw
    rcases h w hw.1 hw.2 with hadj | hadj
    · exact ⟨u, Or.inl rfl, hadj.symm⟩
    · exact ⟨v, Or.inr rfl, hadj.symm⟩

private lemma eq_bot_of_card_parts_eq {V : Type*} [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (hcard : π.parts.card = Fintype.card V) :
    π = ⊥ := by
  let f : V → π.parts := fun a ↦ ⟨π.part a, π.part_mem.mpr (Finset.mem_univ a)⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨A, hA⟩
    obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hA
    exact ⟨a, Subtype.ext (π.part_eq_of_mem hA ha)⟩
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, by simp [hcard]⟩
  have hsub : π.parts ⊆ (⊥ : Finpartition (Finset.univ : Finset V)).parts := by
    intro A hA
    obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hA
    have hA_eq : A = {a} := by
      ext b
      simp only [Finset.mem_singleton]
      refine ⟨fun hb ↦ ?_, fun hba ↦ hba ▸ ha⟩
      have hfa : f a = ⟨A, hA⟩ := Subtype.ext (π.part_eq_of_mem hA ha)
      have hfb : f b = ⟨A, hA⟩ := Subtype.ext (π.part_eq_of_mem hA hb)
      exact hf_bij.1 (hfb.trans hfa.symm)
    rw [hA_eq]
    exact Finpartition.mem_bot_iff.mpr ⟨a, Finset.mem_univ a, rfl⟩
  refine Finpartition.ext (Finset.eq_of_subset_of_card_le hsub ?_)
  rw [Finpartition.card_bot, Finset.card_univ, hcard]

private lemma coalitionNumber_eq_card_iff_forall_not_isUniversal {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.coalitionNumber = Fintype.card V ↔
      ∀ u : V, ¬ G.IsUniversal u →
        ∃ v : V, v ≠ u ∧ ¬ G.IsUniversal v ∧
          ∀ w : V, w ≠ u → w ≠ v → G.Adj u w ∨ G.Adj v w := by
  classical
  constructor
  · intro hcoal u hu
    obtain ⟨π, hπ, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
    have hπbot : π = ⊥ := eq_bot_of_card_parts_eq π (hcard.trans hcoal)
    rw [hπbot] at hπ
    have hu_mem : ({u} : Finset V) ∈ (⊥ : Finpartition (Finset.univ : Finset V)).parts :=
      Finpartition.mem_bot_iff.mpr ⟨u, Finset.mem_univ u, rfl⟩
    have hn_dom : ¬ G.IsDominatingSet (({u} : Finset V) : Set V) := by
      simpa [isDominatingSet_singleton_iff_isUniversal] using hu
    obtain ⟨B, hB, hcoalB⟩ := hπ.1 {u} hu_mem hn_dom
    obtain ⟨v, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
    rw [Finset.coe_singleton, Finset.coe_singleton, isCoalition_iff,
      isDominatingSet_singleton_iff_isUniversal, isDominatingSet_singleton_iff_isUniversal,
      isDominatingSet_pair_iff] at hcoalB
    obtain ⟨hdisj, _, hv, hdom⟩ := hcoalB
    have hvu : v ≠ u := fun h ↦
      Set.disjoint_left.mp hdisj (h ▸ Set.mem_singleton v) (Set.mem_singleton v)
    exact ⟨v, hvu, hv, hdom⟩
  · intro h
    refine le_antisymm G.coalitionNumber_le_card ?_
    have hbot : G.IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset V)) := by
      refine ⟨fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
      · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
        have hu : ¬ G.IsUniversal u := by
          simpa [isDominatingSet_singleton_iff_isUniversal] using hnA
        obtain ⟨v, hvu, hv, hdom⟩ := h u hu
        refine ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩
        rw [Finset.coe_singleton, Finset.coe_singleton, isCoalition_iff,
          isDominatingSet_singleton_iff_isUniversal, isDominatingSet_singleton_iff_isUniversal,
          isDominatingSet_pair_iff]
        exact ⟨Set.disjoint_singleton.mpr hvu.symm, hu, hv, hdom⟩
      · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
        simp
    simpa [Finpartition.card_bot] using card_le_coalitionNumber_of_isCoalitionPartition hbot

private lemma not_triangle_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  let p₁ : G.Walk a b := Walk.cons hab Walk.nil
  let p₂ : G.Walk a b := Walk.cons hac (Walk.cons hbc.symm Walk.nil)
  have hp₁ : p₁.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hab])
  have hp₂_tail : (Walk.cons hbc.symm Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hbc.symm])
  have hp₂ : p₂.IsPath :=
    Walk.IsPath.cons hp₂_tail (by simp [G.ne_of_adj hac, G.ne_of_adj hab])
  have heq : p₁ = p₂ :=
    congrArg Subtype.val ((hG.subsingleton_path a b).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
  have hlen : p₁.length = p₂.length := congrArg Walk.length heq
  simp [p₁, p₂] at hlen

private lemma not_four_cycle_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (had : G.Adj a d) : False := by
  let p₁ : G.Walk a c := Walk.cons hab (Walk.cons hbc Walk.nil)
  let p₂ : G.Walk a c := Walk.cons had (Walk.cons hcd.symm Walk.nil)
  have hp₁_tail : (Walk.cons hbc Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hbc])
  have hp₁ : p₁.IsPath := Walk.IsPath.cons hp₁_tail (by simp [G.ne_of_adj hab, hac])
  have hp₂_tail : (Walk.cons hcd.symm Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hcd.symm])
  have hp₂ : p₂.IsPath := Walk.IsPath.cons hp₂_tail (by simp [G.ne_of_adj had, hac])
  have heq : p₁ = p₂ :=
    congrArg Subtype.val ((hG.subsingleton_path a c).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
  have hsupp : p₁.support = p₂.support := congrArg Walk.support heq
  dsimp only [p₁, p₂, Walk.support_cons, Walk.support_nil] at hsupp
  injection hsupp with _ htail
  injection htail with hbd_eq _
  exact hbd hbd_eq

private instance instDecidableRelPathGraph (k : ℕ) : DecidableRel (pathGraph k).Adj :=
  fun u v ↦ decidable_of_bool (u.val + 1 == v.val || v.val + 1 == u.val)
    (by simp only [Bool.or_eq_true, beq_iff_eq]; exact pathGraph_adj.symm)

private def k1JoinK2IsoPathGraphThree :
    k1JoinKnSubOne 3 ⟨0, by omega⟩ ≃g pathGraph 3 where
  toEquiv :=
    { toFun := fun
        | .inl _ => 0
        | .inr ⟨0, _⟩ => 1
        | .inr ⟨1, _⟩ => 2
        | .inr ⟨n + 2, h⟩ => absurd h (by omega)
      invFun := fun
        | ⟨0, _⟩ => .inl 0
        | ⟨1, _⟩ => .inr ⟨0, by omega⟩
        | ⟨2, _⟩ => .inr ⟨1, by omega⟩
        | ⟨n + 3, h⟩ => absurd h (by omega)
      left_inv := fun
        | .inl ⟨0, _⟩ => rfl
        | .inl ⟨n + 1, h⟩ => absurd h (by omega)
        | .inr ⟨0, _⟩ => rfl
        | .inr ⟨1, _⟩ => rfl
        | .inr ⟨n + 2, h⟩ => absurd h (by omega)
      right_inv := fun
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
        | ⟨n + 3, h⟩ => absurd h (by omega) }
  map_rel_iff' {a b} := by
    (rcases a with ⟨_ | a, ha⟩ | ⟨_ | _ | a, ha⟩ <;>
      rcases b with ⟨_ | b, hb⟩ | ⟨_ | _ | b, hb⟩ <;>
      try omega)
    all_goals
      simp only [Equiv.coe_fn_mk, k1JoinKnSubOne_adj_inl_inl, k1JoinKnSubOne_adj_inl_inr,
        k1JoinKnSubOne_adj_inr_inl, k1JoinKnSubOne_adj_inr_inr, pathGraph_adj, ne_eq,
        Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
      constructor <;> intro h <;> first | exact False.elim h | trivial

private lemma nonempty_iso_pathGraph_three_of_iso_k1Join {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn : n = 3) (y : Fin (n - 1)) (e : G ≃g k1JoinKnSubOne n y) :
    Nonempty (G ≃g pathGraph n) := by
  subst hn
  exact ⟨(e.trans (k1JoinKnSubOneIsoZero (by omega))).trans k1JoinK2IsoPathGraphThree⟩

private lemma coalitionNumber_pathGraph_of_le_four {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (pathGraph k).coalitionNumber = k := by
  have hdec : ∀ m : ℕ, (∀ x : Fin m,
      (pathGraph m).IsDominatingSet (({x} : Finset (Fin m)) : Set (Fin m)) ∨
      ∃ y : Fin m, (pathGraph m).IsCoalition
        (({x} : Finset (Fin m)) : Set (Fin m))
        (({y} : Finset (Fin m)) : Set (Fin m))) →
      (pathGraph m).IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset (Fin m))) := by
    intro m hm
    refine ⟨fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      rcases hm x with hdom | ⟨y, hcoal⟩
      · exact absurd hdom hnA
      · exact ⟨{y}, Finpartition.mem_bot_iff.mpr ⟨y, Finset.mem_univ y, rfl⟩, hcoal⟩
    · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      simp
  have hpart :
      (pathGraph k).IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset (Fin k))) := by
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
    · exact hdec 1 (by decide)
    · exact hdec 2 (by decide)
    · exact hdec 3 (by decide)
    · exact hdec 4 (by decide)
  refine le_antisymm ((pathGraph k).coalitionNumber_le_card.trans_eq (by simp)) ?_
  simpa [Finpartition.card_bot] using card_le_coalitionNumber_of_isCoalitionPartition hpart

end Helpers

/-! ### 2. Graphs with Minimum Degree Zero and Maximum Coalition Number -/

section MinDegreeZero

/-- A nonempty finite graph $G$ of order $n$ with $\delta(G) = 0$ satisfies $\mathcal{C}(G) = n$
if and only if $G \cong K_1 \cup K_{n-1}$. -/
theorem coalitionNumber_eq_card_iff_of_minDegree_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : G.minDegree = 0) :
    G.coalitionNumber = Fintype.card V ↔
      Nonempty (G ≃g
        ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card V - 1))))) := by
  classical
  let H : SimpleGraph (Fin 1 ⊕ Fin (Fintype.card V - 1)) :=
    (⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card V - 1)))
  have hcardV : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcardH : Fintype.card (Fin 1 ⊕ Fin (Fintype.card V - 1)) = Fintype.card V := by
    simp [Nat.add_sub_of_le hcardV]
  constructor
  · intro hcoal
    obtain ⟨x, hx⟩ := G.minDegree_eq_zero_iff.mp hδ
    have hadj_clique : ∀ u w : V, u ≠ x → w ≠ x → u ≠ w → G.Adj u w := by
      intro u w hux hwx huw
      have hu_not_univ : ¬ G.IsUniversal u := fun hu ↦ hx u (hu hux).symm
      obtain ⟨v, hvu, _, hdom⟩ :=
        (coalitionNumber_eq_card_iff_forall_not_isUniversal G).mp hcoal u hu_not_univ
      have hvx : v = x := by
        by_contra hvx
        rcases hdom x hux.symm (Ne.symm hvx) with h1 | h2
        · exact hx u h1.symm
        · exact hx v h2.symm
      subst hvx
      rcases hdom w huw.symm hwx with h1 | h2
      · exact h1
      · exact absurd h2 (hx w)
    let S : Finset V := Finset.univ.erase x
    have hScard : S.card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    let eS : S ≃ Fin (Fintype.card V - 1) := S.equivFinOfCardEq hScard
    have hne_x : ∀ i : Fin (Fintype.card V - 1), (eS.symm i).1 ≠ x := fun i ↦ by
      have hi : (eS.symm i).1 ∈ Finset.univ.erase x := (eS.symm i).2
      exact (Finset.mem_erase.mp hi).1
    let f : Fin 1 ⊕ Fin (Fintype.card V - 1) → V
      | .inl _ => x
      | .inr i => (eS.symm i).1
    let g : V → Fin 1 ⊕ Fin (Fintype.card V - 1) := fun z ↦
      if hz : z = x then .inl 0 else .inr (eS ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩⟩)
    refine ⟨SimpleGraph.Iso.symm
      { toFun := f
        invFun := g
        left_inv := fun a ↦ by
          rcases a with i | i
          · rw [Subsingleton.elim i 0]
            dsimp only [f, g]
            split_ifs with h
            · rfl
            · exact absurd rfl h
          · dsimp only [f, g]
            split_ifs with h
            · exact absurd h (hne_x i)
            · simp
        right_inv := fun z ↦ by
          by_cases hz : z = x
          · dsimp only [g]
            split_ifs
            dsimp only [f]
            exact hz.symm
          · dsimp only [g]
            split_ifs
            dsimp only [f]
            simp
        map_rel_iff' := fun {a b} ↦ by
          rcases a with i | i <;> rcases b with j | j
          · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
            simp [f]
          · simp [f, hx (eS.symm j).1]
          · simp [f, adj_comm, hx (eS.symm i).1]
          · simp only [sum_adj_inr, top_adj, ne_eq, f]
            refine ⟨fun h1 hij ↦ G.ne_of_adj h1 (congrArg (fun k ↦ (eS.symm k).1) hij),
              fun h2 ↦ hadj_clique _ _ (hne_x i) (hne_x j) fun hEq ↦
                h2 (eS.symm.injective (Subtype.ext hEq))⟩ }⟩
  · rintro ⟨e⟩
    rw [e.coalitionNumber_eq]
    change H.coalitionNumber = Fintype.card V
    refine ((coalitionNumber_eq_card_iff_forall_not_isUniversal H).mpr fun a ha ↦ ?_).trans hcardH
    rcases a with i | j
    · rw [Subsingleton.elim i 0] at ha ⊢
      have hex : ∃ j : Fin (Fintype.card V - 1), True := by
        by_contra hnone
        push Not at hnone
        apply ha
        intro b hne
        rcases b with i' | j'
        · exact absurd (congrArg Sum.inl (Subsingleton.elim 0 i')) hne
        · exact False.elim (hnone j')
      obtain ⟨j, _⟩ := hex
      refine ⟨.inr j, Sum.inr_ne_inl, fun huniv ↦ ?_, fun w hw0 hwj ↦ ?_⟩
      · exact not_adj_sum_inl_inr (0 : Fin 1) j (huniv Sum.inr_ne_inl).symm
      · rcases w with i' | k
        · exact absurd (congrArg Sum.inl (Subsingleton.elim i' 0)) hw0
        · refine Or.inr ?_
          rw [sum_adj_inr, top_adj]
          exact fun hjk ↦ hwj (congrArg Sum.inr hjk.symm)
    · refine ⟨.inl 0, Sum.inl_ne_inr, fun huniv ↦ ?_, fun w hwj hw0 ↦ ?_⟩
      · exact not_adj_sum_inl_inr (0 : Fin 1) j (huniv Sum.inl_ne_inr)
      · rcases w with i' | k
        · exact absurd (congrArg Sum.inl (Subsingleton.elim i' 0)) hw0
        · refine Or.inl ?_
          rw [sum_adj_inr, top_adj]
          exact fun hjk ↦ hwj (congrArg Sum.inr hjk.symm)

end MinDegreeZero

/-! ### 3. Graphs with Minimum Degree One and Maximum Coalition Number -/

section MinDegreeOne

/-- A finite graph $G$ with $\delta(G) = 1$ and no universal vertex satisfies
$\mathcal{C}(G) = |V(G)|$ if and only if $G \in \mathcal{F}_1$. -/
theorem coalitionNumber_eq_card_iff_of_minDegree_eq_one_of_not_isUniversal {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : G.minDegree = 1)
    (huniv : ∀ v : V, ¬ G.IsUniversal v) :
    G.coalitionNumber = Fintype.card V ↔ InFamilyF1 G := by
  classical
  constructor
  · intro hcoal
    have hnonempty : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
      have := G.minDegree_of_subsingleton
      omega
    obtain ⟨x, hxdeg⟩ := G.exists_minimal_degree_vertex
    have hx1 : G.degree x = 1 := hxdeg.symm.trans hδ
    obtain ⟨y, hxN⟩ := isLeaf_iff_exists_neighborSet_eq_singleton.mp
      (isLeaf_iff_degree_eq_one.mpr hx1)
    have hadj_x_iff : ∀ z : V, G.Adj x z ↔ z = y := fun z ↦ by
      change z ∈ G.neighborSet x ↔ z ∈ ({y} : Set V)
      rw [hxN]
    have hxy_adj : G.Adj x y := (hadj_x_iff y).mpr rfl
    have hxy : x ≠ y := G.ne_of_adj hxy_adj
    have hex_w : ∃ w : V, y ≠ w ∧ ¬ G.Adj y w := by
      have hy := huniv y
      simp only [IsUniversal, not_forall] at hy
      obtain ⟨w, hyw, hn⟩ := hy
      exact ⟨w, hyw, hn⟩
    obtain ⟨w, hyw, hn_yw⟩ := hex_w
    have hxw : x ≠ w := fun h ↦ hn_yw (h ▸ hxy_adj.symm)
    have hn_xw : ¬ G.Adj x w := fun h ↦ hyw ((hadj_x_iff w).mp h).symm
    have hdisj_w : Disjoint ({x, y, w} : Set V) (G.neighborSet w) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1
      change G.Adj w u at hu2
      rcases hu1 with rfl | rfl | rfl
      · exact hn_xw hu2.symm
      · exact hn_yw hu2.symm
      · exact G.ne_of_adj hu2 rfl
    have huniv_w : ({x, y, w} : Set V) ∪ G.neighborSet w = Set.univ := by
      ext v
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet,
        Set.mem_univ, iff_true]
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨hvx, hvy, hvw⟩, hn_wv⟩ := hnot
      obtain ⟨z, hzv, _, hdom⟩ :=
        (coalitionNumber_eq_card_iff_forall_not_isUniversal G).mp hcoal v (huniv v)
      have hzx : z ≠ x := by
        rintro rfl
        rcases hdom w hvw.symm hxw.symm with h1 | h2
        · exact hn_wv h1.symm
        · exact hn_xw h2
      have hzy : z ≠ y := by
        rintro rfl
        rcases hdom w hvw.symm hyw.symm with h1 | h2
        · exact hn_wv h1.symm
        · exact hn_yw h2
      rcases hdom x hvx.symm hzx.symm with h1 | h2
      · exact hvy ((hadj_x_iff v).mp h1.symm)
      · exact hzy ((hadj_x_iff z).mp h2.symm)
    let P : Set V := {p ∈ G.neighborSet w | ∀ u ∈ G.neighborSet w, u ≠ p → G.Adj p u}
    let Q : Set V := G.neighborSet w \ P
    have hPsub : P ⊆ G.neighborSet w := fun _ hp ↦ hp.1
    have hPQ_union : P ∪ Q = G.neighborSet w := Set.union_sdiff_cancel hPsub
    have hQ_not_all : ∀ q ∈ Q, ∃ q' ∈ Q, q' ≠ q ∧ ¬ G.Adj q q' := by
      intro q hq
      obtain ⟨hqw, hqnP⟩ := hq
      simp only [P, Set.mem_sep_iff, not_and, not_forall] at hqnP
      obtain ⟨q', hq'w, hq'q, hn_qq'⟩ := hqnP hqw
      have hq'nP : q' ∉ P := fun hq'P ↦ hn_qq' (hq'P.2 q hqw hq'q.symm).symm
      exact ⟨q', ⟨hq'w, hq'nP⟩, hq'q, hn_qq'⟩
    refine ⟨x, y, w, P, Q, hxy, hxw, hyw, hdisj_w.mono_right hPsub,
      hdisj_w.mono_right Set.sdiff_subset, Set.disjoint_sdiff_right, ?_, ?_, ?_, hxN,
      hPQ_union.symm, ?_, ?_, hQ_not_all⟩
    · rw [Set.union_assoc, hPQ_union, huniv_w]
    · rw [hPQ_union]
      have hdegw : 1 ≤ G.degree w := hδ ▸ G.minDegree_le_degree w
      rw [← card_neighborFinset_eq_degree, Finset.one_le_card] at hdegw
      obtain ⟨u, hu⟩ := hdegw
      exact ⟨u, (mem_neighborFinset G w u).mp hu⟩
    · rintro ⟨q, hq⟩
      obtain ⟨q', hq', hne, _⟩ := hQ_not_all q hq
      exact ⟨q, hq, q', hq', hne.symm⟩
    · intro p hp u hu hup
      exact hp.2 u (hPQ_union ▸ hu) hup
    · intro q hq
      obtain ⟨q', hq', hq'q, hn_qq'⟩ := hQ_not_all q hq
      have hqw : q ∈ G.neighborSet w := hq.1
      have hq'w : q' ∈ G.neighborSet w := hq'.1
      have hqx : q ≠ x := fun h ↦ Set.disjoint_left.mp hdisj_w (by simp [h]) hqw
      have hqy : q ≠ y := fun h ↦ Set.disjoint_left.mp hdisj_w (by simp [h]) hqw
      have hq'x : q' ≠ x := fun h ↦ Set.disjoint_left.mp hdisj_w (by simp [h]) hq'w
      obtain ⟨z, hzq', _, hdom⟩ :=
        (coalitionNumber_eq_card_iff_forall_not_isUniversal G).mp hcoal q' (huniv q')
      have hzx : z ≠ x := by
        rintro rfl
        rcases hdom q hq'q.symm hqx with h1 | h2
        · exact hn_qq' h1.symm
        · exact hqy ((hadj_x_iff q).mp h2)
      have hzy : z = y := by
        by_contra hzy
        rcases hdom x hq'x.symm hzx.symm with h1 | h2
        · have hq'y : q' ≠ y := fun h ↦ Set.disjoint_left.mp hdisj_w (by simp [h]) hq'w
          exact hq'y ((hadj_x_iff q').mp h1.symm)
        · exact hzy ((hadj_x_iff z).mp h2.symm)
      subst hzy
      rcases hdom q hq'q.symm hqy with h1 | h2
      · exact absurd h1.symm hn_qq'
      · exact h2
  · intro hF1
    obtain ⟨x, y, w, P, Q, hxy, hxw, hyw, hdP, hdQ, _, hunivSet, _, _, hxN, hwN, hP, hQ, _⟩ :=
      hF1
    have hxy_adj : G.Adj x y := by
      change y ∈ G.neighborSet x
      rw [hxN]
      exact Set.mem_singleton y
    have hw_adj : ∀ u ∈ P ∪ Q, G.Adj w u := fun u hu ↦ by
      change u ∈ G.neighborSet w
      rwa [hwN]
    have hmem_univ : ∀ z : V, z = x ∨ z = y ∨ z = w ∨ z ∈ P ∨ z ∈ Q := fun z ↦ by
      have hz : z ∈ ({x, y, w} : Set V) ∪ P ∪ Q := hunivSet.symm ▸ Set.mem_univ z
      rcases hz with ((rfl | rfl | rfl) | hzP) | hzQ
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hzP)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hzQ)))
    refine (coalitionNumber_eq_card_iff_forall_not_isUniversal G).mpr fun u _ ↦ ?_
    rcases hmem_univ u with rfl | rfl | rfl | huP | huQ
    · refine ⟨w, hxw.symm, huniv w, fun z hzx hzw ↦ ?_⟩
      rcases hmem_univ z with rfl | rfl | rfl | hzP | hzQ
      · exact absurd rfl hzx
      · exact Or.inl hxy_adj
      · exact absurd rfl hzw
      · exact Or.inr (hw_adj z (Or.inl hzP))
      · exact Or.inr (hw_adj z (Or.inr hzQ))
    · refine ⟨w, hyw.symm, huniv w, fun z hzy hzw ↦ ?_⟩
      rcases hmem_univ z with rfl | rfl | rfl | hzP | hzQ
      · exact Or.inl hxy_adj.symm
      · exact absurd rfl hzy
      · exact absurd rfl hzw
      · exact Or.inr (hw_adj z (Or.inl hzP))
      · exact Or.inr (hw_adj z (Or.inr hzQ))
    · refine ⟨x, hxw, huniv x, fun z hzw hzx ↦ ?_⟩
      rcases hmem_univ z with rfl | rfl | rfl | hzP | hzQ
      · exact absurd rfl hzx
      · exact Or.inr hxy_adj
      · exact absurd rfl hzw
      · exact Or.inl (hw_adj z (Or.inl hzP))
      · exact Or.inl (hw_adj z (Or.inr hzQ))
    · have hux : u ≠ x := fun h ↦ Set.disjoint_left.mp hdP (by simp [h]) huP
      refine ⟨x, hux.symm, huniv x, fun z hzu hzx ↦ ?_⟩
      rcases hmem_univ z with rfl | rfl | rfl | hzP | hzQ
      · exact absurd rfl hzx
      · exact Or.inr hxy_adj
      · exact Or.inl (hw_adj u (Or.inl huP)).symm
      · exact Or.inl (hP u huP z (Or.inl hzP) hzu)
      · exact Or.inl (hP u huP z (Or.inr hzQ) hzu)
    · have huy : u ≠ y := fun h ↦ Set.disjoint_left.mp hdQ (by simp [h]) huQ
      refine ⟨y, huy.symm, huniv y, fun z hzu hzy ↦ ?_⟩
      rcases hmem_univ z with rfl | rfl | rfl | hzP | hzQ
      · exact Or.inr hxy_adj.symm
      · exact absurd rfl hzy
      · exact Or.inl (hw_adj u (Or.inr huQ)).symm
      · exact Or.inl (hP z hzP u (Or.inr huQ) hzu.symm).symm
      · exact Or.inr (hQ z hzQ)

/-- A finite graph $G$ of order $n \ge 3$ with $\delta(G) = 1$ and a unique universal vertex
satisfies $\mathcal{C}(G) = n$ if and only if $G$ is obtained from $K_1 \cup K_{n-1}$ by adding a
single bridge edge. -/
theorem coalitionNumber_eq_card_iff_of_minDegree_eq_one_of_existsUnique_isUniversal {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hδ : G.minDegree = 1) (huniv : ∃! v : V, G.IsUniversal v) :
    G.coalitionNumber = Fintype.card V ↔
      ∃ y : Fin (Fintype.card V - 1), Nonempty (G ≃g k1JoinKnSubOne (Fintype.card V) y) := by
  classical
  constructor
  · intro hcoal
    have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv_univ, hv_uniq⟩ := huniv
    obtain ⟨u, hudeg⟩ := G.exists_minimal_degree_vertex
    have hu1 : G.degree u = 1 := hudeg.symm.trans hδ
    have huv : u ≠ v := by
      intro h
      have hdv : G.degree v = Fintype.card V - 1 := (G.degree_eq_card_sub_one v).mpr hv_univ
      rw [h] at hu1
      omega
    have huv_adj : G.Adj u v := (hv_univ huv.symm).symm
    have hu_leaf : G.IsLeaf u := isLeaf_iff_degree_eq_one.mpr hu1
    have hadj_u_iff : ∀ z : V, G.Adj u z ↔ z = v := fun z ↦
      ⟨fun h ↦ hu_leaf.eq_of_adj h huv_adj, fun h ↦ h ▸ huv_adj⟩
    have hadj_compl_u : ∀ x₁ x₂ : V, x₁ ≠ u → x₂ ≠ u → x₁ ≠ x₂ → G.Adj x₁ x₂ := by
      intro x₁ x₂ hx₁u hx₂u hx₁₂
      by_cases hx₁v : x₁ = v
      · exact hx₁v ▸ hv_univ (hx₁v ▸ hx₁₂)
      · by_cases hx₂v : x₂ = v
        · exact (hx₂v ▸ hv_univ (hx₂v ▸ hx₁₂.symm)).symm
        · have hx₁_not_univ : ¬ G.IsUniversal x₁ := fun h ↦ hx₁v (hv_uniq x₁ h)
          obtain ⟨p, hpx₁, hp_not_univ, hdom⟩ :=
            (coalitionNumber_eq_card_iff_forall_not_isUniversal G).mp hcoal x₁ hx₁_not_univ
          have hpv : p ≠ v := fun h ↦ hp_not_univ (h ▸ hv_univ)
          have hpu : p = u := by
            by_contra hpu
            rcases hdom u hx₁u.symm (Ne.symm hpu) with h1 | h2
            · exact hx₁v ((hadj_u_iff x₁).mp h1.symm)
            · exact hpv ((hadj_u_iff p).mp h2.symm)
          subst hpu
          rcases hdom x₂ hx₁₂.symm hx₂u with h1 | h2
          · exact h1
          · exact absurd ((hadj_u_iff x₂).mp h2) hx₂v
    let S : Finset V := (Finset.univ.erase u).erase v
    have hScard : S.card = Fintype.card V - 2 := by
      have hv_in : v ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ]
      omega
    let eS : S ≃ Fin (Fintype.card V - 2) := S.equivFinOfCardEq hScard
    have hs_ne : ∀ s : S, s.1 ≠ v ∧ s.1 ≠ u := fun s ↦ by
      have hs' : s.1 ∈ (Finset.univ.erase u).erase v := s.2
      exact ⟨(Finset.mem_erase.mp hs').1, (Finset.mem_erase.mp (Finset.mem_erase.mp hs').2).1⟩
    let y₀ : Fin (Fintype.card V - 1) := ⟨0, by omega⟩
    let f : Fin 1 ⊕ Fin (Fintype.card V - 1) → V
      | .inl _ => u
      | .inr i => if hi : i.val = 0 then v else (eS.symm ⟨i.val - 1, by omega⟩).1
    let g : V → Fin 1 ⊕ Fin (Fintype.card V - 1) := fun z ↦
      if hzu : z = u then .inl 0
      else if hzv : z = v then .inr y₀
      else .inr ⟨(eS ⟨z, Finset.mem_erase.mpr
        ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩⟩).val + 1, by omega⟩
    have hf_ne_u : ∀ i : Fin (Fintype.card V - 1), f (.inr i) ≠ u := by
      intro i
      dsimp only [f]
      split_ifs with hi
      · exact huv.symm
      · exact (hs_ne (eS.symm ⟨i.val - 1, by omega⟩)).2
    have hf_eq_v_iff : ∀ i : Fin (Fintype.card V - 1), f (.inr i) = v ↔ i = y₀ := by
      intro i
      dsimp only [f]
      split_ifs with hi
      · exact ⟨fun _ ↦ Fin.ext hi, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (hs_ne (eS.symm ⟨i.val - 1, by omega⟩)).1,
          fun h ↦ absurd (congrArg Fin.val h) hi⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      rcases a with i | i <;> rcases b with j | j
      · exact congrArg Sum.inl (Subsingleton.elim i j)
      · exact absurd hab.symm (hf_ne_u j)
      · exact absurd hab (hf_ne_u i)
      · dsimp only [f] at hab
        split_ifs at hab with hi hj hj
        · exact congrArg Sum.inr (Fin.ext (hi.trans hj.symm))
        · exact absurd hab.symm (hs_ne (eS.symm ⟨j.val - 1, by omega⟩)).1
        · exact absurd hab (hs_ne (eS.symm ⟨i.val - 1, by omega⟩)).1
        · have hsub := congrArg Fin.val (eS.symm.injective (Subtype.ext hab))
          dsimp only at hsub
          exact congrArg Sum.inr (Fin.ext (by omega))
    refine ⟨y₀, ⟨SimpleGraph.Iso.symm
      { toFun := f
        invFun := g
        left_inv := fun a ↦ by
          rcases a with i | i
          · rw [Subsingleton.elim i 0]
            dsimp only [f, g]
            split_ifs with h
            · rfl
            · exact absurd rfl h
          · dsimp only [f]
            split_ifs with hi
            · dsimp only [g]
              split_ifs with h1 h2
              · exact absurd h1 huv.symm
              · exact congrArg Sum.inr (Fin.ext hi.symm)
              · exact absurd rfl h2
            · set s := eS.symm ⟨i.val - 1, by omega⟩
              dsimp only [g]
              split_ifs with h1 h2
              · exact absurd h1 (hs_ne s).2
              · exact absurd h2 (hs_ne s).1
              · simp only [Sum.inr.injEq]
                apply Fin.ext
                dsimp only
                have hs_eq : (⟨s.1, Finset.mem_erase.mpr
                    ⟨(hs_ne s).1, Finset.mem_erase.mpr ⟨(hs_ne s).2, Finset.mem_univ s.1⟩⟩⟩ : S) =
                    s := Subtype.ext rfl
                rw [hs_eq, Equiv.apply_symm_apply]
                dsimp only [s]
                omega
        right_inv := fun z ↦ by
          by_cases hzu : z = u
          · dsimp only [g]
            split_ifs
            dsimp only [f]
            exact hzu.symm
          · by_cases hzv : z = v
            · dsimp only [g]
              split_ifs
              dsimp only [f]
              rw [dite_eq_left rfl]
              exact hzv.symm
            · dsimp only [g]
              split_ifs
              dsimp only [f]
              rw [dite_eq_right (Nat.succ_ne_zero _)]
              have heq : (⟨(eS ⟨z, Finset.mem_erase.mpr
                    ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩⟩).val + 1 - 1,
                    by omega⟩ : Fin (Fintype.card V - 2)) =
                    eS ⟨z, Finset.mem_erase.mpr
                      ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩⟩ :=
                  Fin.ext (Nat.add_sub_cancel _ 1)
              rw [heq, Equiv.symm_apply_apply]
        map_rel_iff' := fun {a b} ↦ by
          rcases a with i | i <;> rcases b with j | j
          · simp [f]
          · rw [k1JoinKnSubOne_adj_inl_inr, ← hf_eq_v_iff j]
            exact hadj_u_iff (f (.inr j))
          · rw [k1JoinKnSubOne_adj_inr_inl, ← hf_eq_v_iff i, adj_comm]
            exact hadj_u_iff (f (.inr i))
          · rw [k1JoinKnSubOne_adj_inr_inr]
            refine ⟨fun hadj hEq ↦ G.ne_of_adj hadj (congrArg (fun x ↦ f (.inr x)) hEq),
              fun hij ↦ hadj_compl_u _ _ (hf_ne_u i) (hf_ne_u j)
                (fun hEq ↦ hij (Sum.inr.inj (hf_inj hEq)))⟩ }⟩⟩
  · rintro ⟨y, ⟨e⟩⟩
    let H := k1JoinKnSubOne (Fintype.card V) y
    have hcardH : Fintype.card (Fin 1 ⊕ Fin (Fintype.card V - 1)) = Fintype.card V := by
      simp [Nat.add_sub_of_le (by omega : 1 ≤ Fintype.card V)]
    have hy_univ : H.IsUniversal (.inr y) := by
      intro b hne
      rcases b with i | z
      · rw [Subsingleton.elim i 0]
        exact (k1JoinKnSubOne_adj_inr_inl (Fintype.card V) y y 0).mpr rfl
      · exact (k1JoinKnSubOne_adj_inr_inr (Fintype.card V) y y z).mpr
          fun h ↦ hne (congrArg Sum.inr h)
    rw [e.coalitionNumber_eq]
    change H.coalitionNumber = Fintype.card V
    refine ((coalitionNumber_eq_card_iff_forall_not_isUniversal H).mpr fun a ha ↦ ?_).trans hcardH
    rcases a with i | z
    · rw [Subsingleton.elim i 0] at ha ⊢
      let z : Fin (Fintype.card V - 1) :=
        if y.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hzy : z ≠ y := by
        dsimp only [z]
        split_ifs with hy0
        · exact fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
        · exact fun h ↦ hy0 (congrArg Fin.val h).symm
      refine ⟨.inr z, Sum.inr_ne_inl, fun huniv_z ↦ ?_, fun w hw0 hwz ↦ ?_⟩
      · have hadj : H.Adj (.inr z) (.inl 0) := huniv_z Sum.inr_ne_inl
        exact hzy ((k1JoinKnSubOne_adj_inr_inl (Fintype.card V) y z 0).mp hadj)
      · rcases w with i' | z'
        · exact absurd (congrArg Sum.inl (Subsingleton.elim i' 0)) hw0
        · refine Or.inr ?_
          rw [k1JoinKnSubOne_adj_inr_inr]
          exact fun h ↦ hwz (congrArg Sum.inr h.symm)
    · have hzy : z ≠ y := fun h ↦ ha (h ▸ hy_univ)
      refine ⟨.inl 0, Sum.inl_ne_inr, fun huniv_0 ↦ ?_, fun w hwz hw0 ↦ ?_⟩
      · have hadj : H.Adj (.inl 0) (.inr z) := huniv_0 Sum.inl_ne_inr
        exact hzy ((k1JoinKnSubOne_adj_inl_inr (Fintype.card V) y 0 z).mp hadj)
      · rcases w with i' | z'
        · exact absurd (congrArg Sum.inl (Subsingleton.elim i' 0)) hw0
        · refine Or.inl ?_
          rw [k1JoinKnSubOne_adj_inr_inr]
          exact fun h ↦ hwz (congrArg Sum.inr h.symm)

end MinDegreeOne

/-! ### 4. Characterization of Trees with Maximum Coalition Number -/

section Trees

/-- A finite tree $T$ of order $n$ satisfies $\mathcal{C}(T) = n$ if and only if $n \le 4$ and
$T \cong P_n$. -/
theorem IsTree.coalitionNumber_eq_card_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.coalitionNumber = Fintype.card V ↔
      Fintype.card V ≤ 4 ∧ Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  classical
  have hnonempty : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  constructor
  · intro hcoal
    by_cases hn2 : Fintype.card V ≤ 2
    · refine ⟨by omega, hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ ?_⟩
      have hlt := T.degree_lt_card_verts v
      omega
    · have hn3 : 3 ≤ Fintype.card V := by omega
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hδ : T.minDegree = 1 := hT.minDegree_eq_one_of_nontrivial
      by_cases hex_univ : ∃ v : V, T.IsUniversal v
      · obtain ⟨v, hv_univ⟩ := hex_univ
        have huniv : ∃! v : V, T.IsUniversal v := by
          refine ⟨v, hv_univ, fun w hw_univ ↦ ?_⟩
          by_contra hwv
          have hcard_er : 1 ≤ ((Finset.univ.erase v).erase w).card := by
            have hw_in : w ∈ Finset.univ.erase v :=
              Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
            rw [Finset.card_erase_of_mem hw_in, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ]
            omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_er
          have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
          have hzv : z ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          exact not_triangle_of_isAcyclic hT.isAcyclic
            (hv_univ (Ne.symm hwv)) (hw_univ hzw.symm) (hv_univ hzv.symm)
        obtain ⟨y, ⟨e⟩⟩ :=
          (coalitionNumber_eq_card_iff_of_minDegree_eq_one_of_existsUnique_isUniversal
            T hn3 hδ huniv).mp hcoal
        have hacyc_k : (k1JoinKnSubOne (Fintype.card V) y).IsAcyclic :=
          (e.isAcyclic_iff.mp hT.isAcyclic)
        have hn_le3 : Fintype.card V ≤ 3 := by
          by_contra hn4
          let a : Fin (Fintype.card V - 1) := ⟨0, by omega⟩
          let b : Fin (Fintype.card V - 1) := ⟨1, by omega⟩
          let c : Fin (Fintype.card V - 1) := ⟨2, by omega⟩
          have hab : (k1JoinKnSubOne (Fintype.card V) y).Adj (.inr a) (.inr b) :=
            (k1JoinKnSubOne_adj_inr_inr _ _ _ _).mpr (Fin.ne_of_val_ne Nat.zero_ne_one)
          have hbc : (k1JoinKnSubOne (Fintype.card V) y).Adj (.inr b) (.inr c) :=
            (k1JoinKnSubOne_adj_inr_inr _ _ _ _).mpr (Fin.ne_of_val_ne (by omega : (1 : ℕ) ≠ 2))
          have hac : (k1JoinKnSubOne (Fintype.card V) y).Adj (.inr a) (.inr c) :=
            (k1JoinKnSubOne_adj_inr_inr _ _ _ _).mpr (Fin.ne_of_val_ne (by omega : (0 : ℕ) ≠ 2))
          exact not_triangle_of_isAcyclic hacyc_k hab hbc hac
        exact ⟨by omega, nonempty_iso_pathGraph_three_of_iso_k1Join (by omega) y e⟩
      · push Not at hex_univ
        have hF1 : InFamilyF1 T :=
          (coalitionNumber_eq_card_iff_of_minDegree_eq_one_of_not_isUniversal
            T hδ hex_univ).mp hcoal
        obtain ⟨x, y, w, P, Q, hxy, hxw, hyw, hdP, hdQ, _, hunivSet, hne, hQ2, hxN, hwN,
          hP, hQ, _⟩ := hF1
        have hQ_empty : Q = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro q hq
          obtain ⟨q₁, hq₁, q₂, hq₂, hne12⟩ := hQ2 ⟨q, hq⟩
          have hwq₁ : T.Adj w q₁ := by
            change q₁ ∈ T.neighborSet w
            rw [hwN]
            exact Or.inr hq₁
          have hwq₂ : T.Adj w q₂ := by
            change q₂ ∈ T.neighborSet w
            rw [hwN]
            exact Or.inr hq₂
          exact not_four_cycle_of_isAcyclic hT.isAcyclic hyw hne12
            (hQ q₁ hq₁) hwq₁.symm hwq₂ (hQ q₂ hq₂)
        have hP_ne : P.Nonempty := by
          simpa [hQ_empty] using hne
        obtain ⟨p, hp⟩ := hP_ne
        have hP_uniq : ∀ p' ∈ P, p' = p := by
          intro p' hp'
          by_contra hne_p
          have hwp : T.Adj w p := by
            change p ∈ T.neighborSet w
            rw [hwN]
            exact Or.inl hp
          have hwp' : T.Adj w p' := by
            change p' ∈ T.neighborSet w
            rw [hwN]
            exact Or.inl hp'
          exact not_triangle_of_isAcyclic hT.isAcyclic hwp
            (hP p hp p' (Or.inl hp') hne_p) hwp'
        have huniv_four : ∀ z : V, z = x ∨ z = y ∨ z = w ∨ z = p := fun z ↦ by
          have hz : z ∈ ({x, y, w} : Set V) ∪ P ∪ Q := hunivSet.symm ▸ Set.mem_univ z
          rw [hQ_empty, Set.union_empty] at hz
          rcases hz with (rfl | rfl | rfl) | hzP
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (hP_uniq z hzP)))
        have hcard4 : Fintype.card V ≤ 4 := by
          have hsub : (Finset.univ : Finset V) ⊆ {x, y, w, p} := fun z _ ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact huniv_four z
          have hc1 : ({x, y, w, p} : Finset V).card ≤ 4 := by
            calc ({x, y, w, p} : Finset V).card
                ≤ ({y, w, p} : Finset V).card + 1 := Finset.card_insert_le x _
              _ ≤ (({w, p} : Finset V).card + 1) + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le y _) 1
              _ ≤ ((({p} : Finset V).card + 1) + 1) + 1 :=
                  Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le w _) 1) 1
              _ = 4 := by simp
          exact (Finset.card_univ.symm.trans_le (Finset.card_le_card hsub)).trans hc1
        have hpy : p ≠ y := fun h ↦ Set.disjoint_left.mp hdP (by simp [h]) hp
        have hn_yw : ¬ T.Adj y w := by
          intro hadj
          have hy_in : y ∈ P ∪ Q := hwN ▸ hadj.symm
          rw [hQ_empty, Set.union_empty] at hy_in
          exact Set.disjoint_left.mp hdP (by simp) hy_in
        have hn_xp : ¬ T.Adj x p := by
          intro hadj
          have hp_in : p ∈ ({y} : Set V) := hxN ▸ hadj
          exact hpy (Set.mem_singleton_iff.mp hp_in)
        have hdeg2 : ∀ u : V, T.degree u ≤ 2 := fun u ↦ by
          rw [← card_neighborFinset_eq_degree]
          rcases huniv_four u with hu | hu | hu | hu <;> rw [hu]
          · have hsub : T.neighborFinset x ⊆ {y} := fun z hz ↦ by
              have hzN : z ∈ ({y} : Set V) := hxN ▸ (mem_neighborFinset T x z).mp hz
              exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp hzN)
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hsub : T.neighborFinset y ⊆ {x, p} := fun z hz ↦ by
              have hadj : T.Adj y z := (mem_neighborFinset T y z).mp hz
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases huniv_four z with hz' | hz' | hz' | hz'
              · exact Or.inl hz'
              · exact False.elim (T.ne_of_adj (hz' ▸ hadj) rfl)
              · exact absurd (hz' ▸ hadj) hn_yw
              · exact Or.inr hz'
            exact (Finset.card_le_card hsub).trans
              ((Finset.card_insert_le x {p}).trans (by simp))
          · have hsub : T.neighborFinset w ⊆ {p} := fun z hz ↦ by
              have hzN : z ∈ P ∪ Q := hwN ▸ (mem_neighborFinset T w z).mp hz
              rw [hQ_empty, Set.union_empty] at hzN
              exact Finset.mem_singleton.mpr (hP_uniq z hzN)
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hsub : T.neighborFinset p ⊆ {y, w} := fun z hz ↦ by
              have hadj : T.Adj p z := (mem_neighborFinset T p z).mp hz
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases huniv_four z with hz' | hz' | hz' | hz'
              · exact absurd (hz' ▸ hadj).symm hn_xp
              · exact Or.inl hz'
              · exact Or.inr hz'
              · exact False.elim (T.ne_of_adj (hz' ▸ hadj) rfl)
            exact (Finset.card_le_card hsub).trans
              ((Finset.card_insert_le y {w}).trans (by simp))
        exact ⟨hcard4, hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2⟩
  · rintro ⟨hn4, ⟨e⟩⟩
    rw [e.coalitionNumber_eq]
    exact coalitionNumber_pathGraph_of_le_four hpos hn4

end Trees

end Papers.arxiv_2111_08945
