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

public import Papers.arxiv_2111_08945.MaxCoalition
public import Papers.arxiv_2111_08945.PathCycleCoalition

import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Characterization of Trees with Coalition Number $n - 1$

Formalizes Section 3 of `arXiv:2111.08945v3` under standard Lean axioms, classifying all finite
trees $T$ of order $n$ whose coalition number satisfies $\mathcal{C}(T) = n - 1$ and deducing the
sharp upper bound $\mathcal{C}(T) \le n - 2$ for trees of order $n \ge 7$:

1. **Structural claims on the unique doubleton part $U$**: For a universal-vertex-free tree $T$
   of order $n$ with $\mathcal{C}(T) = n - 1$, coalition partition $\pi$ of size $n - 1$ having
   doubleton part $U$, and leaf $x$ with unique neighbor $y$:
   - $U \ne \{x, y\}$ (`IsTree.ne_leaf_pair_of_coalition_card_sub_one`);
   - $U \subseteq N_T(w) \implies T \cong P_5$ for any $w$ not dominated by $y$
     (`IsTree.iso_pathGraph_five_of_subset_neighborSet`);
   - $U \subseteq N_T[w] \implies T \cong P_5$ for any $w$ not dominated by $y$
     (`IsTree.iso_pathGraph_five_of_subset_closedNeighborSet`);
   - $y \in U \implies T \in \{P_5, S(2, 1)\}$ (`IsTree.iso_of_support_mem_doubleton`);
   - $y \notin U \land x \notin U \implies T \in \{P_5, S(2, 1)\}$
     (`IsTree.iso_of_leaf_notMem_doubleton`).
2. **Complete classification for $\mathcal{C}(T) = n - 1$**: A finite tree $T$ of order $n$
   satisfies $\mathcal{C}(T) = n - 1$ if and only if $T$ is isomorphic to $K_{1,3}$, $P_5$, $P_6$,
   or $S(2, 1)$ (`IsTree.coalitionNumber_eq_card_sub_one_iff`).
3. **Order-$7$ upper bound**: Every finite tree $T$ of order $n \ge 7$ satisfies
   $\mathcal{C}(T) \le n - 2$ (`IsTree.coalitionNumber_le_card_sub_two`).

## Main declarations

- `IsTree.ne_leaf_pair_of_coalition_card_sub_one`: the doubleton part $U$ cannot equal $\{x, y\}$.
- `IsTree.iso_pathGraph_five_of_subset_neighborSet`: if $U \subseteq N_T(w)$ for
  $w \notin N_T[y]$, then $T \cong P_5$.
- `IsTree.iso_pathGraph_five_of_subset_closedNeighborSet`: if $U \subseteq N_T[w]$ for
  $w \notin N_T[y]$, then $T \cong P_5$.
- `IsTree.iso_of_support_mem_doubleton`: if $y \in U$, then $T \cong P_5$ or $T \cong S(2, 1)$.
- `IsTree.iso_of_leaf_notMem_doubleton`: if $y \notin U$ and $x \notin U$, then $T \cong P_5$ or
  $T \cong S(2, 1)$.
- `IsTree.coalitionNumber_eq_card_sub_one_iff`: characterization of trees with
  $\mathcal{C}(T) = |V(T)| - 1$ as $\{K_{1,3}, P_5, P_6, S(2, 1)\}$.
- `IsTree.coalitionNumber_le_card_sub_two`: $\mathcal{C}(T) \le |V(T)| - 2$ for $|V(T)| \ge 7$.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`, Section 3:
- `\label{c:claim-1}`: `IsTree.ne_leaf_pair_of_coalition_card_sub_one`.
- `\label{c:claim-2}`: `IsTree.iso_pathGraph_five_of_subset_neighborSet`.
- `\label{c:claim-3}`: `IsTree.iso_pathGraph_five_of_subset_closedNeighborSet`.
- `\label{c:claim-4}`: `IsTree.iso_of_support_mem_doubleton`.
- `\label{c:claim-5}`: `IsTree.iso_of_leaf_notMem_doubleton`.
- `\label{thm:tree2}`: `IsTree.coalitionNumber_eq_card_sub_one_iff`.
- Line 532 (order-$7$ upper bound): `IsTree.coalitionNumber_le_card_sub_two`.

## Formalization Notes

None in Section 3; see `README.md#formalization-notes` for source discrepancies in Section 4.
-/

public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

private instance instDecidableRelPathGraph (k : ℕ) : DecidableRel (pathGraph k).Adj :=
  fun u v ↦ decidable_of_bool (u.val + 1 == v.val || v.val + 1 == u.val)
    (by simp only [Bool.or_eq_true, beq_iff_eq]; exact pathGraph_adj.symm)

/-! ### 1. Coalition-Partition, Leaf, and Acyclicity Helpers -/

section Helpers

private lemma not_triangle_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  let p₁ : G.Walk a b := Walk.cons hab Walk.nil
  let p₂ : G.Walk a b := Walk.cons hac (Walk.cons hbc.symm Walk.nil)
  have hp₁ : p₁.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hab])
  have hp₂_tail : (Walk.cons hbc.symm Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hbc.symm])
  have hp₂ : p₂.IsPath :=
    Walk.IsPath.cons hp₂_tail (by simp [G.ne_of_adj hac, G.ne_of_adj hab])
  have heq := congrArg Subtype.val ((hG.subsingleton_path a b).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
  have hlen := congrArg Walk.length heq
  simp [p₁, p₂] at hlen

private lemma not_four_cycle_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (had : G.Adj a d) : False := by
  let p₁ : G.Walk a c := Walk.cons hab (Walk.cons hbc Walk.nil)
  let p₂ : G.Walk a c := Walk.cons had (Walk.cons hcd.symm Walk.nil)
  have hp₁ : p₁.IsPath := Walk.IsPath.cons
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hbc]))
    (by simp [G.ne_of_adj hab, hac])
  have hp₂ : p₂.IsPath := Walk.IsPath.cons
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hcd.symm]))
    (by simp [G.ne_of_adj had, hac])
  have hsupp := congrArg Walk.support
    (congrArg Subtype.val ((hG.subsingleton_path a c).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩))
  dsimp only [p₁, p₂, Walk.support_cons, Walk.support_nil] at hsupp
  injection hsupp with _ htail
  injection htail with hbd_eq _
  exact hbd hbd_eq

private lemma not_five_cycle_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c d e : V} (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hae : G.Adj a e) : False := by
  let p₁ : G.Walk a e := Walk.cons hae Walk.nil
  let p₂ : G.Walk a e :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde Walk.nil)))
  have hp₁ : p₁.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hae])
  have hp₂ : p₂.IsPath := by
    rw [Walk.isPath_def]
    dsimp only [p₂, Walk.support_cons, Walk.support_nil]
    simp [G.ne_of_adj hab, hac, had, G.ne_of_adj hae, G.ne_of_adj hbc, hbd, hbe,
      G.ne_of_adj hcd, hce, G.ne_of_adj hde]
  have hlen := congrArg Walk.length
    (congrArg Subtype.val ((hG.subsingleton_path a e).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩))
  simp [p₁, p₂] at hlen

private lemma not_adj_of_mem_neighborSet_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {w u₁ u₂ : V} (hu₁ : G.Adj w u₁) (hu₂ : G.Adj w u₂) : ¬ G.Adj u₁ u₂ :=
  fun hadj ↦ not_triangle_of_isAcyclic hG hu₁ hadj hu₂

private lemma eq_of_adj_of_mem_neighborSet_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {w v u₁ u₂ : V} (hvw : v ≠ w) (hu₁ : G.Adj w u₁) (hu₂ : G.Adj w u₂)
    (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) : u₁ = u₂ := by
  by_contra hne
  exact not_four_cycle_of_isAcyclic hG hvw hne hvu₁ hu₁.symm hu₂ hvu₂

private lemma isDominatingSet_singleton_iff_isUniversal {V : Type*} (G : SimpleGraph V) (u : V) :
    G.IsDominatingSet ({u} : Set V) ↔ G.IsUniversal u := by
  rw [isDominatingSet_iff]
  refine ⟨fun h w huw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨z, hz, hadj⟩ := h w (by simpa [eq_comm] using huw)
    exact (Set.mem_singleton_iff.mp hz) ▸ hadj.symm
  · exact ⟨u, Set.mem_singleton u, (h fun huw ↦ hw (Set.mem_singleton_iff.mpr huw.symm)).symm⟩

private lemma five_le_card_of_not_isUniversal {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (huniv : ∀ v : V, ¬ T.IsUniversal v)
    (hcoal : T.coalitionNumber = Fintype.card V - 1) :
    5 ≤ Fintype.card V := by
  classical
  have hnonempty : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  by_contra hlt
  have hdeg2 : ∀ v : V, T.degree v ≤ 2 := fun v ↦ by
    by_contra hgt
    have := T.degree_lt_card_verts v
    exact huniv v ((T.degree_eq_card_sub_one v).mp (by omega))
  have hmax : T.coalitionNumber = Fintype.card V :=
    (IsTree.coalitionNumber_eq_card_iff hT).mpr
      ⟨by omega, hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2⟩
  omega

private lemma eq_of_mem_parts_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} {P Q : Finset V}
    (hP : P ∈ π.parts) (hQ : Q ∈ π.parts) {z : V} (hzP : z ∈ P) (hzQ : z ∈ Q) : P = Q :=
  (π.part_eq_of_mem hP hzP).symm.trans (π.part_eq_of_mem hQ hzQ)

private lemma card_part_eq_one_of_ne_doubleton {V : Type*} [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} {U : Finset V} (hU : U ∈ π.parts)
    (hU2 : 2 ≤ U.card) (hparts : π.parts.card = Fintype.card V - 1) (hpos : 1 ≤ Fintype.card V) :
    U.card = 2 ∧ ∀ P ∈ π.parts, P ≠ U → P.card = 1 := by
  have hge1 : ∀ Q ∈ π.parts, 1 ≤ Q.card := fun Q hQ ↦
    Finset.card_pos.mpr (π.nonempty_of_mem_parts hQ)
  have hsum : ∑ Q ∈ π.parts, Q.card = Fintype.card V := by simpa using π.sum_card_parts
  have hsplitU := Finset.add_sum_erase π.parts (fun Q ↦ Q.card) hU
  have hcard_erU := Finset.card_erase_add_one hU
  have hsum_erU_ge : (π.parts.erase U).card ≤ ∑ Q ∈ π.parts.erase U, Q.card :=
    (Finset.card_eq_sum_ones _).symm ▸ Finset.sum_le_sum fun Q hQ ↦
      hge1 Q (Finset.erase_subset _ _ hQ)
  refine ⟨by omega, fun P hP hneU ↦ ?_⟩
  have hPer : P ∈ π.parts.erase U := Finset.mem_erase.mpr ⟨hneU, hP⟩
  have hP1 : 1 ≤ P.card := hge1 P hP
  have hsplitP := Finset.add_sum_erase (π.parts.erase U) (fun Q ↦ Q.card) hPer
  have hcard_erP := Finset.card_erase_add_one hPer
  have hsum_erP_ge : ((π.parts.erase U).erase P).card ≤ ∑ Q ∈ (π.parts.erase U).erase P, Q.card :=
    (Finset.card_eq_sum_ones _).symm ▸ Finset.sum_le_sum fun Q hQ ↦
      hge1 Q (Finset.erase_subset _ _ (Finset.erase_subset _ _ hQ))
  omega

private lemma exists_doubleton_part_of_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (hparts : π.parts.card = Fintype.card V - 1)
    (hpos : 1 ≤ Fintype.card V) :
    ∃ U ∈ π.parts, U.card = 2 := by
  have hex : ∃ U ∈ π.parts, 2 ≤ U.card := by
    by_contra hall
    push Not at hall
    have h1 : ∀ P ∈ π.parts, P.card = 1 := fun P hP ↦ by
      have := Finset.card_pos.mpr (π.nonempty_of_mem_parts hP)
      have := hall P hP
      omega
    have hsum : ∑ P ∈ π.parts, P.card = Fintype.card V := by simpa using π.sum_card_parts
    rw [Finset.sum_congr rfl h1] at hsum
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨U, hU, hU2⟩ := hex
  exact ⟨U, hU, (card_part_eq_one_of_ne_doubleton hU hU2 hparts hpos).1⟩

private lemma singleton_mem_parts_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} {U : Finset V} (hU : U ∈ π.parts)
    (hUcard : U.card = 2) (hparts : π.parts.card = Fintype.card V - 1)
    (hpos : 1 ≤ Fintype.card V) {z : V} (hz : z ∉ U) :
    ({z} : Finset V) ∈ π.parts := by
  have hmem : π.part z ∈ π.parts := π.part_mem.mpr (Finset.mem_univ z)
  have hzin : z ∈ π.part z := (π.mem_part_self (a := z)).mpr (Finset.mem_univ z)
  have hneU : π.part z ≠ U := fun h ↦ hz (h ▸ hzin)
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
    ((card_part_eq_one_of_ne_doubleton hU (by omega) hparts hpos).2 (π.part z) hmem hneU)
  have hzw : z = w := Finset.mem_singleton.mp (hw ▸ hzin)
  exact hzw ▸ hw ▸ hmem

private lemma not_isDominatingSet_part_of_not_isUniversal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (huniv : ∀ v : V, ¬ G.IsUniversal v)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π)
    {P : Finset V} (hP : P ∈ π.parts) :
    ¬ G.IsDominatingSet (P : Set V) := by
  intro hdom
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (((isCoalitionPartition_iff G π).mp hπ).2 P hP hdom)
  exact huniv v ((isDominatingSet_singleton_iff_isUniversal G v).mp (by simpa using hdom))

private lemma adj_of_neighborSet_eq_singleton {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hx : G.neighborSet x = {y}) : G.Adj x z ↔ z = y := by
  change z ∈ G.neighborSet x ↔ z = y
  rw [hx, Set.mem_singleton_iff]

private lemma mem_leaf_or_support_of_isDominatingSet {V : Type*} {G : SimpleGraph V} {x y : V}
    (hx : G.neighborSet x = {y}) {S : Set V} (hdom : G.IsDominatingSet S) :
    x ∈ S ∨ y ∈ S := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z, hzS, hadj⟩ := (isDominatingSet_iff G S).mp hdom x hnot.1
  exact hnot.2 (((adj_of_neighborSet_eq_singleton hx).mp hadj) ▸ hzS)

private lemma coalition_leaf_or_support_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (huniv : ∀ v : V, ¬ G.IsUniversal v)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π)
    {U : Finset V} (hU : U ∈ π.parts) (hUcard : U.card = 2)
    (hparts : π.parts.card = Fintype.card V - 1) (hpos : 1 ≤ Fintype.card V)
    {x y : V} (hx : G.neighborSet x = {y}) (hxU : x ∉ U) (hyU : y ∉ U)
    {P : Finset V} (hP : P ∈ π.parts) (hxP : x ∉ P) (hyP : y ∉ P) :
    G.IsCoalition (P : Set V) ({x} : Set V) ∨ G.IsCoalition (P : Set V) ({y} : Set V) := by
  obtain ⟨Q, hQ, hcoal⟩ := ((isCoalitionPartition_iff G π).mp hπ).1 P hP
    (not_isDominatingSet_part_of_not_isUniversal huniv hπ hP)
  rcases mem_leaf_or_support_of_isDominatingSet hx hcoal.isDominatingSet_union with
    (hx' | hx') | (hy' | hy')
  · exact absurd hx' hxP
  · have hQx := eq_of_mem_parts_of_mem hQ
      (singleton_mem_parts_of_notMem hU hUcard hparts hpos hxU) hx' (Finset.mem_singleton_self x)
    rw [hQx] at hcoal
    exact Or.inl (by simpa using hcoal)
  · exact absurd hy' hyP
  · have hQy := eq_of_mem_parts_of_mem hQ
      (singleton_mem_parts_of_notMem hU hUcard hparts hpos hyU) hy' (Finset.mem_singleton_self y)
    rw [hQy] at hcoal
    exact Or.inr (by simpa using hcoal)

private lemma coalition_support_and_adj_of_forall_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (huniv : ∀ v : V, ¬ G.IsUniversal v)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π)
    {U : Finset V} (hU : U ∈ π.parts) (hUcard : U.card = 2)
    (hparts : π.parts.card = Fintype.card V - 1) (hpos : 1 ≤ Fintype.card V)
    {x y : V} (hx : G.neighborSet x = {y}) (hxU : x ∉ U) (hyU : y ∉ U)
    {P : Finset V} (hP : P ∈ π.parts) (hxP : x ∉ P) (hyP : y ∉ P)
    {u' : V} (hu'P : u' ∉ P) (hu'x : u' ≠ x) (hu'y : u' ≠ y)
    (hnadj : ∀ p ∈ P, ¬ G.Adj u' p) :
    G.IsCoalition (P : Set V) ({y} : Set V) ∧ G.Adj y u' := by
  rcases coalition_leaf_or_support_of_notMem huniv hπ hU hUcard hparts hpos hx hxU hyU
      hP hxP hyP with hc_x | hc_y
  · have hu'_not : u' ∉ (P : Set V) ∪ ({x} : Set V) := by
      simp [hu'P, hu'x]
    obtain ⟨q, hq, hadj⟩ := (isDominatingSet_iff G _).mp hc_x.isDominatingSet_union u' hu'_not
    rcases hq with hqP | hqx
    · exact False.elim (hnadj q hqP hadj)
    · rw [Set.mem_singleton_iff] at hqx
      exact False.elim (hu'y ((adj_of_neighborSet_eq_singleton hx).mp (hqx ▸ hadj.symm)))
  · have hu'_not : u' ∉ (P : Set V) ∪ ({y} : Set V) := by
      simp [hu'P, hu'y]
    obtain ⟨q, hq, hadj⟩ := (isDominatingSet_iff G _).mp hc_y.isDominatingSet_union u' hu'_not
    rcases hq with hqP | hqy
    · exact False.elim (hnadj q hqP hadj)
    · rw [Set.mem_singleton_iff] at hqy
      exact ⟨hc_y, hqy ▸ hadj.symm⟩

private lemma leaf_support_notMem_closedNeighborSet {V : Type*} {G : SimpleGraph V} {x y w : V}
    (hx : G.neighborSet x = {y}) (hw : w ≠ y ∧ ¬ G.Adj y w) :
    G.Adj x y ∧ x ≠ y ∧ w ≠ x ∧ ¬ G.Adj x w ∧
      x ∉ G.closedNeighborSet w ∧ y ∉ G.closedNeighborSet w := by
  have hxy_adj : G.Adj x y := (adj_of_neighborSet_eq_singleton hx).mpr rfl
  have hxy : x ≠ y := G.ne_of_adj hxy_adj
  have hwx : w ≠ x := fun h ↦ hw.2 (h ▸ hxy_adj.symm)
  have hnxw : ¬ G.Adj x w := fun h ↦ hw.1 ((adj_of_neighborSet_eq_singleton hx).mp h)
  have hxc : x ∉ G.closedNeighborSet w := fun h ↦ by
    rcases (G.mem_closedNeighborSet w x).mp h with rfl | hadj
    · exact hwx rfl
    · exact hnxw hadj.symm
  have hyc : y ∉ G.closedNeighborSet w := fun h ↦ by
    rcases (G.mem_closedNeighborSet w y).mp h with rfl | hadj
    · exact hw.1.symm rfl
    · exact hw.2 hadj.symm
  exact ⟨hxy_adj, hxy, hwx, hnxw, hxc, hyc⟩

private lemma adj_of_notMem_doubleton_of_not_dom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (huniv : ∀ v : V, ¬ G.IsUniversal v)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π)
    {U : Finset V} (hU : U ∈ π.parts) (hUcard : U.card = 2)
    (hparts : π.parts.card = Fintype.card V - 1) (hpos : 1 ≤ Fintype.card V)
    {x y w z : V} (hx : G.neighborSet x = {y}) (hxU : x ∉ U) (hyU : y ∉ U)
    (hw : w ≠ y ∧ ¬ G.Adj y w) (hzU : z ∉ U) (hzx : z ≠ x) (hzy : z ≠ y) (hzw : z ≠ w) :
    G.Adj w z := by
  by_contra hnwz
  obtain ⟨_, _, hwx, _, _, _⟩ := leaf_support_notMem_closedNeighborSet hx hw
  have hz_mem := singleton_mem_parts_of_notMem hU hUcard hparts hpos hzU
  have hx_not_z : x ∉ ({z} : Finset V) := Finset.mem_singleton.not.mpr hzx.symm
  have hy_not_z : y ∉ ({z} : Finset V) := Finset.mem_singleton.not.mpr hzy.symm
  have hadj_yw := (coalition_support_and_adj_of_forall_not_adj huniv hπ hU hUcard hparts hpos hx
    hxU hyU hz_mem hx_not_z hy_not_z (Finset.mem_singleton.not.mpr hzw.symm) hwx hw.1
    (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ hnwz)).2
  exact hw.2 hadj_yw

private lemma adj_or_adj_of_isDominatingSet_pair {V : Type*} {G : SimpleGraph V} {p q v : V}
    (hdom : G.IsDominatingSet (({p} : Set V) ∪ ({q} : Set V)))
    (hvp : v ≠ p) (hvq : v ≠ q) : G.Adj v p ∨ G.Adj v q := by
  obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff G _).mp hdom v (by simp [hvp, hvq])
  rcases hu with hup | huq
  · exact Or.inl ((Set.mem_singleton_iff.mp hup) ▸ hadj)
  · exact Or.inr ((Set.mem_singleton_iff.mp huq) ▸ hadj)

private lemma card_eq_five_of_cover {V : Type*} [Fintype V] {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hcov : ∀ z : V, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e) :
    Fintype.card V = 5 := by
  classical
  have huniv_eq : (Finset.univ : Finset V) = {a, b, c, d, e} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcov z
  rw [← Finset.card_univ, huniv_eq]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair hde]
  · simp [hcd, hce]
  · simp [hbc, hbd, hbe]
  · simp [hab, hac, had, hae]

end Helpers

/-! ### 2. Five-Vertex Tree Classification and Concrete Coalition Numbers -/

section FiveVertexAndConcrete

private lemma iso_pathGraph_five_of_five_cover {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y w w₁ w₂ : V} (hx : T.neighborSet x = {y})
    (hw : w ≠ y ∧ ¬ T.Adj y w) (hww₁ : T.Adj w w₁) (hww₂ : T.Adj w w₂) (hw₁₂ : w₁ ≠ w₂)
    (hw_only : ∀ z : V, T.Adj w z → z = w₁ ∨ z = w₂)
    (hcov : ∀ z : V, z = x ∨ z = y ∨ z = w ∨ z = w₁ ∨ z = w₂) :
    Nonempty (T ≃g pathGraph 5) := by
  classical
  cases nonempty_fintype V
  obtain ⟨_, hxy, hwx, _, hxc, hyc⟩ := leaf_support_notMem_closedNeighborSet hx hw
  have hw₁c : w₁ ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w w₁).mpr (Or.inr hww₁)
  have hw₂c : w₂ ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w w₂).mpr (Or.inr hww₂)
  have hcard5 : Fintype.card V = 5 := card_eq_five_of_cover hxy hwx.symm
    (fun h ↦ hxc (h ▸ hw₁c)) (fun h ↦ hxc (h ▸ hw₂c)) hw.1.symm
    (fun h ↦ hyc (h ▸ hw₁c)) (fun h ↦ hyc (h ▸ hw₂c))
    (T.ne_of_adj hww₁) (T.ne_of_adj hww₂) hw₁₂ hcov
  have hnb_w : ∀ u : V, T.Adj w u → T.neighborFinset u ⊆ {y, w} := fun u hwu z hz ↦ by
    have hadj := (T.mem_neighborFinset u z).mp hz
    have huc : u ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w u).mpr (Or.inr hwu)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcov z with hz' | hz' | hz' | hz' | hz'
    · rw [hz'] at hadj
      exact False.elim (hyc (((adj_of_neighborSet_eq_singleton hx).mp hadj.symm) ▸ huc))
    · exact Or.inl hz'
    · exact Or.inr hz'
    · rw [hz'] at hadj
      exact False.elim (not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hwu hww₁ hadj)
    · rw [hz'] at hadj
      exact False.elim (not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hwu hww₂ hadj)
  have hdeg2 : ∀ u : V, T.degree u ≤ 2 := fun u ↦ by
    rw [← T.card_neighborFinset_eq_degree]
    rcases hcov u with hu | hu | hu | hu | hu <;> rw [hu]
    · have hsub : T.neighborFinset x ⊆ {y} := fun z hz ↦
        Finset.mem_singleton.mpr
          ((adj_of_neighborSet_eq_singleton hx).mp ((T.mem_neighborFinset x z).mp hz))
      exact (Finset.card_le_card hsub).trans (by simp)
    · let u₀ : V := if T.Adj y w₁ then w₁ else w₂
      have hsub : T.neighborFinset y ⊆ {x, u₀} := fun z hz ↦ by
        have hadj := (T.mem_neighborFinset y z).mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hcov z with hz' | hz' | hz' | hz' | hz'
        · exact Or.inl hz'
        · rw [hz'] at hadj; exact False.elim (T.ne_of_adj hadj rfl)
        · rw [hz'] at hadj; exact absurd hadj hw.2
        · rw [hz'] at hadj ⊢
          dsimp only [u₀]; split_ifs; exact Or.inr rfl
        · rw [hz'] at hadj ⊢
          dsimp only [u₀]; split_ifs with hyw₁
          · exact Or.inr (eq_of_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hw.1.symm
              hww₂ hww₁ hadj hyw₁)
          · exact Or.inr rfl
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le x {u₀}).trans (by simp))
    · have hsub : T.neighborFinset w ⊆ {w₁, w₂} := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hw_only z ((T.mem_neighborFinset w z).mp hz)
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le w₁ {w₂}).trans (by simp))
    · exact (Finset.card_le_card (hnb_w w₁ hww₁)).trans
        ((Finset.card_insert_le y {w}).trans (by simp))
    · exact (Finset.card_le_card (hnb_w w₂ hww₂)).trans
        ((Finset.card_insert_le y {w}).trans (by simp))
  obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
  exact ⟨hcard5 ▸ e⟩

private lemma iso_pathGraph_five_or_doubleStar_of_card_eq_five {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (huniv : ∀ v : V, ¬ T.IsUniversal v)
    (hcard : Fintype.card V = 5) :
    Nonempty (T ≃g pathGraph 5) ∨ Nonempty (T ≃g doubleStar 2 1) := by
  classical
  by_cases hdeg2 : ∀ v : V, T.degree v ≤ 2
  · obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
    exact Or.inl ⟨hcard ▸ e⟩
  · push Not at hdeg2
    obtain ⟨v, hv3⟩ := hdeg2
    have hdeg_eq3 : T.degree v = 3 := by
      have := T.degree_lt_card_verts v
      by_contra hne3
      exact huniv v ((T.degree_eq_card_sub_one v).mp (by omega))
    have hNcard : (T.neighborFinset v).card = 3 := by rwa [T.card_neighborFinset_eq_degree]
    let R : Finset V := Finset.univ \ insert v (T.neighborFinset v)
    have hRcard : R.card = 1 := by
      have hvn : v ∉ T.neighborFinset v :=
        fun h ↦ T.loopless.irrefl v ((T.mem_neighborFinset v v).mp h)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_insert_of_notMem hvn, hNcard]
    obtain ⟨d, hdR⟩ := Finset.card_eq_one.mp hRcard
    have hd_mem : d ∈ R := hdR ▸ Finset.mem_singleton_self d
    have hdv : d ≠ v := fun h ↦ (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
    have hn_vd : ¬ T.Adj v d := fun h ↦
      (Finset.mem_sdiff.mp hd_mem).2 (Finset.mem_insert_of_mem ((T.mem_neighborFinset v d).mpr h))
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hd_deg : 1 ≤ T.degree d := hT.minDegree_eq_one_of_nontrivial ▸ T.minDegree_le_degree d
    rw [← T.card_neighborFinset_eq_degree, Finset.one_le_card] at hd_deg
    obtain ⟨a, ha_nb⟩ := hd_deg
    have had : T.Adj d a := (T.mem_neighborFinset d a).mp ha_nb
    have ha_in_v : a ∈ T.neighborFinset v := by
      by_contra ha_not
      have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun h ↦ by
        rcases Finset.mem_insert.mp h with rfl | hv
        · exact hn_vd had.symm
        · exact ha_not hv⟩
      exact T.ne_of_adj had ((Finset.mem_singleton.mp (hdR ▸ haR)).symm)
    have hva : T.Adj v a := (T.mem_neighborFinset v a).mp ha_in_v
    have her_card : ((T.neighborFinset v).erase a).card = 2 := by
      have := Finset.card_erase_add_one ha_in_v
      omega
    obtain ⟨b, c, _, her_eq⟩ := Finset.card_eq_two.mp her_card
    have hb_er : b ∈ (T.neighborFinset v).erase a := her_eq ▸ Finset.mem_insert_self b {c}
    have hc_er : c ∈ (T.neighborFinset v).erase a :=
      her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
    have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
    have hca : c ≠ a := (Finset.mem_erase.mp hc_er).1
    have hvb : T.Adj v b := (T.mem_neighborFinset v b).mp (Finset.mem_erase.mp hb_er).2
    have hvc : T.Adj v c := (T.mem_neighborFinset v c).mp (Finset.mem_erase.mp hc_er).2
    have hn_db : ¬ T.Adj d b := fun h ↦
      not_four_cycle_of_isAcyclic hT.isAcyclic hdv hba.symm had hva.symm hvb h
    have hn_dc : ¬ T.Adj d c := fun h ↦
      not_four_cycle_of_isAcyclic hT.isAcyclic hdv hca.symm had hva.symm hvc h
    let f : Option (Fin 2) ⊕ Option (Fin 1) → V
      | .inl none => v
      | .inl (some i) => if i.val = 0 then b else c
      | .inr none => a
      | .inr (some _) => d
    have hf_surj : Function.Surjective f := fun z ↦ by
      by_cases hzv : z = v
      · exact ⟨.inl none, hzv.symm⟩
      by_cases hza : z = a
      · exact ⟨.inr none, hza.symm⟩
      by_cases hzn : z ∈ T.neighborFinset v
      · have hzer : z ∈ ({b, c} : Finset V) := her_eq ▸ Finset.mem_erase.mpr ⟨hza, hzn⟩
        rcases Finset.mem_insert.mp hzer with rfl | hzc
        · exact ⟨.inl (some 0), rfl⟩
        · exact ⟨.inl (some 1), (Finset.mem_singleton.mp hzc).symm⟩
      · have hzR : z ∈ ({d} : Finset V) := hdR ▸ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ z, fun h ↦ (Finset.mem_insert.mp h).elim hzv hzn⟩
        exact ⟨.inr (some 0), (Finset.mem_singleton.mp hzR).symm⟩
    let eV : (Option (Fin 2) ⊕ Option (Fin 1)) ≃ V := Equiv.ofBijective f
      ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, by simp [hcard]⟩)
    refine Or.inr ⟨SimpleGraph.Iso.symm ⟨eV, fun {p q} ↦ ?_⟩⟩
    have hn_ab := not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hva hvb
    have hn_ac := not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hva hvc
    have hn_bc := not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hvb hvc
    rcases p with (_ | p) | (_ | p) <;> rcases q with (_ | q) | (_ | q) <;>
      (try fin_cases p) <;> (try fin_cases q) <;>
      simp [eV, f, doubleStar_adj_inl_inl, doubleStar_adj_inl_inr, doubleStar_adj_inr_inl,
        doubleStar_adj_inr_inr, hvb, hvb.symm, hvc, hvc.symm, hva, hva.symm, hn_vd,
        adj_comm (G := T) d v, hn_bc, adj_comm (G := T) c b, hn_ab, adj_comm (G := T) b a,
        hn_ac, adj_comm (G := T) c a, hn_db, adj_comm (G := T) b d, hn_dc,
        adj_comm (G := T) c d, had, had.symm]

private lemma le_coalitionNumber_of_fibers {V : Type*} [Fintype V] {m : ℕ}
    (G : SimpleGraph V) (f : V → Fin m) (hsurj : Function.Surjective f)
    (hcoal : ∀ j : Fin m,
      (G.IsDominatingSet ((Finset.univ.filter fun x ↦ f x = j) : Set V) ∧
        (Finset.univ.filter fun x ↦ f x = j).card = 1) ∨
      ∃ j' : Fin m, G.IsCoalition
        ((Finset.univ.filter fun x ↦ f x = j) : Set V)
        ((Finset.univ.filter fun x ↦ f x = j') : Set V)) :
    m ≤ G.coalitionNumber := by
  classical
  let fiber : Fin m → Finset V := fun j ↦ Finset.univ.filter fun x ↦ f x = j
  have hne : ∀ j : Fin m, (fiber j).Nonempty := fun j ↦
    let ⟨x, hx⟩ := hsurj j
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hinj : Function.Injective fiber := fun j₁ j₂ h ↦ by
    obtain ⟨x, hx⟩ := hne j₁
    have hx2 : x ∈ fiber j₂ := h ▸ hx
    exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx2).2
  let π : Finpartition (Finset.univ : Finset V) :=
    Finpartition.ofExistsUnique (Finset.univ.image fiber) (fun _ _ ↦ Finset.subset_univ _)
      (fun a _ ↦ ⟨fiber (f a), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩,
        fun t ⟨ht, hat⟩ ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
          rw [(Finset.mem_filter.mp hat).2]⟩)
      (fun hemp ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hemp
        exact (hne j).ne_empty hj)
  have hπ : G.IsCoalitionPartition π := by
    rw [isCoalitionPartition_iff]
    refine ⟨fun A hA hnA ↦ ?_, fun A hA hdom ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
      rcases hcoal j with ⟨hd, _⟩ | ⟨j', hc⟩
      · exact absurd hd hnA
      · exact ⟨fiber j', Finset.mem_image_of_mem _ (Finset.mem_univ _), hc⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
      rcases hcoal j with ⟨_, hc1⟩ | ⟨_, hc⟩
      · exact hc1
      · exact absurd hdom hc.not_isDominatingSet_left
  have hcard : π.parts.card = m := by
    change (Finset.univ.image fiber).card = m
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ card_le_coalitionNumber_of_isCoalitionPartition hπ

private lemma coalitionNumber_starGraph_four :
    (starGraph (0 : Fin 4)).coalitionNumber = 3 := by
  have hle : (starGraph (0 : Fin 4)).coalitionNumber ≤ 3 := by
    have hle4 : (starGraph (0 : Fin 4)).coalitionNumber ≤ 4 :=
      (starGraph (0 : Fin 4)).coalitionNumber_le_card.trans_eq (by simp)
    have hne4 : (starGraph (0 : Fin 4)).coalitionNumber ≠ 4 := by
      intro h4
      have he := ((IsTree.coalitionNumber_eq_card_iff (isTree_starGraph (0 : Fin 4))).mp
        (by simpa using h4)).2
      rw [Fintype.card_fin] at he
      obtain ⟨e⟩ := he
      exact not_inFamilyF1_starGraph_four ((Iso.inFamilyF1_iff e).mpr inFamilyF1_pathGraph_four)
    omega
  exact le_antisymm hle
    (le_coalitionNumber_of_fibers (starGraph (0 : Fin 4)) ![0, 1, 2, 2] (by decide) (by decide))

private lemma coalitionNumber_doubleStar_two_one :
    (doubleStar 2 1).coalitionNumber = 4 := by
  have hcard : Fintype.card (Option (Fin 2) ⊕ Option (Fin 1)) = 5 := by decide
  have hle : (doubleStar 2 1).coalitionNumber ≤ 4 := by
    have hle5 : (doubleStar 2 1).coalitionNumber ≤ 5 :=
      (doubleStar 2 1).coalitionNumber_le_card.trans_eq hcard
    have hne5 : (doubleStar 2 1).coalitionNumber ≠ 5 := by
      intro h5
      obtain ⟨h4, _⟩ := (IsTree.coalitionNumber_eq_card_iff (isTree_doubleStar 2 1)).mp
        (h5.trans hcard.symm)
      omega
    omega
  let f : Option (Fin 2) ⊕ Option (Fin 1) → Fin 4
    | .inl none => 0
    | .inr none => 1
    | .inr (some _) => 2
    | .inl (some _) => 3
  exact le_antisymm hle (le_coalitionNumber_of_fibers (doubleStar 2 1) f (by decide) (by decide))

private lemma coalitionNumber_starGraph_le_three {V : Type*} [Fintype V] (u : V) :
    (starGraph u).coalitionNumber ≤ 3 := by
  classical
  obtain ⟨π, hπ, hcard⟩ := (starGraph u).exists_isCoalitionPartition_card_eq_coalitionNumber
  rw [← hcard]
  by_contra hgt
  let P₀ : Finset V := π.part u
  have hP₀_mem : P₀ ∈ π.parts := π.part_mem.mpr (Finset.mem_univ u)
  have hu_in : u ∈ P₀ := (π.mem_part_self (a := u)).mpr (Finset.mem_univ u)
  have hP₀_dom : (starGraph u).IsDominatingSet (P₀ : Set V) := by
    rw [isDominatingSet_iff]
    exact fun v hv ↦ ⟨u, hu_in, starGraph_center_adj' (fun h ↦ hv (h.symm ▸ hu_in))⟩
  have hnot_dom : ∀ {S : Set V} {R : Finset (Finset V)}, R ⊆ π.parts.erase P₀ → 1 ≤ R.card →
      u ∉ S → (∀ C ∈ R, Disjoint (C : Set V) S) → ¬ (starGraph u).IsDominatingSet S := by
    intro S R hRsub hRpos huS hdisj hdom
    obtain ⟨C, hCR⟩ := Finset.card_pos.mp hRpos
    have hCer := hRsub hCR
    have hCmem := (Finset.mem_erase.mp hCer).2
    obtain ⟨c, hcC⟩ := π.nonempty_of_mem_parts hCmem
    have hcu : c ≠ u := fun h ↦ Finset.disjoint_left.mp
      (π.disjoint hCmem hP₀_mem (Finset.mem_erase.mp hCer).1) hcC (h ▸ hu_in)
    obtain ⟨z, hzS, hadj⟩ := (isDominatingSet_iff (starGraph u) S).mp hdom c
      (Set.disjoint_left.mp (hdisj C hCR) hcC)
    exact (starGraph_adj.mp hadj).2.elim hcu (fun h ↦ huS (h ▸ hzS))
  have h1_er : 3 ≤ (π.parts.erase P₀).card := by
    have := Finset.card_erase_add_one hP₀_mem; omega
  obtain ⟨A, hA_er⟩ := Finset.card_pos.mp (by omega : 0 < (π.parts.erase P₀).card)
  have hA_mem := (Finset.mem_erase.mp hA_er).2
  have huA : u ∉ (A : Set V) := Finset.disjoint_left.mp
    (π.disjoint hP₀_mem hA_mem (Finset.mem_erase.mp hA_er).1.symm) hu_in
  have h2_er : 2 ≤ ((π.parts.erase P₀).erase A).card := by
    have := Finset.card_erase_add_one hA_er; omega
  have hnA_dom : ¬ (starGraph u).IsDominatingSet (A : Set V) :=
    hnot_dom (Finset.erase_subset A _) (by omega) huA fun C hC ↦
      Finset.disjoint_coe.mpr (π.disjoint (Finset.mem_erase.mp (Finset.erase_subset _ _ hC)).2
        hA_mem (Finset.mem_erase.mp hC).1)
  obtain ⟨B, hB_mem, hcoal⟩ :=
    ((isCoalitionPartition_iff (starGraph u) π).mp hπ).1 A hA_mem hnA_dom
  have hBP₀ : B ≠ P₀ := fun h ↦ hcoal.not_isDominatingSet_right (h ▸ hP₀_dom)
  have hBA : B ≠ A := fun h ↦ by
    obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hA_mem
    exact Finset.disjoint_left.mp hcoal.disjoint ha (h ▸ ha)
  have hB_er : B ∈ (π.parts.erase P₀).erase A :=
    Finset.mem_erase.mpr ⟨hBA, Finset.mem_erase.mpr ⟨hBP₀, hB_mem⟩⟩
  have h3_er : 1 ≤ (((π.parts.erase P₀).erase A).erase B).card := by
    have := Finset.card_erase_add_one hB_er; omega
  have huB : u ∉ (B : Set V) := Finset.disjoint_left.mp
    (π.disjoint hP₀_mem hB_mem hBP₀.symm) hu_in
  exact hnot_dom ((Finset.erase_subset B _).trans (Finset.erase_subset A _)) h3_er
    (by simp [huA, huB])
    (fun C hC ↦ Set.disjoint_union_right.mpr
      ⟨Finset.disjoint_coe.mpr (π.disjoint
        (Finset.mem_erase.mp (Finset.erase_subset _ _ (Finset.erase_subset _ _ hC))).2 hA_mem
        (Finset.mem_erase.mp (Finset.erase_subset _ _ hC)).1),
       Finset.disjoint_coe.mpr (π.disjoint
        (Finset.mem_erase.mp (Finset.erase_subset _ _ (Finset.erase_subset _ _ hC))).2 hB_mem
        (Finset.mem_erase.mp hC).1)⟩)
    hcoal.isDominatingSet_union

private lemma iso_starGraph_four_of_isUniversal {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcoal : T.coalitionNumber = Fintype.card V - 1)
    {u : V} (hu : T.IsUniversal u) :
    Nonempty (T ≃g starGraph (0 : Fin 4)) := by
  classical
  have hstar : T = starGraph u :=
    eq_starGraph_of_isUniversal_of_cliqueFree_three hu
      (hu.isAcyclic_iff_cliqueFree_three.mp hT.isAcyclic)
  have hnonempty : Nonempty V := ⟨u⟩
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hge4 : 4 ≤ Fintype.card V := by
    by_contra hlt4
    have hdeg2 : ∀ v : V, T.degree v ≤ 2 := fun v ↦ by
      have := T.degree_lt_card_verts v; omega
    have hmax : T.coalitionNumber = Fintype.card V :=
      (IsTree.coalitionNumber_eq_card_iff hT).mpr
        ⟨by omega, hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2⟩
    omega
  have hle3 : T.coalitionNumber ≤ 3 := hstar ▸ coalitionNumber_starGraph_le_three u
  have hcard4 : Fintype.card V = 4 := by omega
  let e0 : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard4
  let e : V ≃ Fin 4 := e0.trans (Equiv.swap (e0 u) 0)
  have heu : e u = 0 := by simp [e]
  rw [hstar]
  exact ⟨{ toEquiv := e, map_rel_iff' := by simp [starGraph_adj, ← heu] }⟩

end FiveVertexAndConcrete

/-! ### 3. Structural Claims for Trees with Coalition Number $n - 1$ -/

section StructuralClaims

/-- In a universal-vertex-free finite tree $T$ of order $n$ with $\mathcal{C}(T) = n - 1$, if
$\pi$ is a coalition partition of size $n - 1$ with doubleton part $U$, and $x$ is a leaf with
unique neighbor $y$, then $U \ne \{x, y\}$. -/
theorem IsTree.ne_leaf_pair_of_coalition_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (huniv : ∀ v : V, ¬ T.IsUniversal v)
    (hcoal : T.coalitionNumber = Fintype.card V - 1)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsCoalitionPartition π)
    (hparts : π.parts.card = Fintype.card V - 1)
    {U : Finset V} (hU : U ∈ π.parts) (hUcard : U.card = 2)
    {x y : V} (hx : T.neighborSet x = {y}) :
    U ≠ {x, y} := by
  classical
  intro hUeq
  have hn5 := five_le_card_of_not_isUniversal hT huniv hcoal
  have hpos : 1 ≤ Fintype.card V := by omega
  have hxy_adj : T.Adj x y := (adj_of_neighborSet_eq_singleton hx).mpr rfl
  have hxU : x ∈ U := hUeq ▸ Finset.mem_insert_self x {y}
  have hyU : y ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hpartner_U : ∀ v : V, v ∉ U → T.IsDominatingSet (({v, x, y} : Finset V) : Set V) := by
    intro v hvU
    have hv_mem := singleton_mem_parts_of_notMem hU hUcard hparts hpos hvU
    obtain ⟨P, hP, hc⟩ := ((isCoalitionPartition_iff T π).mp hπ).1 {v} hv_mem
      (not_isDominatingSet_part_of_not_isUniversal huniv hπ hv_mem)
    have hPU : P = U := by
      rcases mem_leaf_or_support_of_isDominatingSet hx hc.isDominatingSet_union with
        (hxv | hxP) | (hyv | hyP)
      · exact absurd (Finset.mem_singleton.mp hxv ▸ hxU) hvU
      · exact eq_of_mem_parts_of_mem hP hU hxP hxU
      · exact absurd (Finset.mem_singleton.mp hyv ▸ hyU) hvU
      · exact eq_of_mem_parts_of_mem hP hU hyP hyU
    have hdom := hc.isDominatingSet_union
    rw [hPU, hUeq] at hdom
    have hcoe : (({v} : Finset V) : Set V) ∪ (({x, y} : Finset V) : Set V) =
        (({v, x, y} : Finset V) : Set V) := by ext z; simp [or_comm, or_left_comm]
    rwa [hcoe] at hdom
  let A : Set V := {v : V | v ∉ U ∧ ¬ T.Adj y v}
  let B : Set V := {v : V | v ∉ U ∧ T.Adj y v}
  have hA_ne : A.Nonempty := by
    by_contra hA_emp
    rw [Set.not_nonempty_iff_eq_empty] at hA_emp
    apply huniv y
    intro z hzy
    by_cases hzU : z ∈ U
    · rcases Finset.mem_insert.mp (hUeq ▸ hzU) with rfl | hzy'
      · exact hxy_adj.symm
      · exact absurd (Finset.mem_singleton.mp hzy').symm hzy
    · by_contra hn_yz
      have hzA : z ∈ A := ⟨hzU, hn_yz⟩
      rw [hA_emp] at hzA
      exact hzA
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hadj_to_A : ∀ v ∉ U, ∀ a ∈ A, a ≠ v → T.Adj v a := by
    intro v hvU a ha hav
    have ha_not : a ∉ (({v, x, y} : Finset V) : Set V) := by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hav, fun h ↦ ha.1 (h ▸ hxU), fun h ↦ ha.1 (h ▸ hyU)⟩
    obtain ⟨z, hz, hadj⟩ := (isDominatingSet_iff T _).mp (hpartner_U v hvU) a ha_not
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hadj.symm
    · exact absurd (((adj_of_neighborSet_eq_singleton hx).mp hadj.symm) ▸ hyU) ha.1
    · exact absurd hadj.symm ha.2
  have hB_ne : B.Nonempty := by
    obtain ⟨p⟩ := hT.connected.preconnected y a₀
    have hwalk : ∀ {u v : V}, T.Walk u v → u ∈ U → v ∉ U → B.Nonempty := by
      intro u v q
      induction q with
      | nil => exact fun huU hvU ↦ absurd huU hvU
      | @cons u₁ w₁ _ hadj q ih =>
        intro huU hvU
        by_cases hwU : w₁ ∈ U
        · exact ih hwU hvU
        · rcases Finset.mem_insert.mp (hUeq ▸ huU) with rfl | huy
          · exact absurd (((adj_of_neighborSet_eq_singleton hx).mp hadj) ▸ hyU) hwU
          · exact ⟨w₁, hwU, (Finset.mem_singleton.mp huy) ▸ hadj⟩
    exact hwalk p hyU ha₀.1
  obtain ⟨b₀, hb₀⟩ := hB_ne
  have hbot : T.IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset V)) := by
    have hcoal_ax : ∀ a ∈ A, T.IsCoalition ({a} : Set V) ({x} : Set V) := by
      intro a ha
      rw [isCoalition_iff]
      refine ⟨Set.disjoint_singleton.mpr fun h ↦ ha.1 (h ▸ hxU),
        fun hd ↦ huniv a ((isDominatingSet_singleton_iff_isUniversal T a).mp hd),
        fun hd ↦ huniv x ((isDominatingSet_singleton_iff_isUniversal T x).mp hd), ?_⟩
      rw [isDominatingSet_iff]
      intro z hz
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hz
      by_cases hzU : z ∈ U
      · rcases Finset.mem_insert.mp (hUeq ▸ hzU) with rfl | hzy
        · exact absurd rfl hz.2
        · exact ⟨x, Or.inr rfl, (Finset.mem_singleton.mp hzy) ▸ hxy_adj.symm⟩
      · by_cases hyz : T.Adj y z
        · exact ⟨a, Or.inl rfl, hadj_to_A z hzU a ha (Ne.symm hz.1)⟩
        · exact ⟨a, Or.inl rfl, (hadj_to_A a ha.1 z ⟨hzU, hyz⟩ hz.1).symm⟩
    have hcoal_by : ∀ b ∈ B, T.IsCoalition ({b} : Set V) ({y} : Set V) := by
      intro b hb
      rw [isCoalition_iff]
      refine ⟨Set.disjoint_singleton.mpr fun h ↦ hb.1 (h ▸ hyU),
        fun hd ↦ huniv b ((isDominatingSet_singleton_iff_isUniversal T b).mp hd),
        fun hd ↦ huniv y ((isDominatingSet_singleton_iff_isUniversal T y).mp hd), ?_⟩
      rw [isDominatingSet_iff]
      intro z hz
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hz
      by_cases hzU : z ∈ U
      · rcases Finset.mem_insert.mp (hUeq ▸ hzU) with rfl | hzy
        · exact ⟨y, Or.inr rfl, hxy_adj⟩
        · exact absurd (Finset.mem_singleton.mp hzy) hz.2
      · by_cases hyz : T.Adj y z
        · exact ⟨y, Or.inr rfl, hyz.symm⟩
        · exact ⟨b, Or.inl rfl, (hadj_to_A b hb.1 z ⟨hzU, hyz⟩ hz.1).symm⟩
    rw [isCoalitionPartition_iff]
    refine ⟨fun P hP _ ↦ ?_, fun P hP _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hP
      by_cases huU : u ∈ U
      · rcases Finset.mem_insert.mp (hUeq ▸ huU) with rfl | huy
        · exact ⟨{a₀}, Finpartition.mem_bot_iff.mpr ⟨a₀, Finset.mem_univ a₀, rfl⟩,
            by simpa using (hcoal_ax a₀ ha₀).symm⟩
        · rw [Finset.mem_singleton.mp huy]
          exact ⟨{b₀}, Finpartition.mem_bot_iff.mpr ⟨b₀, Finset.mem_univ b₀, rfl⟩,
            by simpa using (hcoal_by b₀ hb₀).symm⟩
      · by_cases hyu : T.Adj y u
        · exact ⟨{y}, Finpartition.mem_bot_iff.mpr ⟨y, Finset.mem_univ y, rfl⟩,
            by simpa using hcoal_by u ⟨huU, hyu⟩⟩
        · exact ⟨{x}, Finpartition.mem_bot_iff.mpr ⟨x, Finset.mem_univ x, rfl⟩,
            by simpa using hcoal_ax u ⟨huU, hyu⟩⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hP
      simp
  have hge : Fintype.card V ≤ T.coalitionNumber := by
    simpa [Finpartition.card_bot] using card_le_coalitionNumber_of_isCoalitionPartition hbot
  omega

/-- In a universal-vertex-free finite tree $T$ of order $n$ with $\mathcal{C}(T) = n - 1$, if
$\pi$ is a coalition partition of size $n - 1$ with doubleton part $U$, $x$ is a leaf with unique
neighbor $y$, $w$ is not dominated by $y$, and $U \subseteq N_T(w)$, then $T \cong P_5$. -/
theorem IsTree.iso_pathGraph_five_of_subset_neighborSet {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (huniv : ∀ v : V, ¬ T.IsUniversal v)
    (hcoal : T.coalitionNumber = Fintype.card V - 1)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsCoalitionPartition π)
    (hparts : π.parts.card = Fintype.card V - 1)
    {U : Finset V} (hU : U ∈ π.parts) (hUcard : U.card = 2)
    {x y : V} (hx : T.neighborSet x = {y})
    {w : V} (hw : w ≠ y ∧ ¬ T.Adj y w) (hUw : (U : Set V) ⊆ T.neighborSet w) :
    Nonempty (T ≃g pathGraph 5) := by
  classical
  have hn5 := five_le_card_of_not_isUniversal hT huniv hcoal
  have hpos : 1 ≤ Fintype.card V := by omega
  obtain ⟨_, _, _, _, hxc, hyc⟩ := leaf_support_notMem_closedNeighborSet hx hw
  have hxU : x ∉ U := fun h ↦ hxc (T.neighborSet_subset_closedNeighborSet w (hUw h))
  have hyU : y ∉ U := fun h ↦ hyc (T.neighborSet_subset_closedNeighborSet w (hUw h))
  obtain ⟨w₁, w₂, hw₁₂, hUeq⟩ := Finset.card_eq_two.mp hUcard
  have hw₁U : w₁ ∈ U := hUeq ▸ Finset.mem_insert_self w₁ {w₂}
  have hw₂U : w₂ ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
  have hww₁ : T.Adj w w₁ := hUw hw₁U
  have hww₂ : T.Adj w w₂ := hUw hw₂U
  have hw_only : ∀ z : V, T.Adj w z → z = w₁ ∨ z = w₂ := by
    intro w₃ hww₃
    by_contra hnot
    push Not at hnot
    have hw₃U : w₃ ∉ U := by
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnot
    have hw₃c : w₃ ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w w₃).mpr (Or.inr hww₃)
    have hw₃x : w₃ ≠ x := fun h ↦ hxc (h ▸ hw₃c)
    have hw₃y : w₃ ≠ y := fun h ↦ hyc (h ▸ hw₃c)
    have hyw₃ : T.Adj y w₃ :=
      (coalition_support_and_adj_of_forall_not_adj huniv hπ hU hUcard hparts hpos hx hxU hyU
        hU hxU hyU hw₃U hw₃x hw₃y
        (fun p hp ↦ not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hww₃ (hUw hp))).2
    have hnyw₁ : ¬ T.Adj y w₁ := fun hyw₁ ↦ hnot.1
      (eq_of_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hw.1.symm hww₃ hww₁ hyw₃ hyw₁)
    have hw₃_mem := singleton_mem_parts_of_notMem hU hUcard hparts hpos hw₃U
    have hyw₁ : T.Adj y w₁ :=
      (coalition_support_and_adj_of_forall_not_adj huniv hπ hU hUcard hparts hpos hx hxU hyU
        hw₃_mem (Finset.mem_singleton.not.mpr hw₃x.symm) (Finset.mem_singleton.not.mpr hw₃y.symm)
        (Finset.mem_singleton.not.mpr hnot.1.symm) (fun h ↦ hxU (h ▸ hw₁U))
        (fun h ↦ hyU (h ▸ hw₁U))
        (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸
          not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hww₁ hww₃)).2
    exact hnyw₁ hyw₁
  have hcov : ∀ z : V, z = x ∨ z = y ∨ z = w ∨ z = w₁ ∨ z = w₂ := by
    intro z
    by_contra hnot
    push Not at hnot
    obtain ⟨hzx, hzy, hzw, hzw₁, hzw₂⟩ := hnot
    have hzU : z ∉ U := by
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hzw₁, hzw₂⟩
    have hwwz := adj_of_notMem_doubleton_of_not_dom huniv hπ hU hUcard hparts hpos hx hxU hyU
      hw hzU hzx hzy hzw
    exact (hw_only z hwwz).elim hzw₁ hzw₂
  exact iso_pathGraph_five_of_five_cover hT hx hw hww₁ hww₂ hw₁₂ hw_only hcov

/-- In a universal-vertex-free finite tree $T$ of order $n$ with $\mathcal{C}(T) = n - 1$, if
$\pi$ is a coalition partition of size $n - 1$ with doubleton part $U$, $x$ is a leaf with unique
neighbor $y$, $w$ is not dominated by $y$, and $U \subseteq N_T[w]$, then $T \cong P_5$. -/
theorem IsTree.iso_pathGraph_five_of_subset_closedNeighborSet {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (huniv : ∀ v : V, ¬ T.IsUniversal v)
    (hcoal : T.coalitionNumber = Fintype.card V - 1)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsCoalitionPartition π)
    (hparts : π.parts.card = Fintype.card V - 1)
    {U : Finset V} (hU : U ∈ π.parts) (hUcard : U.card = 2)
    {x y : V} (hx : T.neighborSet x = {y})
    {w : V} (hw : w ≠ y ∧ ¬ T.Adj y w) (hUw : (U : Set V) ⊆ T.closedNeighborSet w) :
    Nonempty (T ≃g pathGraph 5) := by
  classical
  by_cases hsubN : (U : Set V) ⊆ T.neighborSet w
  · exact IsTree.iso_pathGraph_five_of_subset_neighborSet hT huniv hcoal hπ hparts hU hUcard
      hx hw hsubN
  · have hn5 := five_le_card_of_not_isUniversal hT huniv hcoal
    have hpos : 1 ≤ Fintype.card V := by omega
    obtain ⟨_, _, _, _, hxc, hyc⟩ := leaf_support_notMem_closedNeighborSet hx hw
    have hxU : x ∉ U := fun h ↦ hxc (hUw h)
    have hyU : y ∉ U := fun h ↦ hyc (hUw h)
    have hwU : w ∈ U := by
      by_contra hnwU
      exact hsubN fun z hzU ↦ ((T.mem_closedNeighborSet w z).mp (hUw hzU)).resolve_left
        fun hzw ↦ hnwU (hzw ▸ hzU)
    obtain ⟨w₁, hw₁U, hw₁w⟩ := Finset.exists_mem_ne (by omega : 1 < U.card) w
    have hUeq : U = {w, w₁} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hwU (Finset.singleton_subset_iff.mpr hw₁U))
      (by rw [Finset.card_pair hw₁w.symm, hUcard])).symm
    have hww₁ : T.Adj w w₁ := ((T.mem_closedNeighborSet w w₁).mp (hUw hw₁U)).resolve_left hw₁w
    have hall_adj_w : ∀ z : V, z ≠ x → z ≠ y → z ≠ w → T.Adj w z := fun z hzx hzy hzw ↦ by
      by_cases hzw₁ : z = w₁
      · exact hzw₁ ▸ hww₁
      · have hzU : z ∉ U := by
          rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hzw, hzw₁⟩
        exact adj_of_notMem_doubleton_of_not_dom huniv hπ hU hUcard hparts hpos hx hxU hyU
          hw hzU hzx hzy hzw
    have hex_w₂ : ∃ w₂ : V, w₂ ∉ ({x, y, w, w₁} : Finset V) := by
      by_contra hall4
      push Not at hall4
      have hsub4 : (Finset.univ : Finset V) ⊆ {x, y, w, w₁} := fun z _ ↦ hall4 z
      have hle4 : Fintype.card V ≤ ({x, y, w, w₁} : Finset V).card := by
        simpa using Finset.card_le_card hsub4
      have hc4 : ({x, y, w, w₁} : Finset V).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)
      omega
    obtain ⟨w₂, hw₂_not4⟩ := hex_w₂
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₂_not4
    obtain ⟨hw₂x, hw₂y, hw₂w, hw₂w₁⟩ := hw₂_not4
    have hww₂ : T.Adj w w₂ := hall_adj_w w₂ hw₂x hw₂y hw₂w
    have hw₂U : w₂ ∉ U := by
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hw₂w, hw₂w₁⟩
    have hw₂_mem := singleton_mem_parts_of_notMem hU hUcard hparts hpos hw₂U
    obtain ⟨hc_y, hyw₁⟩ := coalition_support_and_adj_of_forall_not_adj huniv hπ hU hUcard hparts
      hpos hx hxU hyU hw₂_mem (Finset.mem_singleton.not.mpr (Ne.symm hw₂x))
      (Finset.mem_singleton.not.mpr (Ne.symm hw₂y))
      (Finset.mem_singleton.not.mpr (Ne.symm hw₂w₁)) (fun h ↦ hxU (h ▸ hw₁U))
      (fun h ↦ hyU (h ▸ hw₁U))
      (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸
        not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hww₁ hww₂)
    have hw_only : ∀ z : V, T.Adj w z → z = w₁ ∨ z = w₂ := by
      intro w₃ hww₃
      by_contra hnot
      push Not at hnot
      have hw₃c : w₃ ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w w₃).mpr (Or.inr hww₃)
      rcases adj_or_adj_of_isDominatingSet_pair (p := w₂) (q := y)
          (by simpa using hc_y.isDominatingSet_union) hnot.2 (fun h ↦ hyc (h ▸ hw₃c)) with
        hadj₂ | hadjy
      · exact not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hww₃ hww₂ hadj₂
      · exact hnot.1 (eq_of_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hw.1.symm
          hww₃ hww₁ hadjy.symm hyw₁)
    have hcov : ∀ z : V, z = x ∨ z = y ∨ z = w ∨ z = w₁ ∨ z = w₂ := fun z ↦ by
      by_cases hzx : z = x
      · exact Or.inl hzx
      by_cases hzy : z = y
      · exact Or.inr (Or.inl hzy)
      by_cases hzw : z = w
      · exact Or.inr (Or.inr (Or.inl hzw))
      exact Or.inr (Or.inr (Or.inr (hw_only z (hall_adj_w z hzx hzy hzw))))
    exact iso_pathGraph_five_of_five_cover hT hx hw hww₁ hww₂ (Ne.symm hw₂w₁) hw_only hcov

/-- In a universal-vertex-free finite tree $T$ of order $n$ with $\mathcal{C}(T) = n - 1$, if
$\pi$ is a coalition partition of size $n - 1$ with doubleton part $U$, $x$ is a leaf with unique
neighbor $y$, and $y \in U$, then $T \cong P_5$ or $T \cong S(2, 1)$. -/
theorem IsTree.iso_of_support_mem_doubleton {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (huniv : ∀ v : V, ¬ T.IsUniversal v)
    (hcoal : T.coalitionNumber = Fintype.card V - 1)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsCoalitionPartition π)
    (hparts : π.parts.card = Fintype.card V - 1)
    {U : Finset V} (hU : U ∈ π.parts) (hUcard : U.card = 2)
    {x y : V} (hx : T.neighborSet x = {y}) (hyU : y ∈ U) :
    Nonempty (T ≃g pathGraph 5) ∨ Nonempty (T ≃g doubleStar 2 1) := by
  classical
  have hn5 := five_le_card_of_not_isUniversal hT huniv hcoal
  have hpos : 1 ≤ Fintype.card V := by omega
  have hUne := IsTree.ne_leaf_pair_of_coalition_card_sub_one hT huniv hcoal hπ hparts hU hUcard hx
  obtain ⟨z, hzU, hzy⟩ := Finset.exists_mem_ne (by omega : 1 < U.card) y
  have hUeq : U = {y, z} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hyU (Finset.singleton_subset_iff.mpr hzU))
    (by rw [Finset.card_pair hzy.symm, hUcard])).symm
  have hzx : z ≠ x := fun h ↦ hUne (by rw [hUeq, h, Finset.pair_comm])
  have hxU : x ∉ U := by
    rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨T.ne_of_adj ((adj_of_neighborSet_eq_singleton hx).mpr rfl), hzx.symm⟩
  have hnU_dom := not_isDominatingSet_part_of_not_isUniversal huniv hπ hU
  rw [isDominatingSet_iff] at hnU_dom
  push Not at hnU_dom
  obtain ⟨w, hwU, hw_nadj⟩ := hnU_dom
  have hwy : w ≠ y := fun h ↦ hwU (h ▸ hyU)
  have hwz : w ≠ z := fun h ↦ hwU (h ▸ hzU)
  have hnyw : ¬ T.Adj y w := fun h ↦ hw_nadj y hyU h.symm
  have hnzw : ¬ T.Adj z w := fun h ↦ hw_nadj z hzU h.symm
  obtain ⟨_, hxy, hwx, hnxw, hxc, hyc⟩ := leaf_support_notMem_closedNeighborSet hx ⟨hwy, hnyw⟩
  have hx_mem := singleton_mem_parts_of_notMem hU hUcard hparts hpos hxU
  obtain ⟨P, hP, hc_x⟩ := ((isCoalitionPartition_iff T π).mp hπ).1 {x} hx_mem
    (not_isDominatingSet_part_of_not_isUniversal huniv hπ hx_mem)
  have hPU : P ≠ U := by
    rintro rfl
    obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff T _).mp hc_x.isDominatingSet_union w
      (by simp [hwx, hwU])
    rcases hu with hux | huU
    · exact hnxw ((Finset.mem_singleton.mp hux) ▸ hadj.symm)
    · exact hw_nadj u huU hadj
  obtain ⟨w₁, rfl⟩ := Finset.card_eq_one.mp
    ((card_part_eq_one_of_ne_doubleton hU (by omega) hparts hpos).2 P hP hPU)
  have hw₁U : w₁ ∉ U := fun h ↦
    hPU (eq_of_mem_parts_of_mem hP hU (Finset.mem_singleton_self w₁) h)
  have hw₁x : w₁ ≠ x := fun h ↦ Finset.disjoint_left.mp hc_x.disjoint
    (Finset.mem_singleton_self x) (h ▸ Finset.mem_singleton_self x)
  have hdom_xw₁ : T.IsDominatingSet (({x} : Set V) ∪ ({w₁} : Set V)) := by
    simpa using hc_x.isDominatingSet_union
  have hww₁ : T.Adj w w₁ := by
    by_cases hw₁w : w = w₁
    · rw [← hw₁w] at hdom_xw₁
      rcases adj_or_adj_of_isDominatingSet_pair hdom_xw₁ hzx hwz.symm with hadjx | hadjw
      · exact absurd ((adj_of_neighborSet_eq_singleton hx).mp hadjx.symm) hzy
      · exact absurd hadjw hnzw
    · exact (adj_or_adj_of_isDominatingSet_pair hdom_xw₁ hwx hw₁w).resolve_left
        fun h ↦ hnxw h.symm
  have hw_only : ∀ w₂ : V, T.Adj w w₂ → w₂ = w₁ := by
    intro w₂ hww₂
    by_contra hw₂₁
    have hw₂c : w₂ ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w w₂).mpr (Or.inr hww₂)
    rcases adj_or_adj_of_isDominatingSet_pair hdom_xw₁ (fun h ↦ hxc (h ▸ hw₂c)) hw₂₁ with
      hadjx | hadj₁
    · exact hyc (((adj_of_neighborSet_eq_singleton hx).mp hadjx.symm) ▸ hw₂c)
    · exact not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hww₂ hww₁ hadj₁
  have hcov : ∀ q : V, q = x ∨ q = y ∨ q = z ∨ q = w ∨ q = w₁ := by
    intro q
    by_contra hnot
    push Not at hnot
    obtain ⟨hqx, hqy, hqz, hqw, hqw₁⟩ := hnot
    have hqU : q ∉ U := by
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hqy, hqz⟩
    have hq_mem := singleton_mem_parts_of_notMem hU hUcard hparts hpos hqU
    obtain ⟨Q, hQ, hc_q⟩ := ((isCoalitionPartition_iff T π).mp hπ).1 {q} hq_mem
      (not_isDominatingSet_part_of_not_isUniversal huniv hπ hq_mem)
    have hQ_choice : Q = {x} ∨ Q = U := by
      rcases mem_leaf_or_support_of_isDominatingSet hx hc_q.isDominatingSet_union with
        (hxq | hxQ) | (hyq | hyQ)
      · exact absurd (Finset.mem_singleton.mp hxq).symm hqx
      · exact Or.inl (eq_of_mem_parts_of_mem hQ hx_mem hxQ (Finset.mem_singleton_self x))
      · exact absurd (Finset.mem_singleton.mp hyq).symm hqy
      · exact Or.inr (eq_of_mem_parts_of_mem hQ hU hyQ hyU)
    rcases hQ_choice with rfl | rfl
    · rcases adj_or_adj_of_isDominatingSet_pair (by simpa using hc_q.isDominatingSet_union)
          hqw.symm hwx with hadjq | hadjx
      · exact hqw₁ (hw_only q hadjq)
      · exact hnxw hadjx.symm
    · obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff T _).mp hc_q.isDominatingSet_union w
        (by simp [hqw.symm, hwU])
      rcases hu with huq | huU
      · exact hqw₁ (hw_only q ((Finset.mem_singleton.mp huq) ▸ hadj))
      · exact hw_nadj u huU hadj
  have hcard5 := card_eq_five_of_cover hxy hzx.symm hwx.symm hw₁x.symm hzy.symm hwy.symm
    (fun h ↦ hw₁U (h ▸ hyU)) hwz.symm (fun h ↦ hw₁U (h ▸ hzU)) (T.ne_of_adj hww₁) hcov
  exact iso_pathGraph_five_or_doubleStar_of_card_eq_five hT huniv hcard5

/-- In a universal-vertex-free finite tree $T$ of order $n$ with $\mathcal{C}(T) = n - 1$, if
$\pi$ is a coalition partition of size $n - 1$ with doubleton part $U$, $x$ is a leaf with unique
neighbor $y$, $y \notin U$, and $x \notin U$, then $T \cong P_5$ or $T \cong S(2, 1)$. -/
theorem IsTree.iso_of_leaf_notMem_doubleton {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (huniv : ∀ v : V, ¬ T.IsUniversal v)
    (hcoal : T.coalitionNumber = Fintype.card V - 1)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsCoalitionPartition π)
    (hparts : π.parts.card = Fintype.card V - 1)
    {U : Finset V} (hU : U ∈ π.parts) (hUcard : U.card = 2)
    {x y : V} (hx : T.neighborSet x = {y}) (hyU : y ∉ U) (hxU : x ∉ U) :
    Nonempty (T ≃g pathGraph 5) ∨ Nonempty (T ≃g doubleStar 2 1) := by
  classical
  have hn5 := five_le_card_of_not_isUniversal hT huniv hcoal
  have hpos : 1 ≤ Fintype.card V := by omega
  have hex_w : ∃ w : V, w ≠ y ∧ ¬ T.Adj y w := by
    have hy := huniv y
    simp only [IsUniversal, not_forall] at hy
    obtain ⟨w, hyw, hn⟩ := hy
    exact ⟨w, hyw.symm, hn⟩
  obtain ⟨w, hw⟩ := hex_w
  by_cases hUcw : (U : Set V) ⊆ T.closedNeighborSet w
  · exact Or.inl (IsTree.iso_pathGraph_five_of_subset_closedNeighborSet hT huniv hcoal hπ hparts
      hU hUcard hx hw hUcw)
  · obtain ⟨_, hxy, hwx, hnxw, hxc, hyc⟩ := leaf_support_notMem_closedNeighborSet hx hw
    have hex_z₁ : ∃ z₁ ∈ U, z₁ ∉ T.closedNeighborSet w := by
      by_contra hall; push Not at hall; exact hUcw fun z hz ↦ hall z hz
    obtain ⟨z₁, hz₁U, hz₁_ncw⟩ := hex_z₁
    have hz₁w : z₁ ≠ w := fun h ↦ hz₁_ncw (h ▸ T.self_mem_closedNeighborSet w)
    have hnwz₁ : ¬ T.Adj w z₁ := fun h ↦ hz₁_ncw ((T.mem_closedNeighborSet w z₁).mpr (Or.inr h))
    obtain ⟨z₂, hz₂U, hz₂₁⟩ := Finset.exists_mem_ne (by omega : 1 < U.card) z₁
    have hUeq : U = {z₁, z₂} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hz₁U (Finset.singleton_subset_iff.mpr hz₂U))
      (by rw [Finset.card_pair hz₂₁.symm, hUcard])).symm
    have hz₁x : z₁ ≠ x := fun h ↦ hxU (h ▸ hz₁U)
    have hz₁y : z₁ ≠ y := fun h ↦ hyU (h ▸ hz₁U)
    have hz₂_cw : z₂ ∈ T.closedNeighborSet w := by
      by_contra hz₂_ncw
      have hwU : w ∉ U := fun h ↦ by
        rcases Finset.mem_insert.mp (hUeq ▸ h) with rfl | hwz₂
        · exact hz₁w rfl
        · exact hz₂_ncw ((Finset.mem_singleton.mp hwz₂) ▸ T.self_mem_closedNeighborSet w)
      have hadj_yw := (coalition_support_and_adj_of_forall_not_adj huniv hπ hU hUcard hparts hpos
        hx hxU hyU hU hxU hyU hwU hwx hw.1 fun p hp ↦ fun hadj ↦ by
          have hpcw := (T.mem_closedNeighborSet w p).mpr (Or.inr hadj)
          rcases Finset.mem_insert.mp (hUeq ▸ hp) with rfl | hpz₂
          · exact hz₁_ncw hpcw
          · exact hz₂_ncw ((Finset.mem_singleton.mp hpz₂) ▸ hpcw)).2
      exact hw.2 hadj_yw
    have hcov_cw : ∀ z : V, z = x ∨ z = y ∨ z = z₁ ∨ z ∈ T.closedNeighborSet w := by
      intro z
      by_contra hnot
      push Not at hnot
      obtain ⟨hzx, hzy, hzz₁, hzcw⟩ := hnot
      have hzU : z ∉ U := by
        rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hzz₁, fun h ↦ hzcw (h ▸ hz₂_cw)⟩
      have hwz := adj_of_notMem_doubleton_of_not_dom huniv hπ hU hUcard hparts hpos hx hxU hyU
        hw hzU hzx hzy (fun h ↦ hzcw (h ▸ T.self_mem_closedNeighborSet w))
      exact hzcw ((T.mem_closedNeighborSet w z).mpr (Or.inr hwz))
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hw_deg1 : 1 ≤ (T.neighborFinset w).card := by
      rw [T.card_neighborFinset_eq_degree]
      exact hT.minDegree_eq_one_of_nontrivial ▸ T.minDegree_le_degree w
    have hk1 : (T.neighborFinset w).card = 1 := by
      by_contra hne1
      have hk2 : 2 ≤ (T.neighborFinset w).card := by omega
      have hdom_by_y : ∀ u ∈ T.neighborFinset w, u ≠ z₂ →
          ∀ u' ∈ T.neighborFinset w, u' ≠ u → T.Adj y u' := by
        intro u hu_nb huz₂ u' hu'_nb hu'u
        have hwu : T.Adj w u := (T.mem_neighborFinset w u).mp hu_nb
        have hwu' : T.Adj w u' := (T.mem_neighborFinset w u').mp hu'_nb
        have hucw : u ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w u).mpr (Or.inr hwu)
        have hu'cw : u' ∈ T.closedNeighborSet w :=
          (T.mem_closedNeighborSet w u').mpr (Or.inr hwu')
        have huU : u ∉ U := by
          rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hz₁_ncw (h ▸ hucw), huz₂⟩
        have hu_mem := singleton_mem_parts_of_notMem hU hUcard hparts hpos huU
        exact (coalition_support_and_adj_of_forall_not_adj huniv hπ hU hUcard hparts hpos hx
          hxU hyU hu_mem (Finset.mem_singleton.not.mpr fun h ↦ hxc (h.symm ▸ hucw))
          (Finset.mem_singleton.not.mpr fun h ↦ hyc (h.symm ▸ hucw))
          (Finset.mem_singleton.not.mpr hu'u) (fun h ↦ hxc (h ▸ hu'cw)) (fun h ↦ hyc (h ▸ hu'cw))
          (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸
            not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hwu' hwu)).2
      obtain ⟨w₁, hw₁_nb, hw₁z₂⟩ := Finset.exists_mem_ne hk2 z₂
      obtain ⟨w₂, hw₂_nb, hw₂w₁⟩ := Finset.exists_mem_ne hk2 w₁
      have hww₁ : T.Adj w w₁ := (T.mem_neighborFinset w w₁).mp hw₁_nb
      have hww₂ : T.Adj w w₂ := (T.mem_neighborFinset w w₂).mp hw₂_nb
      have hyw₂ : T.Adj y w₂ := hdom_by_y w₁ hw₁_nb hw₁z₂ w₂ hw₂_nb hw₂w₁
      have hnyw₁ : ¬ T.Adj y w₁ := fun hyw₁ ↦
        hw₂w₁ (eq_of_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hw.1.symm
          hww₂ hww₁ hyw₂ hyw₁)
      have hw₂z₂ : w₂ = z₂ := by
        by_contra hw₂z₂
        exact hnyw₁ (hdom_by_y w₂ hw₂_nb hw₂z₂ w₁ hw₁_nb hw₂w₁.symm)
      subst hw₂z₂
      have hw_only : ∀ u ∈ T.neighborFinset w, u = w₁ ∨ u = w₂ := fun u hu_nb ↦ by
        by_cases huw₁ : u = w₁
        · exact Or.inl huw₁
        · exact Or.inr (eq_of_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hw.1.symm
            ((T.mem_neighborFinset w u).mp hu_nb) hww₂
            (hdom_by_y w₁ hw₁_nb hw₁z₂ u hu_nb huw₁) hyw₂)
      have hwU : w ∉ U := by
        rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hz₁w.symm, T.ne_of_adj hww₂⟩
      have hw_mem := singleton_mem_parts_of_notMem hU hUcard hparts hpos hwU
      have hyz₁ : T.Adj y z₁ :=
        (coalition_support_and_adj_of_forall_not_adj huniv hπ hU hUcard hparts hpos hx hxU hyU
          hw_mem (Finset.mem_singleton.not.mpr hwx.symm) (Finset.mem_singleton.not.mpr hw.1.symm)
          (Finset.mem_singleton.not.mpr hz₁w) hz₁x hz₁y
          (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ fun h ↦ hnwz₁ h.symm)).2
      have hw₁cw : w₁ ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w w₁).mpr (Or.inr hww₁)
      have hw₂cw : w₂ ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w w₂).mpr (Or.inr hww₂)
      have hnz₁w₁ : ¬ T.Adj z₁ w₁ := fun hz₁w₁ ↦
        not_five_cycle_of_isAcyclic hT.isAcyclic
          (fun h : z₁ = w₂ ↦ hz₁_ncw (h ▸ hw₂cw)) hz₁w hw.1.symm
          (fun h : y = w₁ ↦ hyc (h ▸ hw₁cw)) hw₂w₁
          hyz₁.symm hyw₂ hww₂.symm hww₁ hz₁w₁
      have hx_mem := singleton_mem_parts_of_notMem hU hUcard hparts hpos hxU
      obtain ⟨P, hP, hc_x⟩ := ((isCoalitionPartition_iff T π).mp hπ).1 {x} hx_mem
        (not_isDominatingSet_part_of_not_isUniversal huniv hπ hx_mem)
      by_cases hPU : P = U
      · rw [hPU] at hc_x
        have hw₁_not : w₁ ∉ (({x} : Finset V) : Set V) ∪ (U : Set V) := by
          rw [hUeq]
          simp only [Set.mem_union, Finset.mem_coe, Finset.mem_singleton, Finset.mem_insert,
            not_or]
          exact ⟨fun h ↦ hxc (h ▸ hw₁cw), fun h ↦ hz₁_ncw (h ▸ hw₁cw), hw₂w₁.symm⟩
        obtain ⟨q, hq, hadj⟩ := (isDominatingSet_iff T _).mp hc_x.isDominatingSet_union w₁ hw₁_not
        rcases hq with hqx | hqU
        · exact hyc (((adj_of_neighborSet_eq_singleton hx).mp
            ((Finset.mem_singleton.mp hqx) ▸ hadj.symm)) ▸ hw₁cw)
        · rcases Finset.mem_insert.mp (hUeq ▸ hqU) with rfl | hqw₂
          · exact hnz₁w₁ hadj.symm
          · exact not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hww₁ hww₂
              ((Finset.mem_singleton.mp hqw₂) ▸ hadj)
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp
          ((card_part_eq_one_of_ne_doubleton hU (by omega) hparts hpos).2 P hP hPU)
        have hpU : p ∉ U := fun h ↦ hPU (eq_of_mem_parts_of_mem hP hU
          (Finset.mem_singleton_self p) h)
        have hpx : p ≠ x := fun h ↦ Finset.disjoint_left.mp hc_x.disjoint
          (Finset.mem_singleton_self x) (h ▸ Finset.mem_singleton_self x)
        have hdom_xp : T.IsDominatingSet (({x} : Set V) ∪ ({p} : Set V)) := by
          simpa using hc_x.isDominatingSet_union
        rcases hcov_cw p with hp | hp | hp | hpcw
        · exact hpx hp
        · rw [hp] at hdom_xp
          exact (adj_or_adj_of_isDominatingSet_pair hdom_xp hwx hw.1).elim
            (fun h ↦ hnxw h.symm) (fun h ↦ hw.2 h.symm)
        · exact hpU (hp ▸ hz₁U)
        · rcases (T.mem_closedNeighborSet w p).mp hpcw with rfl | hwp
          · exact (adj_or_adj_of_isDominatingSet_pair hdom_xp hz₁x hz₁w).elim
              (fun h ↦ hyU (((adj_of_neighborSet_eq_singleton hx).mp h.symm) ▸ hz₁U))
              (fun h ↦ hnwz₁ h.symm)
          · rcases hw_only p ((T.mem_neighborFinset w p).mpr hwp) with rfl | hpw₂
            · exact (adj_or_adj_of_isDominatingSet_pair hdom_xp
                (fun h : w₂ = x ↦ hxU (h ▸ hz₂U)) hw₂w₁).elim
                (fun h ↦ hyU (((adj_of_neighborSet_eq_singleton hx).mp h.symm) ▸ hz₂U))
                (not_adj_of_mem_neighborSet_of_isAcyclic hT.isAcyclic hww₂ hww₁)
            · exact hpU (hpw₂ ▸ hz₂U)
    obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hk1
    have hww₁ : T.Adj w w₁ :=
      (T.mem_neighborFinset w w₁).mp (hw₁_eq ▸ Finset.mem_singleton_self w₁)
    have hw₁c : w₁ ∈ T.closedNeighborSet w := (T.mem_closedNeighborSet w w₁).mpr (Or.inr hww₁)
    have hcov5 : ∀ z : V, z = x ∨ z = y ∨ z = z₁ ∨ z = w ∨ z = w₁ := fun z ↦ by
      rcases hcov_cw z with h | h | h | hzcw
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases (T.mem_closedNeighborSet w z).mp hzcw with hzw | hwz
        · exact Or.inr (Or.inr (Or.inr (Or.inl hzw)))
        · have hz_in : z ∈ ({w₁} : Finset V) := hw₁_eq ▸ (T.mem_neighborFinset w z).mpr hwz
          exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hz_in))))
    have hcard5 := card_eq_five_of_cover hxy hz₁x.symm hwx.symm (fun h ↦ hxc (h ▸ hw₁c))
      hz₁y.symm hw.1.symm (fun h ↦ hyc (h ▸ hw₁c)) hz₁w (fun h ↦ hz₁_ncw (h ▸ hw₁c))
      (T.ne_of_adj hww₁) hcov5
    exact iso_pathGraph_five_or_doubleStar_of_card_eq_five hT huniv hcard5

end StructuralClaims

/-! ### 4. Main Characterization and Order-$7$ Upper Bound -/

section MainTheorems

private lemma degree_le_two_of_leaves_subset_doubleton {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn5 : 5 ≤ Fintype.card V)
    {U : Finset V} (hUcard : U.card = 2) (hleaves : ∀ x : V, T.IsLeaf x → x ∈ U) :
    ∀ v : V, T.degree v ≤ 2 := by
  classical
  intro v₀
  by_contra hgt
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_ge1 : ∀ v : V, 1 ≤ T.degree v := fun v ↦
    hT.minDegree_eq_one_of_nontrivial ▸ T.minDegree_le_degree v
  let L : Finset V := Finset.univ.filter fun v : V ↦ T.degree v = 1
  let S : Finset V := Finset.univ \ L
  have hsubL : L ⊆ Finset.univ := Finset.subset_univ L
  have hLU : L ⊆ U := fun x hx ↦
    hleaves x (isLeaf_iff_degree_eq_one.mpr (Finset.mem_filter.mp hx).2)
  have hL_le2 : L.card ≤ 2 := (Finset.card_le_card hLU).trans_eq hUcard
  have hLS_card : S.card + L.card = Fintype.card V := by
    simpa [S] using Finset.card_sdiff_add_card_eq_card hsubL
  have hLS_sum : (∑ v ∈ S, T.degree v) + (∑ v ∈ L, T.degree v) = ∑ v : V, T.degree v :=
    Finset.sum_sdiff hsubL
  have hsumL : ∑ v ∈ L, T.degree v = L.card := by
    calc ∑ v ∈ L, T.degree v
        = ∑ _v ∈ L, 1 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = L.card := by simp
  have hv₀S : v₀ ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀,
    fun h ↦ by have := (Finset.mem_filter.mp h).2; omega⟩
  have hsplitS := Finset.add_sum_erase S (fun v ↦ T.degree v) hv₀S
  have hcard_erS := Finset.card_erase_add_one hv₀S
  have hsum_erS_ge : 2 * (S.erase v₀).card ≤ ∑ v ∈ S.erase v₀, T.degree v := by
    calc 2 * (S.erase v₀).card
        = ∑ _v ∈ S.erase v₀, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S.erase v₀, T.degree v := Finset.sum_le_sum fun v hv ↦ by
          have hv1 := hdeg_ge1 v
          have hvnL := (Finset.mem_sdiff.mp (Finset.erase_subset _ _ hv)).2
          have hvne1 : T.degree v ≠ 1 := fun h ↦
            hvnL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          omega
  have hedg := hT.card_edgeFinset
  have hsum_edges := T.sum_degrees_eq_twice_card_edges
  omega

/-- A finite tree $T$ of order $n$ satisfies $\mathcal{C}(T) = n - 1$ if and only if $T$ is
isomorphic to $K_{1,3}$, $P_5$, $P_6$, or $S(2, 1)$. -/
theorem IsTree.coalitionNumber_eq_card_sub_one_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.coalitionNumber = Fintype.card V - 1 ↔
      Nonempty (T ≃g starGraph (0 : Fin 4)) ∨
      Nonempty (T ≃g pathGraph 5) ∨
      Nonempty (T ≃g pathGraph 6) ∨
      Nonempty (T ≃g doubleStar 2 1) := by
  classical
  constructor
  · intro hcoal
    by_cases hex_univ : ∃ u : V, T.IsUniversal u
    · obtain ⟨u, hu⟩ := hex_univ
      exact Or.inl (iso_starGraph_four_of_isUniversal hT hcoal hu)
    · push Not at hex_univ
      have hn5 := five_le_card_of_not_isUniversal hT hex_univ hcoal
      obtain ⟨π, hπ, hcard_π⟩ := T.exists_isCoalitionPartition_card_eq_coalitionNumber
      have hparts : π.parts.card = Fintype.card V - 1 := hcard_π.trans hcoal
      obtain ⟨U, hU, hUcard⟩ := exists_doubleton_part_of_card_sub_one π hparts (by omega)
      by_cases hex_leaf : ∃ x : V, T.IsLeaf x ∧ x ∉ U
      · obtain ⟨x, hx_leaf, hxU⟩ := hex_leaf
        obtain ⟨y, hxN⟩ := isLeaf_iff_exists_neighborSet_eq_singleton.mp hx_leaf
        by_cases hyU : y ∈ U
        · rcases IsTree.iso_of_support_mem_doubleton hT hex_univ hcoal hπ hparts hU hUcard hxN
              hyU with hP5 | hDS
          · exact Or.inr (Or.inl hP5)
          · exact Or.inr (Or.inr (Or.inr hDS))
        · rcases IsTree.iso_of_leaf_notMem_doubleton hT hex_univ hcoal hπ hparts hU hUcard hxN
              hyU hxU with hP5 | hDS
          · exact Or.inr (Or.inl hP5)
          · exact Or.inr (Or.inr (Or.inr hDS))
      · push Not at hex_leaf
        have hdeg2 := degree_le_two_of_leaves_subset_doubleton hT hn5 hUcard hex_leaf
        obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
        have hpath := e.coalitionNumber_eq.symm.trans hcoal
        rw [coalitionNumber_pathGraph] at hpath
        have hn56 : Fintype.card V = 5 ∨ Fintype.card V = 6 := by
          split_ifs at hpath <;> omega
        rcases hn56 with h5 | h6
        · exact Or.inr (Or.inl ⟨h5 ▸ e⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h6 ▸ e⟩))
  · intro h
    rcases h with h | h | h | h
    · obtain ⟨e⟩ := h
      rw [e.coalitionNumber_eq, Fintype.card_congr e.toEquiv, coalitionNumber_starGraph_four]
      simp
    · obtain ⟨e⟩ := h
      rw [e.coalitionNumber_eq, Fintype.card_congr e.toEquiv, coalitionNumber_pathGraph]
      simp
    · obtain ⟨e⟩ := h
      rw [e.coalitionNumber_eq, Fintype.card_congr e.toEquiv, coalitionNumber_pathGraph]
      simp
    · obtain ⟨e⟩ := h
      rw [e.coalitionNumber_eq, Fintype.card_congr e.toEquiv, coalitionNumber_doubleStar_two_one]
      decide

/-- Every finite tree $T$ of order $n \ge 7$ satisfies $\mathcal{C}(T) \le n - 2$. -/
theorem IsTree.coalitionNumber_le_card_sub_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 7 ≤ Fintype.card V) :
    T.coalitionNumber ≤ Fintype.card V - 2 := by
  have hcard_iso : ∀ {W : Type} [Fintype W] {H : SimpleGraph W},
      Nonempty (T ≃g H) → Fintype.card W ≤ 6 → False := fun ⟨e⟩ hle ↦ by
    have hc := Fintype.card_congr e.toEquiv; omega
  have hle : T.coalitionNumber ≤ Fintype.card V := T.coalitionNumber_le_card
  have hne0 : T.coalitionNumber ≠ Fintype.card V := fun h0 ↦ by
    obtain ⟨h4, _⟩ := (IsTree.coalitionNumber_eq_card_iff hT).mp h0; omega
  have hne1 : T.coalitionNumber ≠ Fintype.card V - 1 := fun h1 ↦ by
    rcases (IsTree.coalitionNumber_eq_card_sub_one_iff hT).mp h1 with h | h | h | h
    · exact hcard_iso h (by decide)
    · exact hcard_iso h (by decide)
    · exact hcard_iso h (by decide)
    · exact hcard_iso h (by decide)
  omega

end MainTheorems

end Papers.arxiv_2111_08945
