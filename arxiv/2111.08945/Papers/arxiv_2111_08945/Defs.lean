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

public import PaperLib.Combinatorics.Domination.Coalition
public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.PanDiamondFree
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Tactic.FinCases

/-!
# Core Definitions and Graph Families for Coalition Numbers of Trees

Formalizes the foundational graph constructions, structural families, and $\mathrm{CP}$-graph
predicates used in the study of coalition numbers of trees and coalition graphs of paths, under
standard Lean axioms:

1. **Concrete graph constructions**: the $5$-vertex bull graph `bullGraph` ($B / B_1$) and the
   $n$-vertex clique-with-pendant graph `k1JoinKnSubOne n y` obtained from $K_1 \cup K_{n-1}$ by
   adding one bridge edge.
2. **The family $\mathcal{F}_1$ (`InFamilyF1`)**: isolate-free graphs with no universal vertex and
   minimum degree $1$ whose coalition number equals their order, together with isomorphism
   invariance, universal-vertex and minimum-degree properties, and positive/negative benchmarks on
   `pathGraph 4`, `twoK2Graph`, `starGraph (0 : Fin 4)`, and `pathGraph 5`.
3. **The $18$-graph family $\mathcal{F}$ (`cpGraphFamily`, `IsCPGraphFamily`)**: realization of
   all $18$ $\mathrm{CP}$-graphs on canonical simple-graph carriers and pairwise non-isomorphism
   via degree-frequency invariants.
4. **Path-defined $\mathrm{CP}$-graphs (`DefinesCPGraph`, `IsCPGraph`, `ncPath`,
   `IsUniversalCoalitionPath`)**: coalition graphs realizable by coalition partitions of $P_k$,
   the counting function $\mathrm{NC}(P_k)$, and the equivalence between universal coalition paths
   and $\mathrm{NC}(P_k) = 18$.

## Main declarations

- **Bull graph & clique-with-pendant**: `bullGraph`, `instDecidableRelBullGraph`, `bullGraph_def`,
  `bullGraph_adj`, `connected_bullGraph`, `k1JoinKnSubOne`, `k1JoinKnSubOne_def`,
  `k1JoinKnSubOne_adj_inl_inl`, `k1JoinKnSubOne_adj_inr_inr`, `k1JoinKnSubOne_adj_inl_inr`,
  `k1JoinKnSubOne_adj_inr_inl`, `instDecidableRelK1JoinKnSubOne`, `k1JoinKnSubOneIsoZero`.
- **Family $\mathcal{F}_1$**: `InFamilyF1`, `inFamilyF1_def`, `inFamilyF1_iff`,
  `Iso.inFamilyF1_iff`, `InFamilyF1.not_isUniversal`, `InFamilyF1.minDegree_eq_one`,
  `InFamilyF1.iso_k2_sum_complete_of_not_connected`, `inFamilyF1_pathGraph_four`,
  `inFamilyF1_twoK2Graph`, `not_inFamilyF1_starGraph_four`, `not_inFamilyF1_pathGraph_five`.
- **18-graph family $\mathcal{F}$**: `cpGraphFamily`, `instFintypeCPGraphFamily`,
  `instDecidableEqCPGraphFamily`, `instDecidableRelCPGraphFamily`, `IsCPGraphFamily`,
  `isCPGraphFamily_def`, `isCPGraphFamily_iff`, `Iso.isCPGraphFamily_iff`, `cpGraphFamily_mem`,
  `isCPGraphFamily_of_iso_cpGraphFamily`, `cpGraphFamily_pairwise_not_iso`.
- **Path-defined $\mathrm{CP}$-graphs & universal coalition paths**: `DefinesCPGraph`,
  `definesCPGraph_def`, `definesCPGraph_iff`, `Iso.definesCPGraph_iff`, `IsCPGraph`,
  `isCPGraph_def`, `isCPGraph_iff`, `Iso.isCPGraph_iff`, `ncPath`, `ncPath_def`,
  `ncPath_le_eighteen`, `ncPath_eq_card_of_iff`, `IsUniversalCoalitionPath`,
  `isUniversalCoalitionPath_def`, `isUniversalCoalitionPath_iff`,
  `isUniversalCoalitionPath_iff_forall_isCPGraphFamily`, `isUniversalCoalitionPath_iff_ncPath_eq`.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`:
- Section 1.1: `bullGraph` ($B / B_1$), `cpGraphFamily`
  ($\mathcal{F}$), `IsCPGraphFamily`, and `IsUniversalCoalitionPath`.
- Section 2 (`\label{defn1}`, line 408): `InFamilyF1` ($\mathcal{F}_1$),
  `InFamilyF1.iso_k2_sum_complete_of_not_connected`, and `k1JoinKnSubOne`.
- Section 4: `DefinesCPGraph`, `IsCPGraph`, and `ncPath`
  ($\mathrm{NC}(P_k)$).

## Formalization Notes

None in the definitions formalized in this module; see `README.md#formalization-notes` for
source discrepancies in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

/-! ### 1. The Bull Graph and Joined Clique with Pendant -/

section ConcreteGraphs

/-- The $5$-vertex **bull graph** $B$ ($B_1$), formed by a triangle on vertices `0, 1, 2` together
with two disjoint pendant edges `{0, 3}` and `{1, 4}`. -/
def bullGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2, h3⟩ | h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all⟩

/-- Adjacency in `bullGraph` is decidable. -/
instance instDecidableRelBullGraph : DecidableRel bullGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
     (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
     (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1))

/-- Definitional expansion of `bullGraph`. -/
lemma bullGraph_def :
    bullGraph =
      { Adj := fun (u v : Fin 5) ↦
          (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
          (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
          (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
        symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2, h3⟩ | h | h | h | h <;> tauto⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨_, _, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all⟩ } :=
  rfl

/-- Adjacency characterization of `bullGraph`. -/
@[simp, grind =]
theorem bullGraph_adj {u v : Fin 5} :
    bullGraph.Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := Iff.rfl

/-- The bull graph `bullGraph` is connected. -/
theorem connected_bullGraph : bullGraph.Connected where
  preconnected u v := by
    have hreach (x : Fin 5) : bullGraph.Reachable 0 x := by
      fin_cases x
      · exact Reachable.rfl
      · exact (by decide : bullGraph.Adj 0 1).reachable
      · exact (by decide : bullGraph.Adj 0 2).reachable
      · exact (by decide : bullGraph.Adj 0 3).reachable
      · exact (by decide : bullGraph.Adj 0 1).reachable.trans
          (by decide : bullGraph.Adj 1 4).reachable
    exact (hreach u).symm.trans (hreach v)
  nonempty := ⟨0⟩

/-- The `n`-vertex graph obtained from the disjoint union $K_1 \cup K_{n-1}$ by adding a single
bridge edge joining the isolated vertex `Sum.inl 0` to `Sum.inr y` in $K_{n-1}$. -/
def k1JoinKnSubOne (n : ℕ) (y : Fin (n - 1)) : SimpleGraph (Fin 1 ⊕ Fin (n - 1)) :=
  ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - 1)))) ⊔
    SimpleGraph.edge (Sum.inl 0) (Sum.inr y)

/-- Definitional expansion of `k1JoinKnSubOne`. -/
lemma k1JoinKnSubOne_def (n : ℕ) (y : Fin (n - 1)) :
    k1JoinKnSubOne n y =
      (((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - 1)))) ⊔
        SimpleGraph.edge (Sum.inl 0) (Sum.inr y)) := rfl

/-- Left-component vertices in `k1JoinKnSubOne n y` have no edges between them. -/
@[simp]
lemma k1JoinKnSubOne_adj_inl_inl (n : ℕ) (y : Fin (n - 1)) (u v : Fin 1) :
    ¬ (k1JoinKnSubOne n y).Adj (.inl u) (.inl v) := by
  rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
  simp [k1JoinKnSubOne_def]

/-- Right-component vertices in `k1JoinKnSubOne n y` form a clique $K_{n-1}$. -/
@[simp, grind =]
lemma k1JoinKnSubOne_adj_inr_inr (n : ℕ) (y : Fin (n - 1)) (u v : Fin (n - 1)) :
    (k1JoinKnSubOne n y).Adj (.inr u) (.inr v) ↔ u ≠ v := by
  simp [k1JoinKnSubOne_def, SimpleGraph.edge_adj]

/-- The unique bridge edge between left and right components in `k1JoinKnSubOne n y` joins
`.inl u` to `.inr y`. -/
@[simp, grind =]
lemma k1JoinKnSubOne_adj_inl_inr (n : ℕ) (y : Fin (n - 1)) (u : Fin 1) (v : Fin (n - 1)) :
    (k1JoinKnSubOne n y).Adj (.inl u) (.inr v) ↔ v = y := by
  rw [Subsingleton.elim u 0]
  simp [k1JoinKnSubOne_def, SimpleGraph.edge_adj]

/-- Symmetric bridge-edge characterization in `k1JoinKnSubOne n y`. -/
@[simp, grind =]
lemma k1JoinKnSubOne_adj_inr_inl (n : ℕ) (y : Fin (n - 1)) (v : Fin (n - 1)) (u : Fin 1) :
    (k1JoinKnSubOne n y).Adj (.inr v) (.inl u) ↔ v = y := by
  rw [adj_comm, k1JoinKnSubOne_adj_inl_inr]

/-- Adjacency in `k1JoinKnSubOne n y` is decidable. -/
instance instDecidableRelK1JoinKnSubOne (n : ℕ) (y : Fin (n - 1)) :
    DecidableRel (k1JoinKnSubOne n y).Adj
  | .inl _, .inl _ => isFalse (by simp)
  | .inr u, .inr v => decidable_of_iff (u ≠ v) (k1JoinKnSubOne_adj_inr_inr n y u v).symm
  | .inl u, .inr v => decidable_of_iff (v = y) (k1JoinKnSubOne_adj_inl_inr n y u v).symm
  | .inr v, .inl u => decidable_of_iff (v = y) (k1JoinKnSubOne_adj_inr_inl n y v u).symm

/-- For `2 ≤ n`, `k1JoinKnSubOne n y` is isomorphic to `k1JoinKnSubOne n ⟨0, by omega⟩`
regardless of the chosen attachment vertex `y : Fin (n - 1)`. -/
def k1JoinKnSubOneIsoZero {n : ℕ} {y : Fin (n - 1)} (hn : 2 ≤ n) :
    k1JoinKnSubOne n y ≃g k1JoinKnSubOne n ⟨0, by omega⟩ where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin 1)) (Equiv.swap y ⟨0, by omega⟩)
  map_rel_iff' {a b} := by
    rcases a with u | u <;> rcases b with v | v
    · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl,
        k1JoinKnSubOne_adj_inl_inl]
    · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
        k1JoinKnSubOne_adj_inl_inr, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
        k1JoinKnSubOne_adj_inr_inl, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, k1JoinKnSubOne_adj_inr_inr, ne_eq,
        EmbeddingLike.apply_eq_iff_eq]

end ConcreteGraphs

/-! ### 2. The Family $\mathcal{F}_1$ -/

section FamilyF1

/-- The graph family $\mathcal{F}_1$ of isolate-free graphs with vertex partition
$V(G) = \{x, y, w\} \cup P \cup Q$ ($|P \cup Q| \ge 1$, and $|Q| \ge 2$ when $Q \ne \emptyset$)
such that $N_G(x) = \{y\}$, $N_G(w) = P \cup Q$, every $p \in P$ is adjacent to all of
$(P \cup Q) \setminus \{p\}$, $y$ is adjacent to every $q \in Q$, and no vertex of $Q$ is universal
in $G[Q]$. -/
def InFamilyF1 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (x y w : V) (P Q : Set V),
    x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
    Disjoint ({x, y, w} : Set V) P ∧
    Disjoint ({x, y, w} : Set V) Q ∧
    Disjoint P Q ∧
    ({x, y, w} ∪ P ∪ Q : Set V) = Set.univ ∧
    (P ∪ Q).Nonempty ∧
    (Q.Nonempty → ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, q₁ ≠ q₂) ∧
    G.neighborSet x = {y} ∧
    G.neighborSet w = P ∪ Q ∧
    (∀ p ∈ P, ∀ u ∈ P ∪ Q, u ≠ p → G.Adj p u) ∧
    (∀ q ∈ Q, G.Adj y q) ∧
    (∀ q ∈ Q, ∃ q' ∈ Q, q' ≠ q ∧ ¬ G.Adj q q')

/-- Definitional expansion of `InFamilyF1`. -/
lemma inFamilyF1_def {V : Type*} (G : SimpleGraph V) :
    InFamilyF1 G =
      (∃ (x y w : V) (P Q : Set V),
        x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
        Disjoint ({x, y, w} : Set V) P ∧
        Disjoint ({x, y, w} : Set V) Q ∧
        Disjoint P Q ∧
        ({x, y, w} ∪ P ∪ Q : Set V) = Set.univ ∧
        (P ∪ Q).Nonempty ∧
        (Q.Nonempty → ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, q₁ ≠ q₂) ∧
        G.neighborSet x = {y} ∧
        G.neighborSet w = P ∪ Q ∧
        (∀ p ∈ P, ∀ u ∈ P ∪ Q, u ≠ p → G.Adj p u) ∧
        (∀ q ∈ Q, G.Adj y q) ∧
        (∀ q ∈ Q, ∃ q' ∈ Q, q' ≠ q ∧ ¬ G.Adj q q')) := rfl

/-- Logical characterization of `InFamilyF1`. -/
@[grind =]
theorem inFamilyF1_iff {V : Type*} (G : SimpleGraph V) :
    InFamilyF1 G ↔
      ∃ (x y w : V) (P Q : Set V),
        x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
        Disjoint ({x, y, w} : Set V) P ∧
        Disjoint ({x, y, w} : Set V) Q ∧
        Disjoint P Q ∧
        ({x, y, w} ∪ P ∪ Q : Set V) = Set.univ ∧
        (P ∪ Q).Nonempty ∧
        (Q.Nonempty → ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, q₁ ≠ q₂) ∧
        G.neighborSet x = {y} ∧
        G.neighborSet w = P ∪ Q ∧
        (∀ p ∈ P, ∀ u ∈ P ∪ Q, u ≠ p → G.Adj p u) ∧
        (∀ q ∈ Q, G.Adj y q) ∧
        (∀ q ∈ Q, ∃ q' ∈ Q, q' ≠ q ∧ ¬ G.Adj q q') := Iff.rfl

private lemma inFamilyF1_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : InFamilyF1 G) (e : G ≃g H) : InFamilyF1 H := by
  obtain ⟨x, y, w, P, Q, hxy, hxw, hyw, hdP, hdQ, hdPQ, huniv, hne, hQ2, hxN, hwN, hP, hQ, hQn⟩ := h
  have hnb (v : V) : H.neighborSet (e v) = e '' G.neighborSet v := by
    ext z
    refine ⟨fun hz ↦ ⟨e.symm z, e.map_adj_iff.mp (by simpa using hz), e.apply_symm_apply z⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    exact e.map_adj_iff.mpr hu
  have htrip : ({e x, e y, e w} : Set W) = e '' ({x, y, w} : Set V) := by
    simp [Set.image_insert_eq]
  refine ⟨e x, e y, e w, e '' P, e '' Q,
    e.injective.ne hxy, e.injective.ne hxw, e.injective.ne hyw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [htrip]; exact (Set.disjoint_image_iff e.injective).mpr hdP
  · rw [htrip]; exact (Set.disjoint_image_iff e.injective).mpr hdQ
  · exact (Set.disjoint_image_iff e.injective).mpr hdPQ
  · rw [htrip, ← Set.image_union, ← Set.image_union, huniv]
    exact Set.image_univ_of_surjective e.surjective
  · rw [← Set.image_union]; exact hne.image e
  · intro hQe
    obtain ⟨q₁, hq₁, q₂, hq₂, hne12⟩ := hQ2 (Set.image_nonempty.mp hQe)
    exact ⟨e q₁, Set.mem_image_of_mem e hq₁, e q₂, Set.mem_image_of_mem e hq₂,
      e.injective.ne hne12⟩
  · rw [hnb, hxN, Set.image_singleton]
  · rw [hnb, hwN, Set.image_union]
  · rintro _ ⟨p, hp, rfl⟩ _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) hne'
    · exact e.map_adj_iff.mpr (hP p hp u (Or.inl hu) fun hup ↦ hne' (congrArg e hup))
    · exact e.map_adj_iff.mpr (hP p hp u (Or.inr hu) fun hup ↦ hne' (congrArg e hup))
  · rintro _ ⟨q, hq, rfl⟩; exact e.map_adj_iff.mpr (hQ q hq)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨q', hq', hne', hnadj⟩ := hQn q hq
    exact ⟨e q', Set.mem_image_of_mem e hq', e.injective.ne hne', fun hadj ↦
      hnadj (e.map_adj_iff.mp hadj)⟩

/-- Graph isomorphisms preserve membership in $\mathcal{F}_1$. -/
theorem Iso.inFamilyF1_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InFamilyF1 G ↔ InFamilyF1 H :=
  ⟨fun h ↦ inFamilyF1_of_iso h e, fun h ↦ inFamilyF1_of_iso h e.symm⟩

/-- No graph in $\mathcal{F}_1$ has a universal vertex. -/
theorem InFamilyF1.not_isUniversal {V : Type*} {G : SimpleGraph V} (h : InFamilyF1 G) (v : V) :
    ¬ G.IsUniversal v := by
  obtain ⟨x, y, w, P, Q, _, hxw, hyw, hdP, hdQ, _, huniv, _, _, hxN, hwN, _, _, _⟩ := h
  intro huv
  have hmem : v ∈ ({x, y, w} : Set V) ∪ P ∪ Q := huniv.symm ▸ Set.mem_univ v
  have hn_xw : ¬ G.Adj x w := by
    intro hadj
    have hw_in : w ∈ ({y} : Set V) := hxN ▸ hadj
    exact hyw (Set.mem_singleton_iff.mp hw_in).symm
  have hn_yw : ¬ G.Adj y w := by
    intro hadj
    have hy_in : y ∈ P ∪ Q := hwN ▸ hadj.symm
    rcases hy_in with hyP | hyQ
    · exact Set.disjoint_left.mp hdP (by simp) hyP
    · exact Set.disjoint_left.mp hdQ (by simp) hyQ
  rcases hmem with ((rfl | rfl | rfl) | hvP) | hvQ
  · exact hn_xw (huv hxw)
  · exact hn_yw (huv hyw)
  · exact hn_xw (huv hxw.symm).symm
  · have hvx : v ≠ x := fun hEq ↦ Set.disjoint_left.mp hdP (by simp [hEq]) hvP
    have hvy : v ≠ y := fun hEq ↦ Set.disjoint_left.mp hdP (by simp [hEq]) hvP
    have hv_in : v ∈ ({y} : Set V) := hxN ▸ (huv hvx).symm
    exact hvy (Set.mem_singleton_iff.mp hv_in)
  · have hvx : v ≠ x := fun hEq ↦ Set.disjoint_left.mp hdQ (by simp [hEq]) hvQ
    have hvy : v ≠ y := fun hEq ↦ Set.disjoint_left.mp hdQ (by simp [hEq]) hvQ
    have hv_in : v ∈ ({y} : Set V) := hxN ▸ (huv hvx).symm
    exact hvy (Set.mem_singleton_iff.mp hv_in)

/-- Every finite graph in $\mathcal{F}_1$ has minimum degree `1`. -/
theorem InFamilyF1.minDegree_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : InFamilyF1 G) : G.minDegree = 1 := by
  obtain ⟨x, y, w, P, Q, _, _, _, _, _, _, huniv, hne, _, hxN, hwN, _, _, _⟩ := h
  have hdegx : G.degree x = 1 :=
    isLeaf_iff_degree_eq_one.mp (isLeaf_iff_exists_neighborSet_eq_singleton.mpr ⟨y, hxN⟩)
  refine le_antisymm ((G.minDegree_le_degree x).trans_eq hdegx) ?_
  have : Nonempty V := ⟨x⟩
  refine G.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree, Finset.one_le_card]
  have hmem : v ∈ ({x, y, w} : Set V) ∪ P ∪ Q := huniv.symm ▸ Set.mem_univ v
  have hxy_adj : G.Adj x y := by
    change y ∈ G.neighborSet x
    rw [hxN]
    exact Set.mem_singleton y
  rcases hmem with ((hvx | hvy | hvw) | hvP) | hvQ
  · rw [hvx]; exact ⟨y, (mem_neighborFinset G x y).mpr hxy_adj⟩
  · rw [hvy]; exact ⟨x, (mem_neighborFinset G y x).mpr hxy_adj.symm⟩
  · rw [hvw]
    obtain ⟨u, hu⟩ := hne
    have hwu : G.Adj w u := by
      change u ∈ G.neighborSet w
      rwa [hwN]
    exact ⟨u, (mem_neighborFinset G w u).mpr hwu⟩
  · have hwv : G.Adj w v := by
      change v ∈ G.neighborSet w
      rw [hwN]
      exact Or.inl hvP
    exact ⟨w, (mem_neighborFinset G v w).mpr hwv.symm⟩
  · have hwv : G.Adj w v := by
      change v ∈ G.neighborSet w
      rw [hwN]
      exact Or.inr hvQ
    exact ⟨w, (mem_neighborFinset G v w).mpr hwv.symm⟩

/-- Every disconnected finite graph $G \in \mathcal{F}_1$ of order $n$ is isomorphic to
$K_2 \cup K_{n-2}$. -/
theorem InFamilyF1.iso_k2_sum_complete_of_not_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : InFamilyF1 G) (hconn : ¬ G.Connected) :
    Nonempty (G ≃g
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card V - 2))))) := by
  classical
  obtain ⟨x, y, w, P, Q, hxy, hxw, hyw, hdP, hdQ, _, huniv, hne, _, hxN, hwN, hP, hQ, _⟩ := h
  have hxy_adj : G.Adj x y := by
    change y ∈ G.neighborSet x; rw [hxN]; exact Set.mem_singleton y
  have hw_adj {u : V} (hu : u ∈ P ∪ Q) : G.Adj w u := by
    change u ∈ G.neighborSet w; rwa [hwN]
  have hy_no_PQ : ∀ u ∈ P ∪ Q, ¬ G.Adj y u := fun u hu hyu ↦ hconn
    { preconnected := fun a b ↦ by
        have hreach (z : V) : G.Reachable w z := by
          have hz : z ∈ ({x, y, w} : Set V) ∪ P ∪ Q := huniv.symm ▸ Set.mem_univ z
          have hwu : G.Adj w u := hw_adj hu
          rcases hz with ((rfl | rfl | rfl) | hzP) | hzQ
          · exact hwu.reachable.trans (hyu.symm.reachable.trans hxy_adj.symm.reachable)
          · exact hwu.reachable.trans hyu.symm.reachable
          · exact Reachable.rfl
          · exact (hw_adj (Or.inl hzP)).reachable
          · exact (hw_adj (Or.inr hzQ)).reachable
        exact (hreach a).symm.trans (hreach b)
      nonempty := ⟨w⟩ }
  have hQ_empty : Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
    hy_no_PQ q (Or.inr hq) (hQ q hq)
  subst hQ_empty
  let S : Finset V := (Finset.univ.erase x).erase y
  have hmemS (z : V) : z ∈ S ↔ z = w ∨ z ∈ P := by
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨hzy, hzx⟩ ↦ ?_, ?_⟩
    · have hz : z ∈ ({x, y, w} : Set V) ∪ P ∪ ∅ := huniv.symm ▸ Set.mem_univ z
      rcases hz with ((rfl | rfl | rfl) | hzP) | hzQ
      · exact absurd rfl hzx
      · exact absurd rfl hzy
      · exact Or.inl rfl
      · exact Or.inr hzP
      · cases hzQ
    · rintro (rfl | hzP)
      · exact ⟨hyw.symm, hxw.symm⟩
      · exact ⟨fun hEq ↦ Set.disjoint_left.mp hdP (by simp [hEq]) hzP,
          fun hEq ↦ Set.disjoint_left.mp hdP (by simp [hEq]) hzP⟩
  have hcardS : Fintype.card S = Fintype.card V - 2 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm,
      Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  let eS : S ≃ Fin (Fintype.card V - 2) := Fintype.equivFinOfCardEq hcardS
  have hx_no_S (z : S) : ¬ G.Adj x z.1 := fun hxz ↦
    (Finset.mem_erase.mp z.2).1 (Set.mem_singleton_iff.mp (hxN ▸ hxz))
  have hy_no_S (z : S) : ¬ G.Adj y z.1 := by
    rcases (hmemS z.1).mp z.2 with hz | hzP
    · intro hyz
      have hy_in : y ∈ P ∪ (∅ : Set V) := hwN ▸ (hz ▸ hyz).symm
      rcases hy_in with hyP | hyQ
      · exact Set.disjoint_left.mp hdP (by simp) hyP
      · cases hyQ
    · exact hy_no_PQ z.1 (Or.inl hzP)
  have hS_clique (a b : S) (hab : a ≠ b) : G.Adj a.1 b.1 := by
    have hab1 : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    rcases (hmemS a.1).mp a.2 with ha | haP <;> rcases (hmemS b.1).mp b.2 with hb | hbP
    · exact absurd (ha.trans hb.symm) hab1
    · exact ha ▸ hw_adj (Or.inl hbP)
    · exact (hb ▸ hw_adj (Or.inl haP)).symm
    · exact hP a.1 haP b.1 (Or.inl hbP) hab1.symm
  let toSum : V → Fin 2 ⊕ Fin (Fintype.card V - 2) := fun v ↦
    if hvx : v = x then .inl 0
    else if hvy : v = y then .inl 1
    else .inr (eS ⟨v, Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, Finset.mem_univ v⟩⟩⟩)
  let ofSum : Fin 2 ⊕ Fin (Fintype.card V - 2) → V
    | .inl 0 => x
    | .inl 1 => y
    | .inr i => (eS.symm i).1
  let eqv : V ≃ Fin 2 ⊕ Fin (Fintype.card V - 2) := {
    toFun := toSum
    invFun := ofSum
    left_inv := fun v ↦ by
      dsimp only [toSum]
      split_ifs with hvx hvy
      · exact hvx.symm
      · exact hvy.symm
      · simp [ofSum]
    right_inv := fun s ↦ by
      rcases s with i | i
      · fin_cases i
        · simp [ofSum, toSum]
        · simp [ofSum, toSum, hxy.symm]
      · have hs := (eS.symm i).2
        have hne_y : (eS.symm i).1 ≠ y := (Finset.mem_erase.mp hs).1
        have hne_x : (eS.symm i).1 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        simp [ofSum, toSum, hne_x, hne_y]
  }
  refine ⟨{
    toEquiv := eqv
    map_rel_iff' := fun {a b} ↦ by
      suffices ∀ u v : Fin 2 ⊕ Fin (Fintype.card V - 2),
          (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card V - 2)))).Adj
            u v) ↔ G.Adj (eqv.symm u) (eqv.symm v) by
        simpa [eqv.symm_apply_apply] using this (eqv a) (eqv b)
      intro u v
      rcases u with i | i <;> rcases v with j | j
      · fin_cases i <;> fin_cases j <;> simp [eqv, ofSum, hxy_adj, hxy_adj.symm]
      · fin_cases i
        · simp [eqv, ofSum, hx_no_S (eS.symm j)]
        · simp [eqv, ofSum, hy_no_S (eS.symm j)]
      · fin_cases j
        · exact ⟨fun h ↦ absurd h.symm (SimpleGraph.not_adj_sum_inl_inr _ _),
            fun h ↦ (hx_no_S (eS.symm i) (by simpa [eqv, ofSum] using h.symm)).elim⟩
        · exact ⟨fun h ↦ absurd h.symm (SimpleGraph.not_adj_sum_inl_inr _ _),
            fun h ↦ (hy_no_S (eS.symm i) (by simpa [eqv, ofSum] using h.symm)).elim⟩
      · simp only [eqv, Equiv.coe_fn_symm_mk, ofSum, SimpleGraph.sum_adj, top_adj, ne_eq]
        refine ⟨fun hij ↦ hS_clique _ _ (fun hEq ↦ hij (eS.symm.injective hEq)),
          fun hadj hij ↦ hadj.ne (by rw [hij])⟩
  }⟩

/-- Positive benchmark: the $4$-vertex path $P_4$ belongs to $\mathcal{F}_1$. -/
theorem inFamilyF1_pathGraph_four : InFamilyF1 (pathGraph 4) := by
  refine ⟨0, 1, 3, {2}, ∅, by decide, by decide, by decide, ?_, by simp, by simp, ?_,
    ⟨2, by simp⟩, by simp, ?_, ?_, by simp_all, by simp, by simp⟩
  · rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
    omega
  · ext u; fin_cases u <;> simp
  · ext u; fin_cases u <;> simp [pathGraph_adj]
  · ext u; fin_cases u <;> simp [pathGraph_adj]

/-- Positive benchmark: $2K_2$ belongs to $\mathcal{F}_1$. -/
theorem inFamilyF1_twoK2Graph : InFamilyF1 twoK2Graph := by
  refine ⟨.inl 0, .inl 1, .inr 0, {.inr 1}, ∅, by decide, by decide, by decide, ?_,
    by simp, by simp, ?_, ⟨.inr 1, by simp⟩, by simp, ?_, ?_, by simp_all, by simp, by simp⟩
  · rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
    rcases hu1 with rfl | rfl | rfl <;> cases hu2
  · ext (u | u) <;> fin_cases u <;> simp
  · ext (u | u) <;> fin_cases u <;> simp
  · ext (u | u) <;> fin_cases u <;> simp

/-- Negative benchmark: the star graph $K_{1,3}$ (`starGraph (0 : Fin 4)`) has a universal vertex
and hence does not belong to $\mathcal{F}_1$. -/
theorem not_inFamilyF1_starGraph_four : ¬ InFamilyF1 (starGraph (0 : Fin 4)) :=
  fun h ↦ h.not_isUniversal 0 isUniversal_starGraph_self

private lemma not_inFamilyF1_pathGraph_five_zero (x y w : Fin 5) (P Q : Set (Fin 5))
    (hx0 : x = 0) (hxw : x ≠ w) (hyw : y ≠ w)
    (hdP : Disjoint ({x, y, w} : Set (Fin 5)) P)
    (hdQ : Disjoint ({x, y, w} : Set (Fin 5)) Q)
    (huniv : ({x, y, w} ∪ P ∪ Q : Set (Fin 5)) = Set.univ)
    (hxN : (pathGraph 5).neighborSet x = {y})
    (hwN : (pathGraph 5).neighborSet w = P ∪ Q)
    (hP : ∀ p ∈ P, ∀ u ∈ P ∪ Q, u ≠ p → (pathGraph 5).Adj p u)
    (hQ : ∀ q ∈ Q, (pathGraph 5).Adj y q) : False := by
  subst hx0
  have hy1 : y = 1 := by
    have h1 : (1 : Fin 5) ∈ ({y} : Set (Fin 5)) := hxN ▸ (by decide : (pathGraph 5).Adj 0 1)
    exact (Set.mem_singleton_iff.mp h1).symm
  subst hy1
  fin_cases w
  · exact hxw rfl
  · exact hyw rfl
  · have h1_in : (1 : Fin 5) ∈ P ∪ Q := hwN ▸ (by decide : (pathGraph 5).Adj 2 1)
    rcases h1_in with h1P | h1Q
    · exact Set.disjoint_left.mp hdP (by simp) h1P
    · exact Set.disjoint_left.mp hdQ (by simp) h1Q
  · have h4_in : (4 : Fin 5) ∈ P ∪ Q := hwN ▸ (by decide : (pathGraph 5).Adj 3 4)
    have h2_in : (2 : Fin 5) ∈ P ∪ Q := hwN ▸ (by decide : (pathGraph 5).Adj 3 2)
    rcases h4_in with h4P | h4Q
    · exact absurd (hP 4 h4P 2 h2_in (by decide)) (by decide)
    · exact absurd (hQ 4 h4Q) (by decide)
  · have h2_mem : (2 : Fin 5) ∈ ({0, 1, 4} : Set (Fin 5)) ∪ P ∪ Q :=
      huniv.symm ▸ Set.mem_univ 2
    have h2PQ : (2 : Fin 5) ∈ P ∪ Q := by
      rcases h2_mem with (h2 | h2P) | h2Q
      · simp at h2
      · exact Or.inl h2P
      · exact Or.inr h2Q
    rw [← hwN] at h2PQ
    exact absurd h2PQ (by decide)

/-- Negative benchmark: the $5$-vertex path $P_5$ does not belong to $\mathcal{F}_1$. -/
theorem not_inFamilyF1_pathGraph_five : ¬ InFamilyF1 (pathGraph 5) := by
  intro h
  rcases h with ⟨x, y, w, P, Q, _, hxw, hyw, hdP, hdQ, _, huniv, _, _, hxN, hwN, hP, hQ, _⟩
  have hcard_nb : ∀ u : Fin 5, u ≠ 0 → u ≠ 4 → (pathGraph 5).neighborSet u ≠ {y} := by
    intro u hu0 hu4 heq
    fin_cases u
    · exact hu0 rfl
    · have h0 : (0 : Fin 5) ∈ ({y} : Set (Fin 5)) := heq ▸ (by decide : (pathGraph 5).Adj 1 0)
      have h2 : (2 : Fin 5) ∈ ({y} : Set (Fin 5)) := heq ▸ (by decide : (pathGraph 5).Adj 1 2)
      rw [Set.mem_singleton_iff] at h0 h2
      omega
    · have h1 : (1 : Fin 5) ∈ ({y} : Set (Fin 5)) := heq ▸ (by decide : (pathGraph 5).Adj 2 1)
      have h3 : (3 : Fin 5) ∈ ({y} : Set (Fin 5)) := heq ▸ (by decide : (pathGraph 5).Adj 2 3)
      rw [Set.mem_singleton_iff] at h1 h3
      omega
    · have h2 : (2 : Fin 5) ∈ ({y} : Set (Fin 5)) := heq ▸ (by decide : (pathGraph 5).Adj 3 2)
      have h4 : (4 : Fin 5) ∈ ({y} : Set (Fin 5)) := heq ▸ (by decide : (pathGraph 5).Adj 3 4)
      rw [Set.mem_singleton_iff] at h2 h4
      omega
    · exact hu4 rfl
  by_cases hx0 : x = 0
  · exact not_inFamilyF1_pathGraph_five_zero x y w P Q hx0 hxw hyw hdP hdQ huniv hxN hwN hP hQ
  · by_cases hx4 : x = 4
    · let e := TauCeti.pathGraphRevIso 5
      have he4 : e x = 0 := by subst hx4; simp [e]
      have hnb (v : Fin 5) :
          (pathGraph 5).neighborSet (e v) = e '' (pathGraph 5).neighborSet v := by
        ext z
        refine ⟨fun hz ↦ ⟨e.symm z, e.map_adj_iff.mp (by simpa using hz), e.apply_symm_apply z⟩,
          ?_⟩
        rintro ⟨u, hu, rfl⟩
        exact e.map_adj_iff.mpr hu
      have htrip : ({e x, e y, e w} : Set (Fin 5)) = e '' ({x, y, w} : Set (Fin 5)) := by
        simp [Set.image_insert_eq]
      refine not_inFamilyF1_pathGraph_five_zero (e x) (e y) (e w) (e '' P) (e '' Q) he4
        (e.injective.ne hxw) (e.injective.ne hyw) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [htrip]; exact (Set.disjoint_image_iff e.injective).mpr hdP
      · rw [htrip]; exact (Set.disjoint_image_iff e.injective).mpr hdQ
      · rw [htrip, ← Set.image_union, ← Set.image_union, huniv]
        exact Set.image_univ_of_surjective e.surjective
      · rw [hnb, hxN, Set.image_singleton]
      · rw [hnb, hwN, Set.image_union]
      · rintro _ ⟨p, hp, rfl⟩ _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) hne'
        · exact e.map_adj_iff.mpr (hP p hp u (Or.inl hu) fun hup ↦ hne' (congrArg e hup))
        · exact e.map_adj_iff.mpr (hP p hp u (Or.inr hu) fun hup ↦ hne' (congrArg e hup))
      · rintro _ ⟨q, hq, rfl⟩; exact e.map_adj_iff.mpr (hQ q hq)
    · exact hcard_nb x hx0 hx4 hxN

end FamilyF1

/-! ### 3. The 18-Graph Family $\mathcal{F}$ -/

section CPGraphFamily

/-- The $18$-graph family $\mathcal{F}$ of $\mathrm{CP}$-graphs:
`0`: $K_1$, `1`: $K_2$, `2`: $\overline{K_2}$, `3`: $K_1 \cup K_2$, `4`: $P_3$, `5`: $K_3$,
`6`: $K_{1,3}$, `7`: $2K_2$, `8`: $P_4$, `9`: $C_4$, `10`: $F_1$, `11`: $K_4 - e$,
`12`: $P_2 \cup P_3$, `13`: $F_2$, `14`: $B_1$, `15`: $P_5$, `16`: $S(1,2)$, `17`: $S(2,2)$. -/
def cpGraphFamily : Fin 18 → Σ V : Type, SimpleGraph V
  | ⟨0, _⟩ => ⟨Fin 1, ⊤⟩
  | ⟨1, _⟩ => ⟨Fin 2, ⊤⟩
  | ⟨2, _⟩ => ⟨Fin 2, ⊥⟩
  | ⟨3, _⟩ => ⟨Fin 1 ⊕ Fin 2, (⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))⟩
  | ⟨4, _⟩ => ⟨Fin 3, pathGraph 3⟩
  | ⟨5, _⟩ => ⟨Fin 3, ⊤⟩
  | ⟨6, _⟩ => ⟨Fin 4, starGraph 0⟩
  | ⟨7, _⟩ => ⟨Fin 2 ⊕ Fin 2, twoK2Graph⟩
  | ⟨8, _⟩ => ⟨Fin 4, pathGraph 4⟩
  | ⟨9, _⟩ => ⟨Fin 4, cycleGraph 4⟩
  | ⟨10, _⟩ => ⟨Option (Fin 3), panGraph 3⟩
  | ⟨11, _⟩ => ⟨Fin 4, diamondGraph⟩
  | ⟨12, _⟩ => ⟨Fin 2 ⊕ Fin 3, pathGraph 2 ⊕g pathGraph 3⟩
  | ⟨13, _⟩ => ⟨Option (Fin 4), panGraph 4⟩
  | ⟨14, _⟩ => ⟨Fin 5, bullGraph⟩
  | ⟨15, _⟩ => ⟨Fin 5, pathGraph 5⟩
  | ⟨16, _⟩ => ⟨Option (Fin 1) ⊕ Option (Fin 2), doubleStar 1 2⟩
  | ⟨17, _⟩ => ⟨Option (Fin 2) ⊕ Option (Fin 2), doubleStar 2 2⟩
  | ⟨n + 18, h⟩ => absurd h (by omega)

/-- `Fintype` instance on the vertex type of each graph in `cpGraphFamily`. -/
instance instFintypeCPGraphFamily : ∀ i : Fin 18, Fintype (cpGraphFamily i).1
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨3, _⟩ => inferInstanceAs (Fintype (Fin 1 ⊕ Fin 2))
  | ⟨4, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨5, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨6, _⟩ => inferInstanceAs (Fintype (Fin 4))
  | ⟨7, _⟩ => inferInstanceAs (Fintype (Fin 2 ⊕ Fin 2))
  | ⟨8, _⟩ => inferInstanceAs (Fintype (Fin 4))
  | ⟨9, _⟩ => inferInstanceAs (Fintype (Fin 4))
  | ⟨10, _⟩ => inferInstanceAs (Fintype (Option (Fin 3)))
  | ⟨11, _⟩ => inferInstanceAs (Fintype (Fin 4))
  | ⟨12, _⟩ => inferInstanceAs (Fintype (Fin 2 ⊕ Fin 3))
  | ⟨13, _⟩ => inferInstanceAs (Fintype (Option (Fin 4)))
  | ⟨14, _⟩ => inferInstanceAs (Fintype (Fin 5))
  | ⟨15, _⟩ => inferInstanceAs (Fintype (Fin 5))
  | ⟨16, _⟩ => inferInstanceAs (Fintype (Option (Fin 1) ⊕ Option (Fin 2)))
  | ⟨17, _⟩ => inferInstanceAs (Fintype (Option (Fin 2) ⊕ Option (Fin 2)))
  | ⟨n + 18, h⟩ => absurd h (by omega)

/-- `DecidableEq` instance on the vertex type of each graph in `cpGraphFamily`. -/
instance instDecidableEqCPGraphFamily : ∀ i : Fin 18, DecidableEq (cpGraphFamily i).1
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨3, _⟩ => inferInstanceAs (DecidableEq (Fin 1 ⊕ Fin 2))
  | ⟨4, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨5, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨6, _⟩ => inferInstanceAs (DecidableEq (Fin 4))
  | ⟨7, _⟩ => inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 2))
  | ⟨8, _⟩ => inferInstanceAs (DecidableEq (Fin 4))
  | ⟨9, _⟩ => inferInstanceAs (DecidableEq (Fin 4))
  | ⟨10, _⟩ => inferInstanceAs (DecidableEq (Option (Fin 3)))
  | ⟨11, _⟩ => inferInstanceAs (DecidableEq (Fin 4))
  | ⟨12, _⟩ => inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 3))
  | ⟨13, _⟩ => inferInstanceAs (DecidableEq (Option (Fin 4)))
  | ⟨14, _⟩ => inferInstanceAs (DecidableEq (Fin 5))
  | ⟨15, _⟩ => inferInstanceAs (DecidableEq (Fin 5))
  | ⟨16, _⟩ => inferInstanceAs (DecidableEq (Option (Fin 1) ⊕ Option (Fin 2)))
  | ⟨17, _⟩ => inferInstanceAs (DecidableEq (Option (Fin 2) ⊕ Option (Fin 2)))
  | ⟨n + 18, h⟩ => absurd h (by omega)

/-- Adjacency in each graph of `cpGraphFamily` is decidable. -/
instance instDecidableRelCPGraphFamily : ∀ i : Fin 18, DecidableRel (cpGraphFamily i).2.Adj
  | ⟨0, _⟩ => inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 1)).Adj)
  | ⟨1, _⟩ => inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)
  | ⟨2, _⟩ => inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 2)).Adj)
  | ⟨3, _⟩ => fun a b ↦ match a, b with
    | .inl u, .inl v => decidable_of_bool (u != v) (by dsimp only [cpGraphFamily]; simp)
    | .inr u, .inr v => decidable_of_bool (u != v) (by dsimp only [cpGraphFamily]; simp)
    | .inl _, .inr _ => isFalse (not_adj_sum_inl_inr _ _)
    | .inr _, .inl _ => isFalse fun h ↦ not_adj_sum_inl_inr _ _ h.symm
  | ⟨4, _⟩ => fun u v ↦ decidable_of_bool (u.val + 1 == v.val || v.val + 1 == u.val)
      (by simp only [Bool.or_eq_true, beq_iff_eq]; exact pathGraph_adj.symm)
  | ⟨5, _⟩ => inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 3)).Adj)
  | ⟨6, _⟩ => inferInstanceAs (DecidableRel (starGraph (0 : Fin 4)).Adj)
  | ⟨7, _⟩ => instDecidableRelTwoK2Graph
  | ⟨8, _⟩ => fun u v ↦ decidable_of_bool (u.val + 1 == v.val || v.val + 1 == u.val)
      (by simp only [Bool.or_eq_true, beq_iff_eq]; exact pathGraph_adj.symm)
  | ⟨9, _⟩ => inferInstanceAs (DecidableRel (cycleGraph 4).Adj)
  | ⟨10, _⟩ => instDecidableRelPanGraph 3
  | ⟨11, _⟩ => instDecidableRelDiamondGraph
  | ⟨12, _⟩ => fun a b ↦ match a, b with
    | .inl u, .inl v => decidable_of_bool (u.val + 1 == v.val || v.val + 1 == u.val)
        (by dsimp only [cpGraphFamily]; simp [pathGraph_adj])
    | .inr u, .inr v => decidable_of_bool (u.val + 1 == v.val || v.val + 1 == u.val)
        (by dsimp only [cpGraphFamily]; simp [pathGraph_adj])
    | .inl _, .inr _ => isFalse (not_adj_sum_inl_inr _ _)
    | .inr _, .inl _ => isFalse fun h ↦ not_adj_sum_inl_inr _ _ h.symm
  | ⟨13, _⟩ => instDecidableRelPanGraph 4
  | ⟨14, _⟩ => instDecidableRelBullGraph
  | ⟨15, _⟩ => fun u v ↦ decidable_of_bool (u.val + 1 == v.val || v.val + 1 == u.val)
      (by simp only [Bool.or_eq_true, beq_iff_eq]; exact pathGraph_adj.symm)
  | ⟨16, _⟩ => instDecidableRelDoubleStarAdj 1 2
  | ⟨17, _⟩ => instDecidableRelDoubleStarAdj 2 2
  | ⟨n + 18, h⟩ => absurd h (by omega)

/-- A simple graph `G` belongs to the $18$-graph family $\mathcal{F}$ if it is isomorphic to
`(cpGraphFamily i).2` for some `i : Fin 18`. -/
def IsCPGraphFamily {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ i : Fin 18, Nonempty (G ≃g (cpGraphFamily i).2)

/-- Definitional expansion of `IsCPGraphFamily`. -/
lemma isCPGraphFamily_def {V : Type*} (G : SimpleGraph V) :
    IsCPGraphFamily G = (∃ i : Fin 18, Nonempty (G ≃g (cpGraphFamily i).2)) := rfl

/-- Logical characterization of `IsCPGraphFamily`. -/
@[grind =]
theorem isCPGraphFamily_iff {V : Type*} (G : SimpleGraph V) :
    IsCPGraphFamily G ↔ ∃ i : Fin 18, Nonempty (G ≃g (cpGraphFamily i).2) := Iff.rfl

/-- Graph isomorphisms preserve membership in `IsCPGraphFamily`. -/
theorem Iso.isCPGraphFamily_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsCPGraphFamily G ↔ IsCPGraphFamily H :=
  ⟨fun ⟨i, ⟨f⟩⟩ ↦ ⟨i, ⟨e.symm.trans f⟩⟩, fun ⟨i, ⟨f⟩⟩ ↦ ⟨i, ⟨e.trans f⟩⟩⟩

/-- Every graph `(cpGraphFamily i).2` in the $18$-graph family satisfies `IsCPGraphFamily`. -/
theorem cpGraphFamily_mem (i : Fin 18) : IsCPGraphFamily (cpGraphFamily i).2 :=
  ⟨i, ⟨SimpleGraph.Iso.refl⟩⟩

/-- Any graph isomorphic to `(cpGraphFamily i).2` satisfies `IsCPGraphFamily`. -/
theorem isCPGraphFamily_of_iso_cpGraphFamily {V : Type*} {G : SimpleGraph V} {i : Fin 18}
    (e : G ≃g (cpGraphFamily i).2) : IsCPGraphFamily G :=
  ⟨i, ⟨e⟩⟩

private def degCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ℕ :=
  (Finset.univ.filter fun v : V ↦ G.degree v = d).card

private def degSig {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ × ℕ × ℕ × ℕ × ℕ :=
  (Fintype.card V, degCount G 0, degCount G 1, degCount G 2, degCount G 3)

private lemma degCount_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (d : ℕ) : degCount G d = degCount H d := by
  dsimp only [degCount]
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [e.degree_eq v, hv]
  · intro u _ v _ h
    exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (e.degree_eq (e.symm w)).symm.trans (by simpa using hw)⟩, e.apply_symm_apply w⟩

private lemma degSig_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : degSig G = degSig H := by
  simp only [degSig, Fintype.card_congr e.toEquiv, degCount_eq_of_iso e]

private def expectedDegSig : Fin 18 → ℕ × ℕ × ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (1, 1, 0, 0, 0)
  | ⟨1, _⟩ => (2, 0, 2, 0, 0)
  | ⟨2, _⟩ => (2, 2, 0, 0, 0)
  | ⟨3, _⟩ => (3, 1, 2, 0, 0)
  | ⟨4, _⟩ => (3, 0, 2, 1, 0)
  | ⟨5, _⟩ => (3, 0, 0, 3, 0)
  | ⟨6, _⟩ => (4, 0, 3, 0, 1)
  | ⟨7, _⟩ => (4, 0, 4, 0, 0)
  | ⟨8, _⟩ => (4, 0, 2, 2, 0)
  | ⟨9, _⟩ => (4, 0, 0, 4, 0)
  | ⟨10, _⟩ => (4, 0, 1, 2, 1)
  | ⟨11, _⟩ => (4, 0, 0, 2, 2)
  | ⟨12, _⟩ => (5, 0, 4, 1, 0)
  | ⟨13, _⟩ => (5, 0, 1, 3, 1)
  | ⟨14, _⟩ => (5, 0, 2, 1, 2)
  | ⟨15, _⟩ => (5, 0, 2, 3, 0)
  | ⟨16, _⟩ => (5, 0, 3, 1, 1)
  | ⟨17, _⟩ => (6, 0, 4, 0, 2)
  | ⟨n + 18, h⟩ => absurd h (by omega)

private lemma degSig_cpGraphFamily (i : Fin 18) :
    degSig (cpGraphFamily i).2 = expectedDegSig i := by
  fin_cases i <;> decide

private lemma expectedDegSig_injective {i j : Fin 18} (h : expectedDegSig i = expectedDegSig j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The $18$ graphs in `cpGraphFamily` are pairwise non-isomorphic. -/
theorem cpGraphFamily_pairwise_not_iso {i j : Fin 18}
    (h : Nonempty ((cpGraphFamily i).2 ≃g (cpGraphFamily j).2)) : i = j := by
  obtain ⟨e⟩ := h
  apply expectedDegSig_injective
  rw [← degSig_cpGraphFamily i, ← degSig_cpGraphFamily j]
  exact degSig_eq_of_iso e

end CPGraphFamily

/-! ### 4. Path-Defined $\mathrm{CP}$-Graphs and Universal Coalition Paths -/

section CPGraphsAndPaths

/-- A simple graph `G` is **defined by** the path $P_k$ if $P_k$ admits a coalition partition $\pi$
whose coalition graph $\mathrm{CG}(P_k, \pi)$ is isomorphic to `G`. -/
def DefinesCPGraph (k : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ π : Finpartition (Finset.univ : Finset (Fin k)),
    (pathGraph k).IsCoalitionPartition π ∧ Nonempty ((pathGraph k).coalitionGraph π ≃g G)

/-- Definitional expansion of `DefinesCPGraph`. -/
lemma definesCPGraph_def (k : ℕ) {V : Type*} (G : SimpleGraph V) :
    DefinesCPGraph k G =
      (∃ π : Finpartition (Finset.univ : Finset (Fin k)),
        (pathGraph k).IsCoalitionPartition π ∧
          Nonempty ((pathGraph k).coalitionGraph π ≃g G)) := rfl

/-- Logical characterization of `DefinesCPGraph`. -/
@[grind =]
theorem definesCPGraph_iff (k : ℕ) {V : Type*} (G : SimpleGraph V) :
    DefinesCPGraph k G ↔
      ∃ π : Finpartition (Finset.univ : Finset (Fin k)),
        (pathGraph k).IsCoalitionPartition π ∧
          Nonempty ((pathGraph k).coalitionGraph π ≃g G) := Iff.rfl

/-- Graph isomorphisms preserve the property of being defined by $P_k$. -/
theorem Iso.definesCPGraph_iff {k : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : DefinesCPGraph k G ↔ DefinesCPGraph k H :=
  ⟨fun ⟨π, hπ, ⟨f⟩⟩ ↦ ⟨π, hπ, ⟨f.trans e⟩⟩, fun ⟨π, hπ, ⟨f⟩⟩ ↦ ⟨π, hπ, ⟨f.trans e.symm⟩⟩⟩

/-- A simple graph `G` is a **$\mathrm{CP}$-graph** if there exists a positive integer $k \ge 1$
such that `DefinesCPGraph k G`. -/
def IsCPGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ DefinesCPGraph k G

/-- Definitional expansion of `IsCPGraph`. -/
lemma isCPGraph_def {V : Type*} (G : SimpleGraph V) :
    IsCPGraph G = (∃ k : ℕ, 1 ≤ k ∧ DefinesCPGraph k G) := rfl

/-- Logical characterization of `IsCPGraph`. -/
@[grind =]
theorem isCPGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsCPGraph G ↔ ∃ k : ℕ, 1 ≤ k ∧ DefinesCPGraph k G := Iff.rfl

/-- Graph isomorphisms preserve the $\mathrm{CP}$-graph property. -/
theorem Iso.isCPGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsCPGraph G ↔ IsCPGraph H :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ Iso.definesCPGraph_iff e

/-- The number $\mathrm{NC}(P_k)$ of pairwise non-isomorphic $\mathrm{CP}$-graphs in
`cpGraphFamily` that can be defined by coalition partitions of the path $P_k$. -/
noncomputable def ncPath (k : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin 18 ↦ DefinesCPGraph k (cpGraphFamily i).2).card

/-- Definitional expansion of `ncPath`. -/
lemma ncPath_def (k : ℕ) [DecidablePred fun i : Fin 18 ↦ DefinesCPGraph k (cpGraphFamily i).2] :
    ncPath k = (Finset.univ.filter fun i : Fin 18 ↦ DefinesCPGraph k (cpGraphFamily i).2).card := by
  let f : DecidablePred (fun i : Fin 18 ↦ DefinesCPGraph k (cpGraphFamily i).2) → ℕ :=
    fun inst ↦
      @Finset.card _
        (@Finset.filter _ (fun i : Fin 18 ↦ DefinesCPGraph k (cpGraphFamily i).2)
          inst Finset.univ)
  exact congrArg f (Subsingleton.elim _ _)

/-- The count $\mathrm{NC}(P_k)$ is always at most $18$. -/
theorem ncPath_le_eighteen (k : ℕ) : ncPath k ≤ 18 := by
  classical
  rw [ncPath_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- If the indices in `Fin 18` defining $\mathrm{CP}$-graphs of $P_k$ are precisely those in `S`,
then $\mathrm{NC}(P_k) = |S|$. -/
theorem ncPath_eq_card_of_iff (k : ℕ) (S : Finset (Fin 18))
    (h : ∀ i : Fin 18, DefinesCPGraph k (cpGraphFamily i).2 ↔ i ∈ S) :
    ncPath k = S.card := by
  classical
  rw [ncPath_def]
  congr 1
  ext i
  simp [h i]

/-- A path $P_k$ ($k \ge 1$) is a **universal coalition path** if every graph in the $18$-graph
family `cpGraphFamily` can be defined by some coalition partition of $P_k$. -/
def IsUniversalCoalitionPath (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ i : Fin 18, DefinesCPGraph k (cpGraphFamily i).2

/-- Definitional expansion of `IsUniversalCoalitionPath`. -/
lemma isUniversalCoalitionPath_def (k : ℕ) :
    IsUniversalCoalitionPath k = (1 ≤ k ∧ ∀ i : Fin 18, DefinesCPGraph k (cpGraphFamily i).2) :=
  rfl

/-- Logical characterization of `IsUniversalCoalitionPath`. -/
@[grind =]
theorem isUniversalCoalitionPath_iff (k : ℕ) :
    IsUniversalCoalitionPath k ↔ 1 ≤ k ∧ ∀ i : Fin 18, DefinesCPGraph k (cpGraphFamily i).2 :=
  Iff.rfl

/-- Universe-polymorphic characterization of `IsUniversalCoalitionPath`: $P_k$ is a universal
coalition path if and only if $1 \le k$ and every graph `G : SimpleGraph V` in `IsCPGraphFamily`
is defined by $P_k$. -/
theorem isUniversalCoalitionPath_iff_forall_isCPGraphFamily.{u} {k : ℕ} :
    IsUniversalCoalitionPath k ↔
      1 ≤ k ∧ ∀ {V : Type u} (G : SimpleGraph V), IsCPGraphFamily G → DefinesCPGraph k G := by
  refine ⟨fun ⟨hk, hall⟩ ↦ ⟨hk, fun G ⟨i, ⟨e⟩⟩ ↦ (Iso.definesCPGraph_iff e).mpr (hall i)⟩,
    fun ⟨hk, hall⟩ ↦ ⟨hk, fun i ↦ ?_⟩⟩
  let G' : SimpleGraph (ULift.{u} (cpGraphFamily i).1) :=
    SimpleGraph.comap Equiv.ulift (cpGraphFamily i).2
  have e' : G' ≃g (cpGraphFamily i).2 :=
    { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  exact (Iso.definesCPGraph_iff e').mp (hall G' ⟨i, ⟨e'⟩⟩)

/-- A path $P_k$ is a universal coalition path if and only if $1 \le k$ and
$\mathrm{NC}(P_k) = 18$. -/
theorem isUniversalCoalitionPath_iff_ncPath_eq (k : ℕ) :
    IsUniversalCoalitionPath k ↔ 1 ≤ k ∧ ncPath k = 18 := by
  classical
  rw [isUniversalCoalitionPath_iff, ncPath_def, and_congr_right_iff]
  intro _
  simpa using (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin 18)))
    (p := fun i : Fin 18 ↦ DefinesCPGraph k (cpGraphFamily i).2)).symm

end CPGraphsAndPaths

end Papers.arxiv_2111_08945
