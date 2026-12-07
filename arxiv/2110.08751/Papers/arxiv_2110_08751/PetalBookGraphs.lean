module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, Dong Zhang,
   "Petals and Books: The largest Laplacian spectral gap from 1", arXiv:2110.08751,
   https://arxiv.org/abs/2110.08751, DOI: https://doi.org/10.1002/jgt.22999. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, and Dong Zhang,
"Petals and books: The largest Laplacian spectral gap from 1", arXiv:2110.08751 (v5),
https://arxiv.org/abs/2110.08751 (Journal of Graph Theory, https://doi.org/10.1002/jgt.22999).
Original paper copyright (c) 2023 Jürgen Jost, Raffaella Mulas, and Dong Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
or copyright holders is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.FriendshipGraph

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Petal Graphs, Bipartite Book Graphs, and Low-Degree Structural Recognition

This module develops the combinatorial graph carriers, isomorphism-invariant graph classes, and
structural recognition lemmas underlying the extremal characterization of the normalized Laplacian
spectral gap from `1` in Jürgen Jost, Raffaella Mulas, and Dong Zhang, *Petals and books: The
largest Laplacian spectral gap from 1* (`arXiv:2110.08751v5`):

1. **Canonical bipartite book graph (`bipartiteBookGraph`)**: the `m`-book graph on
   `Fin 2 ⊕ (Fin m × Fin 2)` (`2 * m + 2` vertices and `3 * m` edges), with two non-adjacent hub
   vertices `.inl 0` and `.inl 1` of degree `m` joined to `m` pairs of adjacent page vertices
   `(.inr (i, 0), .inr (i, 1))` of degree `2`, together with its decidable adjacency API, neighbor
   sets, minimum degree (`1` at `m = 1` and `2` for `m ≥ 2`), connectedness for `m ≥ 1`, and
   explicit bipartition.
2. **Small-order canonical isomorphisms**: explicit graph isomorphisms identifying the `1`-petal
   graph `friendshipGraph 1` with `cycleGraph 3`, the `1`-book graph `bipartiteBookGraph 1` with
   `pathGraph 4`, and the `2`-book graph `bipartiteBookGraph 2` with `cycleGraph 6`.
3. **Isomorphism-invariant petal and bipartite book classes (`IsPetalGraph`,
   `IsBipartiteBookGraph`)**: isomorphism-closed predicates over arbitrary vertex types,
   order and parity invariants (`2 * m + 1` odd vs `2 * m + 2` even), mutual exclusivity, canonical
   parameter recovery from `Fintype.card V`, minimum-degree characterizations, and equivalence with
   the explicit labeled vertex-and-edge presentations.
4. **Low-degree path and cycle recognition**: every finite connected simple graph of maximum degree
   at most `2` having a vertex of degree `1` is isomorphic to `pathGraph (Fintype.card V)`, and
   every finite connected `2`-regular simple graph on at least `3` vertices is isomorphic to
   `cycleGraph (Fintype.card V)`.

## Main declarations

- `bipartiteBookGraph`, `bipartiteBookGraph_def`,
  `instDecidableRelBipartiteBookGraphAdj`, `bipartiteBookGraph_adj_inl`,
  `bipartiteBookGraph_adj_inr`, `bipartiteBookGraph_adj_inl_inr`,
  `bipartiteBookGraph_adj_inr_inl`: canonical `m`-book graph and adjacency API.
- `neighborFinset_bipartiteBookGraph_inl`,
  `neighborFinset_bipartiteBookGraph_inr`,
  `degree_bipartiteBookGraph_inl`, `degree_bipartiteBookGraph_inr`,
  `card_bipartiteBookGraph_verts`, `card_edgeFinset_bipartiteBookGraph`,
  `minDegree_bipartiteBookGraph_one`,
  `minDegree_bipartiteBookGraph_of_two_le`,
  `connected_bipartiteBookGraph`, `isBipartite_bipartiteBookGraph`:
  structural invariants of `bipartiteBookGraph`.
- `friendshipGraphOneIsoCycleGraphThree`,
  `bipartiteBookGraphOneIsoPathGraphFour`,
  `bipartiteBookGraphTwoIsoCycleGraphSix`: small-order graph isomorphisms.
- `IsPetalGraph`, `isPetalGraph_iff_exists_verts`,
  `IsBipartiteBookGraph`, `isBipartiteBookGraph_iff_exists_verts`,
  `IsPetalGraph.not_isBipartiteBookGraph`,
  `IsBipartiteBookGraph.not_isPetalGraph`: isomorphism-invariant optimal classes and
  explicit vertex-set characterizations.
- `Connected.nonempty_iso_pathGraph_of_forall_degree_le_two`,
  `Connected.nonempty_iso_cycleGraph_of_forall_degree_eq_two`: structural recognition
  of path and cycle graphs from degree constraints.

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`):
- Section 2 (``), Definition 1 (petal graph) and Definition 2 (book graph):
  `bipartiteBookGraph`, `IsPetalGraph`,
  `isPetalGraph_iff_exists_verts`, `IsBipartiteBookGraph`,
  `isBipartiteBookGraph_iff_exists_verts`.
- Section 3.1, Section 3.2.2 (``), and Section 3.2.3 (``):
  `friendshipGraphOneIsoCycleGraphThree`,
  `bipartiteBookGraphOneIsoPathGraphFour`,
  `bipartiteBookGraphTwoIsoCycleGraphSix`,
  `Connected.nonempty_iso_pathGraph_of_forall_degree_le_two`,
  `Connected.nonempty_iso_cycleGraph_of_forall_degree_eq_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_08751

open SimpleGraph

/-! ### 1. Canonical Bipartite Book Graph and Structural Invariants -/

section BipartiteBookGraph

/-- The canonical `m`-book graph (bipartite book graph) on `Fin 2 ⊕ (Fin m × Fin 2)`, consisting of
two non-adjacent hub vertices `.inl 0` and `.inl 1` together with `m` pairs of adjacent page
vertices `(.inr (i, 0), .inr (i, 1))` joined to `.inl 0` and `.inl 1` respectively. -/
def bipartiteBookGraph (m : ℕ) : SimpleGraph (Fin 2 ⊕ (Fin m × Fin 2)) where
  Adj u v :=
    match u, v with
    | .inl _, .inl _ => False
    | .inl b, .inr p => b = p.2
    | .inr p, .inl b => p.2 = b
    | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u
    · exact h
    · exact h.2 rfl⟩

/-- Definitional unfolding of `bipartiteBookGraph`. -/
theorem bipartiteBookGraph_def (m : ℕ) :
    bipartiteBookGraph m =
      { Adj := fun u v ↦
          match u, v with
          | .inl _, .inl _ => False
          | .inl b, .inr p => b = p.2
          | .inr p, .inl b => p.2 = b
          | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
        symm := ⟨fun u v h ↦ by
          cases u <;> cases v
          · exact h
          · exact h.symm
          · exact h.symm
          · exact ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun u h ↦ by
          cases u
          · exact h
          · exact h.2 rfl⟩ } := rfl

/-- Decidability of adjacency in `bipartiteBookGraph`. -/
instance instDecidableRelBipartiteBookGraphAdj (m : ℕ) :
    DecidableRel (bipartiteBookGraph m).Adj
  | .inl _, .inl _ => isFalse not_false
  | .inl b, .inr p => decEq b p.2
  | .inr p, .inl b => decEq p.2 b
  | .inr p, .inr q => inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))

/-- The two hub vertices `.inl u` and `.inl v` of `bipartiteBookGraph m` are never
adjacent. -/
@[simp, grind =]
theorem bipartiteBookGraph_adj_inl {m : ℕ} {u v : Fin 2} :
    (bipartiteBookGraph m).Adj (.inl u) (.inl v) ↔ False := Iff.rfl

/-- Two page vertices `.inr p` and `.inr q` of `bipartiteBookGraph m` are adjacent if
and only if they lie on the same page `p.1 = q.1` and on opposite sides `p.2 ≠ q.2`. -/
@[simp, grind =]
theorem bipartiteBookGraph_adj_inr {m : ℕ} {p q : Fin m × Fin 2} :
    (bipartiteBookGraph m).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

/-- Hub vertex `.inl b` is adjacent to page vertex `.inr p` in `bipartiteBookGraph m`
if and only if `b = p.2`. -/
@[simp, grind =]
theorem bipartiteBookGraph_adj_inl_inr {m : ℕ} {b : Fin 2} {p : Fin m × Fin 2} :
    (bipartiteBookGraph m).Adj (.inl b) (.inr p) ↔ b = p.2 := Iff.rfl

/-- Page vertex `.inr p` is adjacent to hub vertex `.inl b` in `bipartiteBookGraph m`
if and only if `p.2 = b`. -/
@[simp, grind =]
theorem bipartiteBookGraph_adj_inr_inl {m : ℕ} {p : Fin m × Fin 2} {b : Fin 2} :
    (bipartiteBookGraph m).Adj (.inr p) (.inl b) ↔ p.2 = b := Iff.rfl

/-- The neighbor finset of hub vertex `.inl b` in `bipartiteBookGraph m` consists of
the `m` page vertices `.inr (i, b)` for `i : Fin m`. -/
theorem neighborFinset_bipartiteBookGraph_inl (m : ℕ) (b : Fin 2) :
    (bipartiteBookGraph m).neighborFinset (.inl b) =
      Finset.univ.map ⟨fun i : Fin m ↦ .inr (i, b),
        fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1⟩ := by
  ext x
  rcases x with c | ⟨i, c⟩
  · simp
  · simp only [mem_neighborFinset, bipartiteBookGraph_adj_inl_inr, Finset.mem_map,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h ▸ ⟨i, rfl⟩, fun ⟨_, h⟩ ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩

/-- The neighbor finset of page vertex `.inr p` in `bipartiteBookGraph m` consists of
its hub neighbor `.inl p.2` and its twin page vertex `.inr (p.1, 1 - p.2)`. -/
theorem neighborFinset_bipartiteBookGraph_inr (m : ℕ) (p : Fin m × Fin 2) :
    (bipartiteBookGraph m).neighborFinset (.inr p) = {.inl p.2, .inr (p.1, 1 - p.2)} := by
  rcases p with ⟨i, b⟩
  ext x
  rcases x with c | ⟨j, c⟩
  · simp [eq_comm]
  · simp only [mem_neighborFinset, bipartiteBookGraph_adj_inr, Finset.mem_insert,
      Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_or]
    refine ⟨fun ⟨hij, hbc⟩ ↦ ⟨hij.symm, ?_⟩, fun ⟨hij, hc⟩ ↦ ⟨hij.symm, ?_⟩⟩
    · fin_cases b <;> fin_cases c <;> simp at hbc ⊢
    · subst hc
      fin_cases b <;> decide

/-- Each hub vertex `.inl b` of `bipartiteBookGraph m` has degree `m`. -/
@[simp]
theorem degree_bipartiteBookGraph_inl (m : ℕ) (b : Fin 2) :
    (bipartiteBookGraph m).degree (.inl b) = m := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_bipartiteBookGraph_inl, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]

/-- Every page vertex `.inr p` of `bipartiteBookGraph m` has degree `2`. -/
@[simp]
theorem degree_bipartiteBookGraph_inr (m : ℕ) (p : Fin m × Fin 2) :
    (bipartiteBookGraph m).degree (.inr p) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_bipartiteBookGraph_inr, Finset.card_pair]
  simp

/-- The vertex carrier `Fin 2 ⊕ (Fin m × Fin 2)` of `bipartiteBookGraph m` has
cardinality `2 * m + 2`. -/
theorem card_bipartiteBookGraph_verts (m : ℕ) :
    Fintype.card (Fin 2 ⊕ (Fin m × Fin 2)) = 2 * m + 2 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The bipartite book graph `bipartiteBookGraph m` has `3 * m` edges. -/
theorem card_edgeFinset_bipartiteBookGraph (m : ℕ) :
    (bipartiteBookGraph m).edgeFinset.card = 3 * m := by
  have hsum := (bipartiteBookGraph m).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_bipartiteBookGraph_inl, degree_bipartiteBookGraph_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_prod, smul_eq_mul] at hsum
  omega

/-- The `1`-book graph `bipartiteBookGraph 1` has minimum degree `1`. -/
theorem minDegree_bipartiteBookGraph_one : (bipartiteBookGraph 1).minDegree = 1 := by
  refine le_antisymm ?_ ?_
  · exact ((bipartiteBookGraph 1).minDegree_le_degree (.inl 0)).trans
      (by rw [degree_bipartiteBookGraph_inl])
  · refine le_minDegree_of_forall_le_degree _ 1 fun u ↦ ?_
    rcases u with b | p
    · rw [degree_bipartiteBookGraph_inl]
    · rw [degree_bipartiteBookGraph_inr]
      omega

/-- For `2 ≤ m`, `bipartiteBookGraph m` has minimum degree `2`. -/
theorem minDegree_bipartiteBookGraph_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (bipartiteBookGraph m).minDegree = 2 := by
  refine le_antisymm ?_ ?_
  · exact ((bipartiteBookGraph m).minDegree_le_degree (.inr (⟨0, by omega⟩, 0))).trans
      (by rw [degree_bipartiteBookGraph_inr])
  · refine le_minDegree_of_forall_le_degree _ 2 fun u ↦ ?_
    rcases u with b | p
    · rw [degree_bipartiteBookGraph_inl]
      exact hm
    · rw [degree_bipartiteBookGraph_inr]

/-- For `1 ≤ m`, `bipartiteBookGraph m` is connected. -/
theorem connected_bipartiteBookGraph {m : ℕ} (hm : 1 ≤ m) :
    (bipartiteBookGraph m).Connected := by
  let i₀ : Fin m := ⟨0, hm⟩
  have ha₁ : (bipartiteBookGraph m).Adj (.inl 0) (.inr (i₀, 0)) := rfl
  have ha₂ : (bipartiteBookGraph m).Adj (.inr (i₀, 0)) (.inr (i₀, 1)) := ⟨rfl, by dsimp; decide⟩
  have ha₃ : (bipartiteBookGraph m).Adj (.inr (i₀, 1)) (.inl 1) := rfl
  have h01 : (bipartiteBookGraph m).Reachable (.inl 0) (.inl 1) :=
    ha₁.reachable.trans (ha₂.reachable.trans ha₃.reachable)
  have hreach : ∀ u, (bipartiteBookGraph m).Reachable (.inl 0) u := fun u ↦ by
    rcases u with b | ⟨i, b⟩
    · fin_cases b
      · exact Reachable.rfl
      · exact h01
    · fin_cases b
      · exact (show (bipartiteBookGraph m).Adj (.inl 0) (.inr (i, 0)) from rfl).reachable
      · exact h01.trans (show (bipartiteBookGraph m).Adj (.inl 1) (.inr (i, 1)) from rfl).reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- For every `m : ℕ`, `bipartiteBookGraph m` is bipartite. -/
theorem isBipartite_bipartiteBookGraph (m : ℕ) : (bipartiteBookGraph m).IsBipartite := by
  let f : Fin 2 ⊕ (Fin m × Fin 2) → Fin 2
    | .inl b => b
    | .inr (_, b) => 1 - b
  refine ⟨Coloring.mk f ?_⟩
  rintro (b | ⟨i, b⟩) (c | ⟨j, c⟩) hadj
  · exact False.elim hadj
  · rw [bipartiteBookGraph_adj_inl_inr] at hadj
    subst hadj
    dsimp [f]
    fin_cases b <;> decide
  · rw [bipartiteBookGraph_adj_inr_inl] at hadj
    subst hadj
    dsimp [f]
    fin_cases b <;> decide
  · obtain ⟨_, hbc⟩ := bipartiteBookGraph_adj_inr.mp hadj
    dsimp [f]
    fin_cases b <;> fin_cases c <;> simp at hbc ⊢

end BipartiteBookGraph

/-! ### 2. Canonical Small-Order Graph Isomorphisms -/

section SmallOrderIsos

/-- Canonical graph isomorphism identifying the `1`-petal graph `SimpleGraph.friendshipGraph 1`
with the `3`-cycle `SimpleGraph.cycleGraph 3`. -/
def friendshipGraphOneIsoCycleGraphThree : friendshipGraph 1 ≃g cycleGraph 3 :=
  friendshipGraphOneIsoTopThree.trans
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := by simp [cycleGraph_three_eq_top] }

@[simp] theorem friendshipGraphOneIsoCycleGraphThree_apply_inl (u : Fin 1) :
    friendshipGraphOneIsoCycleGraphThree (.inl u) = 0 := rfl
@[simp] theorem friendshipGraphOneIsoCycleGraphThree_apply_inr (i : Fin 1) (b : Fin 2) :
    friendshipGraphOneIsoCycleGraphThree (.inr ⟨i, b⟩) = b.succ := rfl
@[simp] theorem friendshipGraphOneIsoCycleGraphThree_symm_apply_zero :
    friendshipGraphOneIsoCycleGraphThree.symm 0 = .inl 0 := rfl
@[simp] theorem friendshipGraphOneIsoCycleGraphThree_symm_apply_succ (b : Fin 2) :
    friendshipGraphOneIsoCycleGraphThree.symm b.succ = .inr ⟨0, b⟩ := rfl

/-- Canonical graph isomorphism identifying the `1`-book graph `bipartiteBookGraph 1`
with the `4`-vertex path `SimpleGraph.pathGraph 4` along the vertex ordering
`.inl 0, .inr (0, 0), .inr (0, 1), .inl 1`. -/
def bipartiteBookGraphOneIsoPathGraphFour : bipartiteBookGraph 1 ≃g pathGraph 4 where
  toFun
    | .inl b => if b = 0 then 0 else 3
    | .inr (_, b) => if b = 0 then 1 else 2
  invFun
    | ⟨0, _⟩ => .inl 0
    | ⟨1, _⟩ => .inr (0, 0)
    | ⟨2, _⟩ => .inr (0, 1)
    | ⟨3, _⟩ => .inl 1
  left_inv x := by
    rcases x with b | ⟨i, b⟩
    · fin_cases b <;> rfl
    · fin_cases i
      fin_cases b <;> rfl
  right_inv y := by
    fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with b | ⟨i, b⟩ <;> rcases y with c | ⟨j, c⟩
    · fin_cases b <;> fin_cases c <;> simp [pathGraph_adj]
    · fin_cases j
      fin_cases b <;> fin_cases c <;> simp [pathGraph_adj]
    · fin_cases i
      fin_cases b <;> fin_cases c <;> simp [pathGraph_adj]
    · fin_cases i
      fin_cases j
      fin_cases b <;> fin_cases c <;> simp [pathGraph_adj]

@[simp] theorem bipartiteBookGraphOneIsoPathGraphFour_apply_inl_zero :
    bipartiteBookGraphOneIsoPathGraphFour (.inl 0) = 0 := rfl
@[simp] theorem bipartiteBookGraphOneIsoPathGraphFour_apply_inl_one :
    bipartiteBookGraphOneIsoPathGraphFour (.inl 1) = 3 := rfl
@[simp] theorem bipartiteBookGraphOneIsoPathGraphFour_apply_inr_zero (i : Fin 1) :
    bipartiteBookGraphOneIsoPathGraphFour (.inr (i, 0)) = 1 := rfl
@[simp] theorem bipartiteBookGraphOneIsoPathGraphFour_apply_inr_one (i : Fin 1) :
    bipartiteBookGraphOneIsoPathGraphFour (.inr (i, 1)) = 2 := rfl
@[simp] theorem bipartiteBookGraphOneIsoPathGraphFour_symm_apply_zero :
    bipartiteBookGraphOneIsoPathGraphFour.symm 0 = .inl 0 := rfl
@[simp] theorem bipartiteBookGraphOneIsoPathGraphFour_symm_apply_one :
    bipartiteBookGraphOneIsoPathGraphFour.symm 1 = .inr (0, 0) := rfl
@[simp] theorem bipartiteBookGraphOneIsoPathGraphFour_symm_apply_two :
    bipartiteBookGraphOneIsoPathGraphFour.symm 2 = .inr (0, 1) := rfl
@[simp] theorem bipartiteBookGraphOneIsoPathGraphFour_symm_apply_three :
    bipartiteBookGraphOneIsoPathGraphFour.symm 3 = .inl 1 := rfl

/-- Canonical graph isomorphism identifying the `2`-book graph `bipartiteBookGraph 2`
with the `6`-cycle `SimpleGraph.cycleGraph 6` along the cyclic ordering
`.inl 0, .inr (0, 0), .inr (0, 1), .inl 1, .inr (1, 1), .inr (1, 0)`. -/
def bipartiteBookGraphTwoIsoCycleGraphSix : bipartiteBookGraph 2 ≃g cycleGraph 6 where
  toFun
    | .inl b => if b = 0 then 0 else 3
    | .inr (i, b) =>
      if i = 0 then (if b = 0 then 1 else 2)
      else (if b = 0 then 5 else 4)
  invFun
    | ⟨0, _⟩ => .inl 0
    | ⟨1, _⟩ => .inr (0, 0)
    | ⟨2, _⟩ => .inr (0, 1)
    | ⟨3, _⟩ => .inl 1
    | ⟨4, _⟩ => .inr (1, 1)
    | ⟨5, _⟩ => .inr (1, 0)
  left_inv x := by
    rcases x with b | ⟨i, b⟩
    · fin_cases b <;> rfl
    · fin_cases i <;> fin_cases b <;> rfl
  right_inv y := by
    fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with b | ⟨i, b⟩ <;> rcases y with c | ⟨j, c⟩
    · fin_cases b <;> fin_cases c <;> (dsimp; rw [cycleGraph_adj]; decide)
    · fin_cases j <;> fin_cases b <;> fin_cases c <;> (dsimp; rw [cycleGraph_adj]; decide)
    · fin_cases i <;> fin_cases b <;> fin_cases c <;> (dsimp; rw [cycleGraph_adj]; decide)
    · fin_cases i <;> fin_cases j <;> fin_cases b <;> fin_cases c <;>
        (dsimp; rw [cycleGraph_adj]; decide)

@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_apply_inl_zero :
    bipartiteBookGraphTwoIsoCycleGraphSix (.inl 0) = 0 := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_apply_inl_one :
    bipartiteBookGraphTwoIsoCycleGraphSix (.inl 1) = 3 := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_apply_inr_zero_zero :
    bipartiteBookGraphTwoIsoCycleGraphSix (.inr (0, 0)) = 1 := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_apply_inr_zero_one :
    bipartiteBookGraphTwoIsoCycleGraphSix (.inr (0, 1)) = 2 := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_apply_inr_one_zero :
    bipartiteBookGraphTwoIsoCycleGraphSix (.inr (1, 0)) = 5 := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_apply_inr_one_one :
    bipartiteBookGraphTwoIsoCycleGraphSix (.inr (1, 1)) = 4 := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_symm_apply_zero :
    bipartiteBookGraphTwoIsoCycleGraphSix.symm 0 = .inl 0 := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_symm_apply_one :
    bipartiteBookGraphTwoIsoCycleGraphSix.symm 1 = .inr (0, 0) := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_symm_apply_two :
    bipartiteBookGraphTwoIsoCycleGraphSix.symm 2 = .inr (0, 1) := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_symm_apply_three :
    bipartiteBookGraphTwoIsoCycleGraphSix.symm 3 = .inl 1 := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_symm_apply_four :
    bipartiteBookGraphTwoIsoCycleGraphSix.symm 4 = .inr (1, 1) := rfl
@[simp] theorem bipartiteBookGraphTwoIsoCycleGraphSix_symm_apply_five :
    bipartiteBookGraphTwoIsoCycleGraphSix.symm 5 = .inr (1, 0) := rfl

end SmallOrderIsos

/-! ### 3. Isomorphism-Invariant Petal and Bipartite Book Graph Classes -/

section OptimalClasses

private lemma iso_degree_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (v : V) :
    G.degree v = H.degree (e v) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.mapNeighborSet v)

private lemma iso_minDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.minDegree = H.minDegree := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [minDegree_of_subsingleton, minDegree_of_subsingleton]
  | inr hne =>
    have : Nonempty W := ⟨e hne.some⟩
    refine le_antisymm ?_ ?_
    · refine le_minDegree_of_forall_le_degree _ _ fun w ↦ ?_
      rw [← e.apply_symm_apply w, ← iso_degree_eq e (e.symm w)]
      exact G.minDegree_le_degree (e.symm w)
    · refine le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_
      rw [iso_degree_eq e v]
      exact H.minDegree_le_degree (e v)

/-- A simple graph `G` is a petal graph if it is isomorphic to `SimpleGraph.friendshipGraph m` for
some `m ≥ 1`. -/
def IsPetalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g friendshipGraph m)

/-- Definitional unfolding of `IsPetalGraph`. -/
theorem isPetalGraph_def {V : Type*} (G : SimpleGraph V) :
    (IsPetalGraph G) = (∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g friendshipGraph m)) := rfl

@[simp, grind =]
theorem isPetalGraph_iff {V : Type*} {G : SimpleGraph V} :
    (IsPetalGraph G) ↔ ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g friendshipGraph m) := Iff.rfl

/-- Isomorphism invariance of `IsPetalGraph`. -/
theorem Iso.isPetalGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (IsPetalGraph G) ↔ (IsPetalGraph H) :=
  ⟨fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans f⟩⟩, fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.trans f⟩⟩⟩

/-- For `1 ≤ m`, `SimpleGraph.friendshipGraph m` is a petal graph. -/
theorem isPetalGraph_friendshipGraph {m : ℕ} (hm : 1 ≤ m) :
    IsPetalGraph (friendshipGraph m) :=
  ⟨m, hm, ⟨Iso.refl⟩⟩

/-- The `3`-cycle `SimpleGraph.cycleGraph 3` is a petal graph (`1`-petal graph). -/
theorem isPetalGraph_cycleGraph_three : IsPetalGraph (cycleGraph 3) :=
  (Iso.isPetalGraph_iff friendshipGraphOneIsoCycleGraphThree).mp
    (isPetalGraph_friendshipGraph le_rfl)

/-- Every petal graph is connected. -/
theorem IsPetalGraph.connected {V : Type*} {G : SimpleGraph V} (h : (IsPetalGraph G)) :
    G.Connected := by
  obtain ⟨m, _, ⟨e⟩⟩ := h
  exact e.connected_iff.mpr (connected_friendshipGraph m)

/-- Every finite petal graph has at least `3` vertices. -/
theorem IsPetalGraph.three_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (IsPetalGraph G)) : 3 ≤ Fintype.card V := by
  obtain ⟨m, hm, ⟨e⟩⟩ := h
  have hcard : Fintype.card V = 2 * m + 1 := by
    rw [Fintype.card_congr e.toEquiv, card_friendshipGraph_verts]
  omega

/-- Every finite petal graph has an odd number of vertices. -/
theorem IsPetalGraph.odd_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (IsPetalGraph G)) : Odd (Fintype.card V) := by
  obtain ⟨m, _, ⟨e⟩⟩ := h
  rw [Fintype.card_congr e.toEquiv, card_friendshipGraph_verts]
  exact ⟨m, rfl⟩

/-- Every finite petal graph has minimum degree `2`. -/
theorem IsPetalGraph.minDegree_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : (IsPetalGraph G)) : G.minDegree = 2 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := h
  rw [iso_minDegree_eq e, minDegree_friendshipGraph hm]

/-- Vertex-count recovery for a finite petal graph: `Fintype.card V = 2 * m + 1` with
`m = (Fintype.card V - 1) / 2`. -/
theorem IsPetalGraph.card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (IsPetalGraph G)) : Fintype.card V = 2 * ((Fintype.card V - 1) / 2) + 1 := by
  obtain ⟨m, _, ⟨e⟩⟩ := h
  have hcard : Fintype.card V = 2 * m + 1 := by
    rw [Fintype.card_congr e.toEquiv, card_friendshipGraph_verts]
  omega

/-- For any finite petal graph on `V`, `1 ≤ (Fintype.card V - 1) / 2`. -/
theorem IsPetalGraph.one_le_half_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (IsPetalGraph G)) : 1 ≤ (Fintype.card V - 1) / 2 := by
  have h3 := (IsPetalGraph.three_le_card h)
  omega

/-- Every finite petal graph `G` on `V` is isomorphic to
`SimpleGraph.friendshipGraph ((Fintype.card V - 1) / 2)`. -/
theorem IsPetalGraph.nonempty_iso_friendshipGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (IsPetalGraph G)) : Nonempty (G ≃g friendshipGraph ((Fintype.card V - 1) / 2)) := by
  obtain ⟨m, _, ⟨e⟩⟩ := h
  have hm_eq : (Fintype.card V - 1) / 2 = m := by
    rw [Fintype.card_congr e.toEquiv, card_friendshipGraph_verts]
    omega
  rw [hm_eq]
  exact ⟨e⟩

private lemma friendshipGraph_adj_iff_exists_sym2 {m : ℕ}
    (p q : Fin 1 ⊕ Σ _ : Fin m, Fin 2) :
    (friendshipGraph m).Adj p q ↔
      ∃ i : Fin m, s(p, q) = s(.inl 0, .inr ⟨i, 0⟩) ∨
        s(p, q) = s(.inl 0, .inr ⟨i, 1⟩) ∨ s(p, q) = s(.inr ⟨i, 0⟩, .inr ⟨i, 1⟩) := by
  rcases p with u | ⟨i, b₁⟩ <;> rcases q with u' | ⟨j, b₂⟩
  · simp [Subsingleton.elim u 0, Subsingleton.elim u' 0]
  · simp only [friendshipGraph_adj_inl_inr, Subsingleton.elim u 0, Sym2.eq_iff, Sum.inr.injEq,
      Sigma.mk.injEq, reduceCtorEq, true_and, false_and, and_false, or_false, true_iff]
    fin_cases b₂
    · exact ⟨j, Or.inl ⟨rfl, HEq.rfl⟩⟩
    · exact ⟨j, Or.inr ⟨rfl, HEq.rfl⟩⟩
  · simp only [friendshipGraph_adj_inr_inl, Subsingleton.elim u' 0, Sym2.eq_iff, Sum.inr.injEq,
      Sigma.mk.injEq, reduceCtorEq, and_true, and_false, false_or, or_false, true_iff]
    fin_cases b₁
    · exact ⟨i, Or.inl ⟨rfl, HEq.rfl⟩⟩
    · exact ⟨i, Or.inr ⟨rfl, HEq.rfl⟩⟩
  · simp only [friendshipGraph_adj_inr, ne_eq, Sigma.mk.injEq, Sym2.eq_iff, Sum.inr.injEq,
      reduceCtorEq, false_and, and_false, or_self, false_or]
    refine ⟨fun ⟨hne, hij⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hij
      fin_cases b₁ <;> fin_cases b₂
      · exact (hne ⟨rfl, HEq.rfl⟩).elim
      · exact ⟨i, Or.inl ⟨⟨rfl, HEq.rfl⟩, ⟨rfl, HEq.rfl⟩⟩⟩
      · exact ⟨i, Or.inr ⟨⟨rfl, HEq.rfl⟩, ⟨rfl, HEq.rfl⟩⟩⟩
      · exact (hne ⟨rfl, HEq.rfl⟩).elim
    · rcases h with ⟨_, ⟨⟨rfl, hb₁⟩, ⟨rfl, hb₂⟩⟩ | ⟨⟨rfl, hb₁⟩, ⟨rfl, hb₂⟩⟩⟩ <;>
        cases eq_of_heq hb₁ <;> cases eq_of_heq hb₂
      · exact ⟨fun ⟨_, h01⟩ ↦ (by decide : (0 : Fin 2) ≠ 1) (eq_of_heq h01), rfl⟩
      · exact ⟨fun ⟨_, h10⟩ ↦ (by decide : (1 : Fin 2) ≠ 0) (eq_of_heq h10), rfl⟩

/-- Explicit vertex-and-edge characterization of `IsPetalGraph`: `G` is a petal graph
if and only if for some `m ≥ 1`, `V` decomposes into `2 * m + 1` pairwise distinct vertices
`x, v 0, ..., v (m - 1), w 0, ..., w (m - 1)` whose edges are precisely `{x, v i}`, `{x, w i}`,
and `{v i, w i}` for `i : Fin m`. -/
theorem isPetalGraph_iff_exists_verts {V : Type*} {G : SimpleGraph V} :
    (IsPetalGraph G) ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ (x : V) (v w : Fin m → V),
        Function.Injective v ∧ Function.Injective w ∧
        x ∉ Set.range v ∧ x ∉ Set.range w ∧ Disjoint (Set.range v) (Set.range w) ∧
        {x} ∪ Set.range v ∪ Set.range w = Set.univ ∧
        ∀ a b : V, G.Adj a b ↔
          ∃ i : Fin m, s(a, b) = s(x, v i) ∨ s(a, b) = s(x, w i) ∨ s(a, b) = s(v i, w i) := by
  constructor
  · rintro ⟨m, hm, ⟨e⟩⟩
    let g := e.symm
    refine ⟨m, hm, g (.inl 0), fun i ↦ g (.inr ⟨i, 0⟩), fun i ↦ g (.inr ⟨i, 1⟩),
      fun _ _ h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj (g.injective h))).1,
      fun _ _ h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj (g.injective h))).1,
      fun ⟨_, hi⟩ ↦ Sum.inl_ne_inr (g.injective hi.symm),
      fun ⟨_, hi⟩ ↦ Sum.inl_ne_inr (g.injective hi.symm), ?_, ?_, ?_⟩
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact (by decide : (1 : Fin 2) ≠ 0)
        (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (g.injective hj))).2)
    · refine Set.eq_univ_iff_forall.mpr fun a ↦ ?_
      rcases hga : e a with u | ⟨i, b⟩
      · exact Or.inl (Or.inl (by simpa [g, Subsingleton.elim u 0] using congrArg g hga))
      · fin_cases b
        · exact Or.inl (Or.inr ⟨i, by simpa [g] using (congrArg g hga).symm⟩)
        · exact Or.inr ⟨i, by simpa [g] using (congrArg g hga).symm⟩
    · intro a b
      rw [← e.map_adj_iff, friendshipGraph_adj_iff_exists_sym2]
      refine exists_congr fun i ↦ ?_
      have hmap : ∀ p q, s(e a, e b) = s(p, q) ↔ s(a, b) = s(g p, g q) := fun p q ↦ by
        rw [← (Sym2.map.injective g.injective).eq_iff]
        simp [g]
      exact or_congr (hmap _ _) (or_congr (hmap _ _) (hmap _ _))
  · rintro ⟨m, hm, x, v, w, hv, hw, hxv, hxw, hvw, hcov, hadj⟩
    let f : Fin 1 ⊕ (Σ _ : Fin m, Fin 2) → V
      | .inl _ => x
      | .inr ⟨i, b⟩ => if b = 0 then v i else w i
    have hinj : Function.Injective f := by
      rintro (u | ⟨i, b₁⟩) (u' | ⟨j, b₂⟩) h
      · exact congrArg Sum.inl (Subsingleton.elim u u')
      · fin_cases b₂
        · exact (hxv ⟨j, h.symm⟩).elim
        · exact (hxw ⟨j, h.symm⟩).elim
      · fin_cases b₁
        · exact (hxv ⟨i, h⟩).elim
        · exact (hxw ⟨i, h⟩).elim
      · fin_cases b₁ <;> fin_cases b₂
        · cases hv h; rfl
        · exact (Set.disjoint_left.mp hvw ⟨i, rfl⟩ ⟨j, h.symm⟩).elim
        · exact (Set.disjoint_left.mp hvw ⟨j, rfl⟩ ⟨i, h⟩).elim
        · cases hw h; rfl
    have hsurj : Function.Surjective f := fun a ↦ by
      have ha : a ∈ ({x} ∪ Set.range v ∪ Set.range w : Set V) := hcov.symm ▸ Set.mem_univ a
      rcases ha with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨.inl 0, rfl⟩
      · exact ⟨.inr ⟨i, 0⟩, rfl⟩
      · exact ⟨.inr ⟨i, 1⟩, rfl⟩
    let iso : friendshipGraph m ≃g G :=
      { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
        map_rel_iff' := fun {p q} ↦ by
          change G.Adj (f p) (f q) ↔ (friendshipGraph m).Adj p q
          rw [hadj, friendshipGraph_adj_iff_exists_sym2]
          refine exists_congr fun i ↦ ?_
          have hmap : ∀ r s, s(f p, f q) = s(f r, f s) ↔ s(p, q) = s(r, s) := fun r s ↦ by
            simpa using (Sym2.map.injective hinj).eq_iff (a := s(p, q)) (b := s(r, s))
          exact or_congr (hmap (.inl 0) (.inr ⟨i, 0⟩))
            (or_congr (hmap (.inl 0) (.inr ⟨i, 1⟩)) (hmap (.inr ⟨i, 0⟩) (.inr ⟨i, 1⟩))) }
    exact ⟨m, hm, ⟨iso.symm⟩⟩

/-- A simple graph `G` is a bipartite book graph (`m`-book graph) if it is isomorphic to
`bipartiteBookGraph m` for some `m ≥ 1`. -/
def IsBipartiteBookGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g bipartiteBookGraph m)

/-- Definitional unfolding of `IsBipartiteBookGraph`. -/
theorem isBipartiteBookGraph_def {V : Type*} (G : SimpleGraph V) :
    (IsBipartiteBookGraph G) = (∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g bipartiteBookGraph m)) := rfl

@[simp, grind =]
theorem isBipartiteBookGraph_iff {V : Type*} {G : SimpleGraph V} :
    (IsBipartiteBookGraph G) ↔ ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g bipartiteBookGraph m) := Iff.rfl

/-- Isomorphism invariance of `IsBipartiteBookGraph`. -/
theorem Iso.isBipartiteBookGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : (IsBipartiteBookGraph G) ↔ (IsBipartiteBookGraph H) :=
  ⟨fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans f⟩⟩, fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.trans f⟩⟩⟩

/-- For `1 ≤ m`, `bipartiteBookGraph m` is a bipartite book graph. -/
theorem isBipartiteBookGraph_bipartiteBookGraph {m : ℕ} (hm : 1 ≤ m) :
    IsBipartiteBookGraph (bipartiteBookGraph m) :=
  ⟨m, hm, ⟨Iso.refl⟩⟩

/-- The `4`-vertex path `SimpleGraph.pathGraph 4` is a bipartite book graph (`1`-book graph). -/
theorem isBipartiteBookGraph_pathGraph_four : IsBipartiteBookGraph (pathGraph 4) :=
  (Iso.isBipartiteBookGraph_iff bipartiteBookGraphOneIsoPathGraphFour).mp
    (isBipartiteBookGraph_bipartiteBookGraph le_rfl)

/-- The `6`-cycle `SimpleGraph.cycleGraph 6` is a bipartite book graph (`2`-book graph). -/
theorem isBipartiteBookGraph_cycleGraph_six : IsBipartiteBookGraph (cycleGraph 6) :=
  (Iso.isBipartiteBookGraph_iff bipartiteBookGraphTwoIsoCycleGraphSix).mp
    (isBipartiteBookGraph_bipartiteBookGraph (by decide))

/-- Every bipartite book graph is connected. -/
theorem IsBipartiteBookGraph.connected {V : Type*} {G : SimpleGraph V}
    (h : (IsBipartiteBookGraph G)) : G.Connected := by
  obtain ⟨m, hm, ⟨e⟩⟩ := h
  exact e.connected_iff.mpr (connected_bipartiteBookGraph hm)

/-- Every bipartite book graph is bipartite. -/
theorem IsBipartiteBookGraph.isBipartite {V : Type*} {G : SimpleGraph V}
    (h : (IsBipartiteBookGraph G)) : G.IsBipartite := by
  obtain ⟨m, _, ⟨e⟩⟩ := h
  obtain ⟨c⟩ := isBipartite_bipartiteBookGraph m
  exact ⟨c.comp e.toHom⟩

/-- Every finite bipartite book graph has at least `4` vertices. -/
theorem IsBipartiteBookGraph.four_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (IsBipartiteBookGraph G)) : 4 ≤ Fintype.card V := by
  obtain ⟨m, hm, ⟨e⟩⟩ := h
  have hcard : Fintype.card V = 2 * m + 2 := by
    rw [Fintype.card_congr e.toEquiv, card_bipartiteBookGraph_verts]
  omega

/-- Every finite bipartite book graph has an even number of vertices. -/
theorem IsBipartiteBookGraph.even_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (IsBipartiteBookGraph G)) : Even (Fintype.card V) := by
  obtain ⟨m, _, ⟨e⟩⟩ := h
  rw [Fintype.card_congr e.toEquiv, card_bipartiteBookGraph_verts]
  exact ⟨m + 1, by omega⟩

/-- Vertex-count recovery for a finite bipartite book graph: `Fintype.card V = 2 * m + 2` with
`m = (Fintype.card V - 2) / 2`. -/
theorem IsBipartiteBookGraph.card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (IsBipartiteBookGraph G)) : Fintype.card V = 2 * ((Fintype.card V - 2) / 2) + 2 := by
  obtain ⟨m, _, ⟨e⟩⟩ := h
  have hcard : Fintype.card V = 2 * m + 2 := by
    rw [Fintype.card_congr e.toEquiv, card_bipartiteBookGraph_verts]
  omega

/-- For any finite bipartite book graph on `V`, `1 ≤ (Fintype.card V - 2) / 2`. -/
theorem IsBipartiteBookGraph.one_le_half_card_sub_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (IsBipartiteBookGraph G)) : 1 ≤ (Fintype.card V - 2) / 2 := by
  have h4 := (IsBipartiteBookGraph.four_le_card h)
  omega

/-- Every finite bipartite book graph `G` on `V` is isomorphic to
`bipartiteBookGraph ((Fintype.card V - 2) / 2)`. -/
theorem IsBipartiteBookGraph.nonempty_iso_bipartiteBookGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : (IsBipartiteBookGraph G)) :
    Nonempty (G ≃g bipartiteBookGraph ((Fintype.card V - 2) / 2)) := by
  obtain ⟨m, _, ⟨e⟩⟩ := h
  have hm_eq : (Fintype.card V - 2) / 2 = m := by
    rw [Fintype.card_congr e.toEquiv, card_bipartiteBookGraph_verts]
    omega
  rw [hm_eq]
  exact ⟨e⟩

/-- Every finite bipartite book graph has minimum degree `1` or `2`. -/
theorem IsBipartiteBookGraph.minDegree_eq_one_or_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : (IsBipartiteBookGraph G)) :
    G.minDegree = 1 ∨ G.minDegree = 2 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := h
  rw [iso_minDegree_eq e]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact Or.inl minDegree_bipartiteBookGraph_one
  · exact Or.inr (minDegree_bipartiteBookGraph_of_two_le hm2)

/-- A finite bipartite book graph has minimum degree `1` if and only if it is isomorphic to
`SimpleGraph.pathGraph 4`. -/
theorem IsBipartiteBookGraph.minDegree_eq_one_iff_nonempty_iso_pathGraph_four
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (IsBipartiteBookGraph G)) :
    G.minDegree = 1 ↔ Nonempty (G ≃g pathGraph 4) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := h
  rw [iso_minDegree_eq e]
  constructor
  · intro hmin
    rcases eq_or_lt_of_le hm with rfl | hm2
    · exact ⟨e.trans bipartiteBookGraphOneIsoPathGraphFour⟩
    · rw [minDegree_bipartiteBookGraph_of_two_le hm2] at hmin
      omega
  · rintro ⟨f⟩
    have hcard : Fintype.card (Fin 2 ⊕ (Fin m × Fin 2)) = Fintype.card (Fin 4) :=
      Fintype.card_congr (e.symm.trans f).toEquiv
    rw [card_bipartiteBookGraph_verts, Fintype.card_fin] at hcard
    have hm1 : m = 1 := by omega
    subst hm1
    exact minDegree_bipartiteBookGraph_one

/-- No petal graph is a bipartite book graph. -/
theorem IsPetalGraph.not_isBipartiteBookGraph {V : Type*} {G : SimpleGraph V}
    (h : (IsPetalGraph G)) : ¬ (IsBipartiteBookGraph G) := by
  rintro ⟨m₂, _, ⟨e₂⟩⟩
  obtain ⟨m₁, _, ⟨e₁⟩⟩ := h
  have hcard : Fintype.card (Fin 1 ⊕ Σ _ : Fin m₁, Fin 2) =
      Fintype.card (Fin 2 ⊕ (Fin m₂ × Fin 2)) :=
    Fintype.card_congr (e₁.symm.trans e₂).toEquiv
  rw [card_friendshipGraph_verts, card_bipartiteBookGraph_verts] at hcard
  omega

/-- No bipartite book graph is a petal graph. -/
theorem IsBipartiteBookGraph.not_isPetalGraph {V : Type*} {G : SimpleGraph V}
    (h : (IsBipartiteBookGraph G)) : ¬ (IsPetalGraph G) :=
  fun hp ↦ (IsPetalGraph.not_isBipartiteBookGraph hp) h

private lemma bipartiteBookGraph_adj_iff_exists_sym2 {m : ℕ}
    (p q : Fin 2 ⊕ (Fin m × Fin 2)) :
    (bipartiteBookGraph m).Adj p q ↔
      ∃ i : Fin m, s(p, q) = s(.inl 0, .inr (i, 0)) ∨
        s(p, q) = s(.inl 1, .inr (i, 1)) ∨ s(p, q) = s(.inr (i, 0), .inr (i, 1)) := by
  rcases p with b₁ | ⟨i, b₁⟩ <;> rcases q with b₂ | ⟨j, b₂⟩
  · simp
  · simp only [bipartiteBookGraph_adj_inl_inr, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq, false_and, and_false, or_false]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      fin_cases b₁
      · exact ⟨j, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨j, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · rcases h with ⟨_, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;> rfl
  · simp only [bipartiteBookGraph_adj_inr_inl, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq, and_false, false_or, or_false]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      fin_cases b₁
      · exact ⟨i, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
      · exact ⟨i, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · rcases h with ⟨_, ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩ <;> rfl
  · simp only [bipartiteBookGraph_adj_inr, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq, false_and, and_false, or_self, false_or]
    refine ⟨fun ⟨hij, hne⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hij
      fin_cases b₁ <;> fin_cases b₂
      · exact (hne rfl).elim
      · exact ⟨i, Or.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
      · exact ⟨i, Or.inr ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
      · exact (hne rfl).elim
    · rcases h with ⟨_, ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩ <;> exact ⟨rfl, by decide⟩

/-- Explicit vertex-and-edge characterization of `IsBipartiteBookGraph`: `G` is a
bipartite book graph if and only if for some `m ≥ 1`, `V` decomposes into `2 * m + 2` pairwise
distinct vertices `x, y, v 0, ..., v (m - 1), w 0, ..., w (m - 1)` whose edges are precisely
`{x, v i}`, `{y, w i}`, and `{v i, w i}` for `i : Fin m`. -/
theorem isBipartiteBookGraph_iff_exists_verts {V : Type*} {G : SimpleGraph V} :
    (IsBipartiteBookGraph G) ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ (x y : V) (v w : Fin m → V),
        x ≠ y ∧ Function.Injective v ∧ Function.Injective w ∧
        x ∉ Set.range v ∧ x ∉ Set.range w ∧ y ∉ Set.range v ∧ y ∉ Set.range w ∧
        Disjoint (Set.range v) (Set.range w) ∧
        {x, y} ∪ Set.range v ∪ Set.range w = Set.univ ∧
        ∀ a b : V, G.Adj a b ↔
          ∃ i : Fin m, s(a, b) = s(x, v i) ∨ s(a, b) = s(y, w i) ∨ s(a, b) = s(v i, w i) := by
  constructor
  · rintro ⟨m, hm, ⟨e⟩⟩
    let g := e.symm
    refine ⟨m, hm, g (.inl 0), g (.inl 1), fun i ↦ g (.inr (i, 0)), fun i ↦ g (.inr (i, 1)),
      fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (g.injective h)),
      fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (g.injective h))).1,
      fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (g.injective h))).1,
      fun ⟨_, hi⟩ ↦ Sum.inl_ne_inr (g.injective hi.symm),
      fun ⟨_, hi⟩ ↦ Sum.inl_ne_inr (g.injective hi.symm),
      fun ⟨_, hi⟩ ↦ Sum.inl_ne_inr (g.injective hi.symm),
      fun ⟨_, hi⟩ ↦ Sum.inl_ne_inr (g.injective hi.symm), ?_, ?_, ?_⟩
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact (by decide : (1 : Fin 2) ≠ 0) (Prod.mk.inj (Sum.inr.inj (g.injective hj))).2
    · refine Set.eq_univ_iff_forall.mpr fun a ↦ ?_
      rcases hga : e a with b | ⟨i, b⟩
      · fin_cases b
        · exact Or.inl (Or.inl (Or.inl (by simpa [g] using congrArg g hga)))
        · exact Or.inl (Or.inl (Or.inr (by simpa [g] using congrArg g hga)))
      · fin_cases b
        · exact Or.inl (Or.inr ⟨i, by simpa [g] using (congrArg g hga).symm⟩)
        · exact Or.inr ⟨i, by simpa [g] using (congrArg g hga).symm⟩
    · intro a b
      rw [← e.map_adj_iff, bipartiteBookGraph_adj_iff_exists_sym2]
      refine exists_congr fun i ↦ ?_
      have hmap : ∀ p q, s(e a, e b) = s(p, q) ↔ s(a, b) = s(g p, g q) := fun p q ↦ by
        rw [← (Sym2.map.injective g.injective).eq_iff]
        simp [g]
      exact or_congr (hmap _ _) (or_congr (hmap _ _) (hmap _ _))
  · rintro ⟨m, hm, x, y, v, w, hxy, hv, hw, hxv, hxw, hyv, hyw, hvw, hcov, hadj⟩
    let f : Fin 2 ⊕ (Fin m × Fin 2) → V
      | .inl b => if b = 0 then x else y
      | .inr (i, b) => if b = 0 then v i else w i
    have hinj : Function.Injective f := by
      rintro (b₁ | ⟨i, b₁⟩) (b₂ | ⟨j, b₂⟩) h
      · fin_cases b₁ <;> fin_cases b₂
        · rfl
        · exact (hxy h).elim
        · exact (hxy h.symm).elim
        · rfl
      · fin_cases b₁ <;> fin_cases b₂
        · exact (hxv ⟨j, h.symm⟩).elim
        · exact (hxw ⟨j, h.symm⟩).elim
        · exact (hyv ⟨j, h.symm⟩).elim
        · exact (hyw ⟨j, h.symm⟩).elim
      · fin_cases b₁ <;> fin_cases b₂
        · exact (hxv ⟨i, h⟩).elim
        · exact (hyv ⟨i, h⟩).elim
        · exact (hxw ⟨i, h⟩).elim
        · exact (hyw ⟨i, h⟩).elim
      · fin_cases b₁ <;> fin_cases b₂
        · cases hv h; rfl
        · exact (Set.disjoint_left.mp hvw ⟨i, rfl⟩ ⟨j, h.symm⟩).elim
        · exact (Set.disjoint_left.mp hvw ⟨j, rfl⟩ ⟨i, h⟩).elim
        · cases hw h; rfl
    have hsurj : Function.Surjective f := fun a ↦ by
      have ha : a ∈ ({x, y} ∪ Set.range v ∪ Set.range w : Set V) := hcov.symm ▸ Set.mem_univ a
      rcases ha with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨.inl 0, rfl⟩
      · exact ⟨.inl 1, rfl⟩
      · exact ⟨.inr (i, 0), rfl⟩
      · exact ⟨.inr (i, 1), rfl⟩
    let iso : bipartiteBookGraph m ≃g G :=
      { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
        map_rel_iff' := fun {p q} ↦ by
          change G.Adj (f p) (f q) ↔ (bipartiteBookGraph m).Adj p q
          rw [hadj, bipartiteBookGraph_adj_iff_exists_sym2]
          refine exists_congr fun i ↦ ?_
          have hmap : ∀ r s, s(f p, f q) = s(f r, f s) ↔ s(p, q) = s(r, s) := fun r s ↦ by
            simpa using (Sym2.map.injective hinj).eq_iff (a := s(p, q)) (b := s(r, s))
          exact or_congr (hmap (.inl 0) (.inr (i, 0)))
            (or_congr (hmap (.inl 1) (.inr (i, 1))) (hmap (.inr (i, 0)) (.inr (i, 1)))) }
    exact ⟨m, hm, ⟨iso.symm⟩⟩

end OptimalClasses

/-! ### 4. Structural Path and Cycle Recognition Lemmas -/

section StructuralRecognition

private lemma nonempty_iso_cycleGraph_of_isCycle_of_degree_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2)
    {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsCycle) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hn : 3 ≤ p.length := hp.three_le_length
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (G := G) (n := p.length) (by omega)).mpr
    ⟨v₀, p, hp, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, p.length = k + 3 := ⟨p.length - 3, by omega⟩
  rw [hk] at f
  have hnbhd : ∀ i : Fin (k + 3),
      f.toHom '' (cycleGraph (k + 3)).neighborSet i = G.neighborSet (f.toHom i) := by
    intro i
    have hsub : f.toHom '' (cycleGraph (k + 3)).neighborSet i ⊆ G.neighborSet (f.toHom i) := by
      rintro _ ⟨j, hj, rfl⟩
      exact f.toHom.map_rel hj
    have hcard_im : (f.toHom '' (cycleGraph (k + 3)).neighborSet i).ncard = 2 := by
      rw [Set.ncard_image_of_injective _ f.injective, ncard_neighborSet, cycleGraph_degree_three_le]
    have hcard_G : (G.neighborSet (f.toHom i)).ncard ≤ 2 := by
      rw [ncard_neighborSet]
      exact hdeg (f.toHom i)
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hsurj : Function.Surjective f.toHom := by
    intro x
    by_contra hx
    obtain ⟨d, -, ⟨i, hi⟩, hd2⟩ :=
      ((hG.preconnected (f.toHom 0) x).some).exists_boundary_dart
        (Set.range f.toHom) ⟨0, rfl⟩ hx
    have hmem : d.snd ∈ G.neighborSet (f.toHom i) := by
      rw [hi]
      exact d.adj
    rw [← hnbhd i] at hmem
    obtain ⟨j, -, hj⟩ := hmem
    exact hd2 ⟨j, hj⟩
  let iso : cycleGraph (k + 3) ≃g G :=
    { toEquiv := Equiv.ofBijective f.toHom ⟨f.injective, hsurj⟩
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f.toHom i) (f.toHom j) ↔ (cycleGraph (k + 3)).Adj i j
        rw [← mem_neighborSet, ← hnbhd i, f.injective.mem_set_image, mem_neighborSet] }
  have hcard : k + 3 = Fintype.card V := by
    rw [← Fintype.card_fin (k + 3)]
    exact Fintype.card_congr iso.toEquiv
  refine ⟨by omega, ?_⟩
  rw [← hcard]
  exact ⟨iso.symm⟩

/-- Every finite connected simple graph of maximum degree at most `2` having at least one vertex of
degree `1` is isomorphic to `SimpleGraph.pathGraph (Fintype.card V)`. -/
theorem Connected.nonempty_iso_pathGraph_of_forall_degree_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2) (h1 : ∃ u : V, G.degree u = 1) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have hacyc : G.IsAcyclic := by
    intro v₀ p hp
    obtain ⟨h3, ⟨e⟩⟩ := nonempty_iso_cycleGraph_of_isCycle_of_degree_le_two hG hdeg hp
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 3 := ⟨Fintype.card V - 3, by omega⟩
    rw [hk] at e
    obtain ⟨u, hu⟩ := h1
    have hdeg_u := iso_degree_eq e u
    rw [hu, cycleGraph_degree_three_le] at hdeg_u
    omega
  exact (⟨hG, hacyc⟩ : G.IsTree).nonempty_iso_pathGraph_of_degree_le_two hdeg

/-- Every finite connected `2`-regular simple graph on at least `3` vertices is isomorphic to
`SimpleGraph.cycleGraph (Fintype.card V)`. -/
theorem Connected.nonempty_iso_cycleGraph_of_forall_degree_eq_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hdeg : ∀ v : V, G.degree v = 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hle : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (hdeg v).le
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    obtain ⟨e⟩ := (⟨hG, hacyc⟩ : G.IsTree).nonempty_iso_pathGraph_of_degree_le_two hle
    let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    let i₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
    have hnbhd0 : (pathGraph (Fintype.card V)).neighborSet i₀ = {i₁} := by
      ext j
      simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff, Fin.ext_iff, i₀, i₁]
      omega
    have hdeg0 : (pathGraph (Fintype.card V)).degree i₀ = 1 := by
      rw [← ncard_neighborSet, hnbhd0, Set.ncard_singleton]
    have hu := iso_degree_eq e (e.symm i₀)
    rw [e.apply_symm_apply, hdeg0, hdeg] at hu
    omega
  obtain ⟨v₀, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
  exact (nonempty_iso_cycleGraph_of_isCycle_of_degree_le_two hG hle hp).2

end StructuralRecognition

end Papers.arxiv_2110_08751
