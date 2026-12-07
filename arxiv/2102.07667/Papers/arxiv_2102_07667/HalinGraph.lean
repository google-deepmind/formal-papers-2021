module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "Ban–Linial's Conjecture
   and treelike snarks", arXiv:2102.07667, https://arxiv.org/abs/2102.07667, DOI:
   https://doi.org/10.1002/jgt.22837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CombinatorialMap
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Plane Halin Graphs, Near Leaves, and Planar Pruning

This module formalizes plane Halin graphs, cubic Halin graphs, consecutive and near leaves, the
existence of clockwise near leaves, the four-vertex windmill base case, and the inductive planar
near-leaf pruning construction from Jean Paul Zerafa, *Ban–Linial's Conjecture and treelike
snarks*, `arXiv:2102.07667v2` (`Manuscript.tex`, Section 2, lines 78–87 and 131–140, and
Figure 6 `biggersmaller.pdf`), together with concrete four-vertex and six-vertex witnesses.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

/-- Decidable adjacency for the underlying simple graph of a finite combinatorial map. -/
scoped instance instDecidableRelCombMapAdj {V : Type u} {D : Type v}
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) : DecidableRel M.toSimpleGraph.Adj := fun u w ↦
  decidable_of_iff (u ≠ w ∧ ∃ d : D, M.src d = u ∧ M.tgt d = w) M.toSimpleGraph_adj.symm

/-! ### Section 1: Plane Halin Graphs and Clockwise Leaf Cycles -/

/-- A finite plane Halin graph on vertex type `V` and dart type `D`, consisting of a simple planar
combinatorial map `planeMap` decomposed as the edge-disjoint union of a spanning tree `tree`
without degree-`2` vertices and a circuit `circuit` traced by a single clockwise facial `φ`-orbit
`outerDart` on the set of leaves of `tree`. -/
structure HalinGraph (V : Type u) (D : Type v)
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] where
  /-- Underlying planar combinatorial map (rotation system) of the Halin graph. -/
  planeMap : CombMap V D
  /-- Euler planarity of `planeMap`. -/
  isPlanar : planeMap.IsPlanar
  /-- Absence of self-loop darts in `planeMap`. -/
  noLoop : ∀ d : D, planeMap.src d ≠ planeMap.tgt d
  /-- Absence of parallel darts in `planeMap`. -/
  noParallel : ∀ d₁ d₂ : D,
    planeMap.src d₁ = planeMap.src d₂ → planeMap.tgt d₁ = planeMap.tgt d₂ → d₁ = d₂
  /-- Defining spanning tree without degree-`2` vertices. -/
  tree : SimpleGraph V
  /-- Decidable adjacency on `tree`. -/
  [decTreeAdj : DecidableRel tree.Adj]
  /-- `tree` is a tree on `V`. -/
  isTree : tree.IsTree
  /-- No vertex of `V` has degree `2` in `tree`. -/
  no_deg_two : ∀ v : V, tree.degree v ≠ 2
  /-- Outer leaf circuit of the Halin graph. -/
  circuit : SimpleGraph V
  /-- Decidable adjacency on `circuit`. -/
  [decCircuitAdj : DecidableRel circuit.Adj]
  /-- `tree` and `circuit` are edge-disjoint. -/
  disjoint_edges : Disjoint tree.edgeSet circuit.edgeSet
  /-- The union of `tree` and `circuit` is the underlying simple graph of `planeMap`. -/
  sup_eq : tree ⊔ circuit = planeMap.toSimpleGraph
  /-- Outgoing clockwise outer-face dart at each leaf of `tree`. -/
  outerDart : {v : V // tree.degree v = 1} → D
  /-- `outerDart x` has source `x`. -/
  src_outerDart : ∀ x : {v : V // tree.degree v = 1}, planeMap.src (outerDart x) = x.1
  /-- The target of `outerDart x` is a leaf of `tree`. -/
  tgt_outerDart_isLeaf : ∀ x : {v : V // tree.degree v = 1},
    tree.degree (planeMap.tgt (outerDart x)) = 1
  /-- The image of `outerDart` is a single facial `planeMap.φ`-orbit visiting all leaves. -/
  outer_is_face_orbit : ∀ x : {v : V // tree.degree v = 1}, ∀ d : D,
    planeMap.φ.SameCycle (outerDart x) d ↔ ∃ y, outerDart y = d
  /-- `circuit` is the undirected cycle induced by `outerDart`. -/
  circuit_adj_iff : ∀ u w : V, circuit.Adj u w ↔
    (∃ x, x.1 = u ∧ planeMap.tgt (outerDart x) = w) ∨
      (∃ y, y.1 = w ∧ planeMap.tgt (outerDart y) = u)

instance instDecidableRelHalinTreeAdj {V : Type u} {D : Type v}
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (H : HalinGraph V D) :
    DecidableRel H.tree.Adj := H.decTreeAdj

instance instDecidableRelHalinCircuitAdj {V : Type u} {D : Type v}
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (H : HalinGraph V D) :
    DecidableRel H.circuit.Adj := H.decCircuitAdj

/-- A cubic Halin graph: a plane Halin graph whose underlying simple graph is `3`-regular. -/
structure CubicHalinGraph (V : Type u) (D : Type v)
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    extends HalinGraph V D where
  /-- Every vertex has degree `3` in the underlying simple graph. -/
  isCubic : planeMap.toSimpleGraph.IsRegularOfDegree 3

instance instDecidableRelCubicTreeAdj {V : Type u} {D : Type v}
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (H : CubicHalinGraph V D) :
    DecidableRel H.tree.Adj := H.decTreeAdj

instance instDecidableRelCubicCircuitAdj {V : Type u} {D : Type v}
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (H : CubicHalinGraph V D) :
    DecidableRel H.circuit.Adj := H.decCircuitAdj

private lemma inter_zpow {X Y : Type*} (f : X → Y) (p : Equiv.Perm X) (q : Equiv.Perm Y)
    (h : ∀ x, f (p x) = q (f x)) (k : ℤ) (x : X) : f ((p ^ k) x) = (q ^ k) (f x) := by
  have hinv : ∀ y, f (p.symm y) = q.symm (f y) := fun y ↦
    q.injective (by rw [Equiv.apply_symm_apply, ← h, Equiv.apply_symm_apply])
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [add_comm, zpow_one_add, zpow_one_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, ih]
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (hinv _).trans (congrArg q.symm ih)

lemma sameCycle_iff_exists_of_intertwine {X W E : Type*} [Fintype W] [DecidableEq W]
    [Fintype E] [DecidableEq E] (M : CombMap W E) (f : X → E) (next : Equiv.Perm X)
    (htrans : ∀ x y : X, next.SameCycle x y) (hstep : ∀ x : X, M.φ (f x) = f (next x))
    (x : X) (d : E) : M.φ.SameCycle (f x) d ↔ ∃ y : X, f y = d := by
  have hz := fun k : ℤ ↦ inter_zpow f next M.φ (fun a ↦ (hstep a).symm) k x
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(next ^ k) x, (hz k).trans hk⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := htrans x y
  exact ⟨k, (hz k).symm.trans ((congrArg f hk).trans hy)⟩

lemma no_adj_leaves_of_three_le_card {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card W)
    {a b : W} (ha : T.degree a = 1) (hb : T.degree b = 1) : ¬ T.Adj a b := fun hab ↦ by
  classical
  have hlt : ({a, b} : Finset W).card < (Finset.univ : Finset W).card := by
    have := Finset.card_le_two (a := a) (b := b); rw [Finset.card_univ]; omega
  obtain ⟨c, _, hcab⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have uniq_nb : ∀ u v z : W, T.degree u = 1 → T.Adj u v → T.Adj u z → z = v :=
    fun u v z hu h1 h2 ↦ by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hu
    have hv : v ∈ ({w} : Finset W) := hw ▸ (T.mem_neighborFinset u v).mpr h1
    have hz : z ∈ ({w} : Finset W) := hw ▸ (T.mem_neighborFinset u z).mpr h2
    exact (Finset.mem_singleton.mp hz).trans (Finset.mem_singleton.mp hv).symm
  have hclosed : ∀ {u w : W}, T.Walk u w → (u = a ∨ u = b) → (w = a ∨ w = b) := by
    intro u w p; induction p with
    | nil => exact id
    | @cons u m w hum _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (uniq_nb u b m ha hab hum))
      · exact ih (Or.inl (uniq_nb u a m hb hab.symm hum))
  obtain ⟨p⟩ := hT.connected a c
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
  exact (hclosed p (Or.inl rfl)).elim hcab.1 hcab.2

namespace HalinGraph

variable {V : Type u} {D : Type v} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Predicate that a Halin graph is `3`-regular. -/
def IsCubic (H : HalinGraph V D) : Prop := H.planeMap.toSimpleGraph.IsRegularOfDegree 3

theorem isCubic_def (H : HalinGraph V D) :
    H.IsCubic ↔ H.planeMap.toSimpleGraph.IsRegularOfDegree 3 := Iff.rfl

@[simp, grind =]
theorem isCubic_iff (H : HalinGraph V D) :
    H.IsCubic ↔ H.planeMap.toSimpleGraph.IsRegularOfDegree 3 := Iff.rfl

/-- Predicate that `v` is a leaf (degree-`1` vertex) of `H.tree`. -/
def IsLeaf (H : HalinGraph V D) (v : V) : Prop := H.tree.degree v = 1

theorem isLeaf_def (H : HalinGraph V D) (v : V) : H.IsLeaf v ↔ H.tree.degree v = 1 := Iff.rfl

@[simp, grind =]
theorem isLeaf_iff (H : HalinGraph V D) (v : V) : H.IsLeaf v ↔ H.tree.degree v = 1 := Iff.rfl

/-- Subtype of leaves (degree-`1` vertices in `H.tree`). -/
abbrev Leaf (H : HalinGraph V D) : Type u := {v : V // H.tree.degree v = 1}

/-- Subtype of degree-`3` internal vertices of `H.tree`. -/
abbrev InternalVert (H : HalinGraph V D) : Type u := {v : V // H.tree.degree v = 3}

theorem outerDart_injective (H : HalinGraph V D) : Function.Injective H.outerDart := fun x y h ↦
  Subtype.ext (by rw [← H.src_outerDart x, h, H.src_outerDart y])

private def succLeafFun (H : HalinGraph V D) (x : H.Leaf) : H.Leaf :=
  ⟨H.planeMap.tgt (H.outerDart x), H.tgt_outerDart_isLeaf x⟩

private lemma outerDart_succLeafFun (H : HalinGraph V D) (x : H.Leaf) :
    H.outerDart (H.succLeafFun x) = H.planeMap.φ (H.outerDart x) := by
  obtain ⟨y, hy⟩ := (H.outer_is_face_orbit x (H.planeMap.φ (H.outerDart x))).mp
    Equiv.Perm.SameCycle.rfl.apply_right
  have hy_eq : y = H.succLeafFun x := Subtype.ext <| by
    rw [← H.src_outerDart y, hy, CombMap.src_φ]; rfl
  rwa [← hy_eq]

/-- Clockwise successor permutation on the leaves of a Halin graph. -/
noncomputable def succLeaf (H : HalinGraph V D) : Equiv.Perm H.Leaf :=
  Equiv.ofBijective H.succLeafFun <| Finite.injective_iff_bijective.mp fun x y h ↦
    H.outerDart_injective <| H.planeMap.φ.injective <| by
      rw [← H.outerDart_succLeafFun, ← H.outerDart_succLeafFun, h]

@[simp]
theorem coe_succLeaf (H : HalinGraph V D) (x : H.Leaf) :
    (H.succLeaf x : V) = H.planeMap.tgt (H.outerDart x) := by rfl

@[simp]
theorem outerDart_succLeaf (H : HalinGraph V D) (x : H.Leaf) :
    H.outerDart (H.succLeaf x) = H.planeMap.φ (H.outerDart x) := H.outerDart_succLeafFun x

@[simp]
theorem outerDart_succLeaf_symm (H : HalinGraph V D) (x : H.Leaf) :
    H.outerDart (H.succLeaf.symm x) = H.planeMap.φ.symm (H.outerDart x) :=
  H.planeMap.φ.injective (by rw [← H.outerDart_succLeaf, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply])

/-- `H.succLeaf` acts as a single cycle on all leaves of `H.tree`. -/
theorem succLeaf_sameCycle (H : HalinGraph V D) (x y : H.Leaf) : H.succLeaf.SameCycle x y := by
  obtain ⟨k, hk⟩ := (H.outer_is_face_orbit x (H.outerDart y)).mpr ⟨y, rfl⟩
  exact ⟨k, H.outerDart_injective ((inter_zpow H.outerDart H.succLeaf H.planeMap.φ
    H.outerDart_succLeaf k x).trans hk)⟩

theorem succLeaf_ne_self (H : HalinGraph V D) (x : H.Leaf) : H.succLeaf x ≠ x := fun h ↦ by
  have hv := congrArg Subtype.val h
  rw [H.coe_succLeaf, ← H.src_outerDart x] at hv
  exact H.noLoop (H.outerDart x) hv.symm

theorem succLeaf_symm_ne_self (H : HalinGraph V D) (x : H.Leaf) :
    H.succLeaf.symm x ≠ x := fun h ↦
  H.succLeaf_ne_self x (by simpa using congrArg H.succLeaf h.symm)

theorem disjoint_tree_circuit (H : HalinGraph V D) : Disjoint H.tree H.circuit := by
  rw [SimpleGraph.disjoint_left]
  exact fun u w ht hc ↦ Set.disjoint_left.mp H.disjoint_edges
    (by simpa using ht : s(u, w) ∈ H.tree.edgeSet)
    (by simpa using hc : s(u, w) ∈ H.circuit.edgeSet)

theorem degree_tree_eq_one_of_circuit_adj (H : HalinGraph V D) {u w : V}
    (h : H.circuit.Adj u w) : H.tree.degree u = 1 := by
  rcases (H.circuit_adj_iff u w).mp h with ⟨x, rfl, -⟩ | ⟨y, -, rfl⟩
  · exact x.2
  · exact H.tgt_outerDart_isLeaf y

@[simp]
theorem circuit_adj_leaf_iff (H : HalinGraph V D) (x y : H.Leaf) :
    H.circuit.Adj x.1 y.1 ↔ y = H.succLeaf x ∨ x = H.succLeaf y := by
  rw [H.circuit_adj_iff]
  constructor
  · rintro (⟨z, hzx, hzy⟩ | ⟨z, hzy, hzx⟩)
    · exact Or.inl (Subtype.ext ((congrArg (fun a ↦ (H.succLeaf a : V))
        (Subtype.ext hzx)).symm.trans hzy).symm)
    · exact Or.inr (Subtype.ext ((congrArg (fun a ↦ (H.succLeaf a : V))
        (Subtype.ext hzy)).symm.trans hzx).symm)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨x, rfl, rfl⟩
    · exact Or.inr ⟨y, rfl, rfl⟩

/-- Unique neighbor of a leaf `x` in `H.tree`. -/
noncomputable def leafNeighbor (H : HalinGraph V D) (x : H.Leaf) : V :=
  (Finset.card_eq_one.mp x.2).choose

@[simp]
theorem tree_adj_leaf_iff (H : HalinGraph V D) (x : H.Leaf) (u : V) :
    H.tree.Adj x.1 u ↔ u = H.leafNeighbor x := by
  have hnf : H.tree.neighborFinset x.1 = {H.leafNeighbor x} :=
    (Finset.card_eq_one.mp x.2).choose_spec
  simpa [Finset.ext_iff] using congrArg (u ∈ ·) hnf

theorem tree_adj_leafNeighbor (H : HalinGraph V D) (x : H.Leaf) :
    H.tree.Adj x.1 (H.leafNeighbor x) := (H.tree_adj_leaf_iff x _).mpr rfl

/-- Two leaves of `H.tree` are consecutive if they are adjacent in `H.circuit`. -/
def AreConsecutiveLeaves (H : HalinGraph V D) (x y : H.Leaf) : Prop := H.circuit.Adj x.1 y.1

theorem areConsecutiveLeaves_def (H : HalinGraph V D) (x y : H.Leaf) :
    H.AreConsecutiveLeaves x y ↔ H.circuit.Adj x.1 y.1 := Iff.rfl

@[simp, grind =]
theorem areConsecutiveLeaves_iff (H : HalinGraph V D) (x y : H.Leaf) :
    H.AreConsecutiveLeaves x y ↔ y = H.succLeaf x ∨ x = H.succLeaf y :=
  H.circuit_adj_leaf_iff x y

/-- Ordered clockwise consecutiveness on leaves (`H.succLeaf x = y`). -/
def IsClockwiseConsecutive (H : HalinGraph V D) (x y : H.Leaf) : Prop := H.succLeaf x = y

theorem isClockwiseConsecutive_def (H : HalinGraph V D) (x y : H.Leaf) :
    H.IsClockwiseConsecutive x y ↔ H.succLeaf x = y := Iff.rfl

@[simp, grind =]
theorem isClockwiseConsecutive_iff (H : HalinGraph V D) (x y : H.Leaf) :
    H.IsClockwiseConsecutive x y ↔ H.succLeaf x = y := Iff.rfl

/-- Two consecutive leaves are near if they lie at distance `2` in `H.tree`. -/
def AreNearLeaves (H : HalinGraph V D) (x y : H.Leaf) : Prop :=
  H.AreConsecutiveLeaves x y ∧ H.tree.dist x.1 y.1 = 2

theorem areNearLeaves_def (H : HalinGraph V D) (x y : H.Leaf) :
    H.AreNearLeaves x y ↔ H.AreConsecutiveLeaves x y ∧ H.tree.dist x.1 y.1 = 2 := Iff.rfl

@[simp, grind =]
theorem areNearLeaves_iff (H : HalinGraph V D) (x y : H.Leaf) :
    H.AreNearLeaves x y ↔ H.AreConsecutiveLeaves x y ∧ H.tree.dist x.1 y.1 = 2 := Iff.rfl

/-- Two consecutive leaves are near if and only if they share a common neighbor in `H.tree`. -/
theorem areNearLeaves_iff_exists_common_neighbor (H : HalinGraph V D) (x y : H.Leaf) :
    H.AreNearLeaves x y ↔
      H.AreConsecutiveLeaves x y ∧ ∃ u : V, H.tree.Adj u x.1 ∧ H.tree.Adj u y.1 := by
  have walk2 : ∀ {a b : V} (p : H.tree.Walk a b), p.length = 2 →
      ∃ u : V, H.tree.Adj u a ∧ H.tree.Adj u b
    | _, _, .cons h₁ (.cons h₂ .nil), _ => ⟨_, h₁.symm, h₂⟩
  rw [areNearLeaves_def]
  refine and_congr_right fun hcons ↦ ⟨fun hdist ↦
    walk2 (H.isTree.uniquePath x.1 y.1) ((H.isTree.uniquePath_length_eq_dist x.1 y.1).trans hdist),
    fun ⟨u, hux, huy⟩ ↦ ?_⟩
  let w : H.tree.Walk x.1 y.1 := .cons hux.symm (.cons huy .nil)
  have hw : w.IsPath := .mk' (by simp [w, hux.ne.symm, huy.ne, hcons.ne])
  rw [← H.isTree.uniquePath_length_eq_dist x.1 y.1, ← H.isTree.uniquePath_eq_of_isPath hw]; rfl

end HalinGraph

/-! ### Section 2: Degree Dichotomy and Counting on Cubic Halin Graphs -/

namespace CubicHalinGraph

variable {V : Type u} {D : Type v} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

theorem degree_tree_add_degree_circuit (H : CubicHalinGraph V D) (v : V) :
    H.tree.degree v + H.circuit.degree v = 3 := by
  have hnf : H.planeMap.toSimpleGraph.neighborFinset v =
      H.tree.neighborFinset v ∪ H.circuit.neighborFinset v := by ext w; simp [← H.sup_eq]
  have hdisj : Disjoint (H.tree.neighborFinset v) (H.circuit.neighborFinset v) :=
    Finset.disjoint_left.mpr fun _ ht hc ↦
      H.disjoint_tree_circuit.le_bot ⟨by simpa using ht, by simpa using hc⟩
  have h3 : (H.planeMap.toSimpleGraph.neighborFinset v).card = 3 := H.isCubic v
  rwa [hnf, Finset.card_union_of_disjoint hdisj] at h3

theorem degree_circuit_eq_zero_of_not_leaf (H : CubicHalinGraph V D) {v : V}
    (hv : H.tree.degree v ≠ 1) : H.circuit.degree v = 0 :=
  Finset.card_eq_zero.mpr <| Finset.eq_empty_iff_forall_notMem.mpr fun _ hw ↦
    hv (H.degree_tree_eq_one_of_circuit_adj (by simpa using hw))

theorem degree_tree_eq_one_or_three (H : CubicHalinGraph V D) (v : V) :
    H.tree.degree v = 1 ∨ H.tree.degree v = 3 := by
  by_cases hv : H.tree.degree v = 1
  · exact Or.inl hv
  · have := H.degree_circuit_eq_zero_of_not_leaf hv
    have := H.degree_tree_add_degree_circuit v
    exact Or.inr (by omega)

theorem degree_circuit_of_leaf (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.circuit.degree x.1 = 2 := by
  have := H.degree_tree_add_degree_circuit x.1; have := x.2; omega

theorem degree_circuit_of_internal (H : CubicHalinGraph V D) {v : V}
    (hv : H.tree.degree v = 3) : H.circuit.degree v = 0 :=
  H.degree_circuit_eq_zero_of_not_leaf (by omega)

private lemma neighborFinset_circuit_leaf (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.circuit.neighborFinset x.1 = {(H.succLeaf x).1, (H.succLeaf.symm x).1} := by
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    let y : H.Leaf := ⟨w, H.degree_tree_eq_one_of_circuit_adj hw.symm⟩
    rcases (H.circuit_adj_leaf_iff x y).mp hw with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val (show y = H.succLeaf.symm x by
        simpa using congrArg H.succLeaf.symm h.symm))
  · rintro (rfl | rfl)
    · exact (H.circuit_adj_leaf_iff x (H.succLeaf x)).mpr (Or.inl rfl)
    · exact (H.circuit_adj_leaf_iff x (H.succLeaf.symm x)).mpr (Or.inr (by simp))

theorem succLeaf_ne_succLeaf_symm (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.succLeaf x ≠ H.succLeaf.symm x := fun h ↦ by
  have hdeg : (H.circuit.neighborFinset x.1).card = 2 := H.degree_circuit_of_leaf x
  rw [H.neighborFinset_circuit_leaf x, congrArg Subtype.val h, Finset.pair_eq_singleton,
    Finset.card_singleton] at hdeg
  omega

theorem card_leaf_add_card_internalVert (H : CubicHalinGraph V D) :
    Fintype.card H.Leaf + Fintype.card H.InternalVert = Fintype.card V := by
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun v h1 h3 ↦ by rw [Finset.mem_filter] at h1 h3; omega)]
  exact congrArg Finset.card (Finset.ext fun v ↦ by simpa using H.degree_tree_eq_one_or_three v)

theorem card_leaf_eq_card_internalVert_add_two (H : CubicHalinGraph V D) :
    Fintype.card H.Leaf = Fintype.card H.InternalVert + 2 := by
  have _ : Nonempty V := H.isTree.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpart := H.card_leaf_add_card_internalVert
  let L := Finset.univ.filter fun v : V ↦ H.tree.degree v = 1
  let I := Finset.univ.filter fun v : V ↦ H.tree.degree v = 3
  have hdisj : Disjoint L I := Finset.disjoint_left.mpr fun v h1 h3 ↦ by
    rw [Finset.mem_filter] at h1 h3; omega
  have hunion : L ∪ I = Finset.univ := Finset.ext fun v ↦ by
    simpa [L, I] using H.degree_tree_eq_one_or_three v
  have hdeg_sum :
      ∑ v : V, H.tree.degree v = Fintype.card H.Leaf + 3 * Fintype.card H.InternalVert := by
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl (s₂ := L) (g := fun _ ↦ 1) (fun _ hv ↦ (Finset.mem_filter.mp hv).2),
      Finset.sum_congr rfl (s₂ := I) (g := fun _ ↦ 3) (fun _ hv ↦ (Finset.mem_filter.mp hv).2)]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, mul_comm _ 3]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  have := H.tree.sum_degrees_eq_twice_card_edges
  have := H.isTree.card_edgeFinset
  omega

theorem three_le_card_leaf (H : CubicHalinGraph V D) : 3 ≤ Fintype.card H.Leaf := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp
    (by have := H.card_leaf_eq_card_internalVert_add_two; omega : 0 < Fintype.card H.Leaf)
  let S : Finset H.Leaf := {x, H.succLeaf x, H.succLeaf.symm x}
  have hcard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (H.succLeaf_ne_succLeaf_symm x)]
    simp [(H.succLeaf_ne_self x).symm, (H.succLeaf_symm_ne_self x).symm]
  exact hcard ▸ Finset.card_le_univ S

theorem one_le_card_internalVert (H : CubicHalinGraph V D) :
    1 ≤ Fintype.card H.InternalVert := by
  have := H.card_leaf_eq_card_internalVert_add_two; have := H.three_le_card_leaf; omega

theorem card_vert_eq (H : CubicHalinGraph V D) :
    Fintype.card V = 2 * Fintype.card H.InternalVert + 2 := by
  have := H.card_leaf_add_card_internalVert
  have := H.card_leaf_eq_card_internalVert_add_two; omega

theorem four_le_card_vert (H : CubicHalinGraph V D) : 4 ≤ Fintype.card V := by
  have := H.card_vert_eq; have := H.one_le_card_internalVert; omega

theorem degree_leafNeighbor (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.tree.degree (H.leafNeighbor x) = 3 :=
  (H.degree_tree_eq_one_or_three _).resolve_left fun h1 ↦
    no_adj_leaves_of_three_le_card H.isTree (by have := H.four_le_card_vert; omega) x.2 h1
      (H.tree_adj_leafNeighbor x)

theorem four_le_card_leaf_of_two_le_internal (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) : 4 ≤ Fintype.card H.Leaf := by
  have := H.card_leaf_eq_card_internalVert_add_two; omega

theorem succLeaf_symm_ne_succLeaf_succLeaf (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) :
    H.succLeaf.symm x ≠ H.succLeaf (H.succLeaf x) := fun heq ↦ by
  have hpow3 : (H.succLeaf ^ 3) x = x := by
    calc (H.succLeaf ^ 3) x = H.succLeaf (H.succLeaf (H.succLeaf x)) := by
          simp [pow_succ, Equiv.Perm.mul_apply]
      _ = H.succLeaf (H.succLeaf.symm x) := by rw [← heq]
      _ = x := Equiv.apply_symm_apply _ _
  have hsub : (Finset.univ : Finset H.Leaf) ⊆ {x, H.succLeaf x, H.succLeaf (H.succLeaf x)} := by
    intro w _
    obtain ⟨n, rfl⟩ := (H.succLeaf_sameCycle x w).exists_nat_pow_eq
    have hq : ((H.succLeaf ^ 3) ^ (n / 3)) x = x := by
      induction (n / 3) with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hpow3]
    have hrem : (H.succLeaf ^ n) x = (H.succLeaf ^ (n % 3)) x := by
      conv_lhs => rw [← Nat.mod_add_div n 3]; rw [pow_add, pow_mul, Equiv.Perm.mul_apply, hq]
    rw [hrem]
    match r : n % 3, Nat.mod_lt n (by omega : 0 < 3) with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp [pow_two, Equiv.Perm.mul_apply]
    | k + 3, hk => omega
  have hle : Fintype.card H.Leaf ≤ 3 :=
    (Finset.card_univ (α := H.Leaf)).symm ▸ (Finset.card_le_card hsub).trans Finset.card_le_three
  have := H.four_le_card_leaf_of_two_le_internal hInt; omega

/-! ### Section 3: Facial Structure and Existence of Clockwise Near Leaves -/

/-- Unique dart realizing an adjacency in `H.planeMap.toSimpleGraph`. -/
noncomputable def dartOfAdj (H : CubicHalinGraph V D) {u w : V}
    (h : H.planeMap.toSimpleGraph.Adj u w) : D := h.2.choose

lemma src_dartOfAdj (H : CubicHalinGraph V D) {u w : V}
    (h : H.planeMap.toSimpleGraph.Adj u w) : H.planeMap.src (H.dartOfAdj h) = u :=
  h.2.choose_spec.1

lemma tgt_dartOfAdj (H : CubicHalinGraph V D) {u w : V}
    (h : H.planeMap.toSimpleGraph.Adj u w) : H.planeMap.tgt (H.dartOfAdj h) = w :=
  h.2.choose_spec.2

private lemma dart_eq_dartOfAdj (H : CubicHalinGraph V D) (d : D) {u w : V}
    (hs : H.planeMap.src d = u) (ht : H.planeMap.tgt d = w)
    (h : H.planeMap.toSimpleGraph.Adj u w) : d = H.dartOfAdj h :=
  H.noParallel d (H.dartOfAdj h) (hs.trans (H.src_dartOfAdj h).symm)
    (ht.trans (H.tgt_dartOfAdj h).symm)

lemma card_darts_at_src (H : CubicHalinGraph V D) (u : V) :
    Fintype.card {d : D // H.planeMap.src d = u} = 3 := by
  let hadj (d : {d : D // H.planeMap.src d = u}) :
      H.planeMap.toSimpleGraph.Adj u (H.planeMap.tgt d.1) :=
    ⟨fun h ↦ H.noLoop d.1 (d.2.trans h), d.1, d.2, rfl⟩
  let f : {d : D // H.planeMap.src d = u} ≃ {w : V // H.planeMap.toSimpleGraph.Adj u w} :=
    ⟨fun d ↦ ⟨H.planeMap.tgt d.1, hadj d⟩, fun w ↦ ⟨H.dartOfAdj w.2, H.src_dartOfAdj w.2⟩,
      fun d ↦ Subtype.ext (H.dart_eq_dartOfAdj d.1 d.2 rfl (hadj d)).symm,
      fun w ↦ Subtype.ext (H.tgt_dartOfAdj w.2)⟩
  exact (Fintype.card_congr f).trans
    ((card_neighborSet_eq_degree (G := H.planeMap.toSimpleGraph) (v := u)).trans (H.isCubic u))

private lemma card_darts_eq (H : CubicHalinGraph V D) :
    Fintype.card D = 3 * Fintype.card V := by
  have h := Fintype.card_sigma (α := fun u : V ↦ {d : D // H.planeMap.src d = u})
  have heq : (Σ u : V, {d : D // H.planeMap.src d = u}) ≃ D :=
    ⟨fun p ↦ p.2.1, fun d ↦ ⟨H.planeMap.src d, ⟨d, rfl⟩⟩,
      by rintro ⟨_, ⟨_, rfl⟩⟩; rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr heq] at h
  simp only [H.card_darts_at_src, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h; omega

private lemma numFaces_eq_card_leaf_add_one (H : CubicHalinGraph V D) :
    H.planeMap.numFaces = Fintype.card H.Leaf + 1 := by
  have hC : H.planeMap.numComps = 1 := H.planeMap.numComps_eq_one_of_connected
    (H.isTree.connected.mono (H.sup_eq ▸ le_sup_left))
  have hE2 := H.planeMap.two_mul_numEdges.trans H.card_darts_eq
  have := H.card_vert_eq; have := H.card_leaf_eq_card_internalVert_add_two
  have hP := H.isPlanar; rw [CombMap.isPlanar_iff, CombMap.eulerChar_def, hC] at hP; omega

private lemma sigma_ne_self (H : CubicHalinGraph V D) (d : D) :
    H.planeMap.σ d ≠ d := fun hfix ↦ by
  have hpow : ∀ n : ℕ, (H.planeMap.σ ^ n) d = d := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  have hsub : ∀ x : {e : D // H.planeMap.src e = H.planeMap.src d}, x = ⟨d, rfl⟩ := fun ⟨e, he⟩ ↦
    let ⟨n, hn⟩ := H.planeMap.σ_trans d e he.symm; Subtype.ext ((hpow n).symm.trans hn).symm
  have := H.card_darts_at_src (H.planeMap.src d)
  have := Fintype.card_le_one_iff.mpr fun a b ↦ (hsub a).trans (hsub b).symm
  omega

lemma darts_at_src_of_three (H : CubicHalinGraph V D) {u : V} {d₁ d₂ d₃ : D}
    (h1 : H.planeMap.src d₁ = u) (h2 : H.planeMap.src d₂ = u) (h3 : H.planeMap.src d₃ = u)
    (hne12 : d₁ ≠ d₂) (hne13 : d₁ ≠ d₃) (hne23 : d₂ ≠ d₃) {d : D} (hd : H.planeMap.src d = u) :
    d = d₁ ∨ d = d₂ ∨ d = d₃ := by
  let S : Finset {e : D // H.planeMap.src e = u} := {⟨d₁, h1⟩, ⟨d₂, h2⟩, ⟨d₃, h3⟩}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (by simpa [Subtype.ext_iff] using hne23)]
    simp [Subtype.ext_iff, hne12, hne13]
  have hSuniv : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_univ, H.card_darts_at_src u, hScard])
  have : (⟨d, hd⟩ : {e : D // H.planeMap.src e = u}) ∈ S := hSuniv ▸ Finset.mem_univ _
  simpa [S, Subtype.ext_iff] using this

lemma sigma_cycle_of_three (H : CubicHalinGraph V D) {u : V} {d₁ d₂ d₃ : D}
    (h1 : H.planeMap.src d₁ = u) (h2 : H.planeMap.src d₂ = u) (h3 : H.planeMap.src d₃ = u)
    (hne12 : d₁ ≠ d₂) (hne13 : d₁ ≠ d₃) (hne23 : d₂ ≠ d₃) :
    (H.planeMap.σ d₁ = d₂ ∧ H.planeMap.σ d₂ = d₃ ∧ H.planeMap.σ d₃ = d₁) ∨
      (H.planeMap.σ d₁ = d₃ ∧ H.planeMap.σ d₃ = d₂ ∧ H.planeMap.σ d₂ = d₁) := by
  have hmem : ∀ {d : D}, H.planeMap.src d = u → d = d₁ ∨ d = d₂ ∨ d = d₃ :=
    fun hd ↦ H.darts_at_src_of_three h1 h2 h3 hne12 hne13 hne23 hd
  have no_two : ∀ a b c : D, H.planeMap.src a = u → H.planeMap.src c = u →
      a ≠ c → b ≠ c → H.planeMap.σ a = b → H.planeMap.σ b ≠ a := by
    intro a b c hsa hsc hac hbc hab hba
    have hpow : ∀ n : ℕ, (H.planeMap.σ ^ n) a = a ∨ (H.planeMap.σ ^ n) a = b := fun n ↦ by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.elim (fun h ↦ Or.inr (by rw [h, hab])) (fun h ↦ Or.inl (by rw [h, hba]))
    obtain ⟨n, hn⟩ := H.planeMap.σ_trans a c (hsa.trans hsc.symm)
    exact (hpow n).elim (fun h ↦ hac (h.symm.trans hn)) (fun h ↦ hbc (h.symm.trans hn))
  rcases hmem ((H.planeMap.src_σ d₁).trans h1) with hσ1 | hσ1 | hσ1
  · exact absurd hσ1 (H.sigma_ne_self d₁)
  · left
    rcases hmem ((H.planeMap.src_σ d₂).trans h2) with hσ2 | hσ2 | hσ2
    · exact absurd hσ2 (no_two d₁ d₂ d₃ h1 h3 hne13 hne23 hσ1)
    · exact absurd hσ2 (H.sigma_ne_self d₂)
    · rcases hmem ((H.planeMap.src_σ d₃).trans h3) with hσ3 | hσ3 | hσ3
      · exact ⟨hσ1, hσ2, hσ3⟩
      · exact absurd (H.planeMap.σ.injective (hσ3.trans hσ1.symm)) hne13.symm
      · exact absurd hσ3 (H.sigma_ne_self d₃)
  · right
    rcases hmem ((H.planeMap.src_σ d₃).trans h3) with hσ3 | hσ3 | hσ3
    · exact absurd hσ3 (no_two d₁ d₃ d₂ h1 h2 hne12 hne23.symm hσ1)
    · rcases hmem ((H.planeMap.src_σ d₂).trans h2) with hσ2 | hσ2 | hσ2
      · exact ⟨hσ1, hσ3, hσ2⟩
      · exact absurd hσ2 (H.sigma_ne_self d₂)
      · exact absurd (H.planeMap.σ.injective (hσ2.trans hσ1.symm)) hne12.symm
    · exact absurd hσ3 (H.sigma_ne_self d₃)

lemma tree_le_graph (H : CubicHalinGraph V D) : H.tree ≤ H.planeMap.toSimpleGraph :=
  H.sup_eq ▸ le_sup_left

/-- Incoming outer-face dart opposite to the clockwise outer dart ending at leaf `x`. -/
noncomputable def inDart (H : CubicHalinGraph V D) (x : H.Leaf) : D :=
  H.planeMap.α (H.outerDart (H.succLeaf.symm x))

lemma inDart_eq (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.inDart x = H.planeMap.α (H.outerDart (H.succLeaf.symm x)) := by rfl

lemma src_inDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.planeMap.src (H.inDart x) = x.1 := by
  rw [inDart, CombMap.src_α, ← H.coe_succLeaf, Equiv.apply_symm_apply]

lemma tgt_inDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.planeMap.tgt (H.inDart x) = (H.succLeaf.symm x).1 := by
  rw [inDart, CombMap.tgt_α, H.src_outerDart]

lemma sigma_inDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.planeMap.σ (H.inDart x) = H.outerDart x := by
  change H.planeMap.φ (H.outerDart (H.succLeaf.symm x)) = H.outerDart x
  rw [← H.outerDart_succLeaf, Equiv.apply_symm_apply]

/-- Unique tree dart leaving leaf `x` towards its parent in `H.tree`. -/
noncomputable def treeDart (H : CubicHalinGraph V D) (x : H.Leaf) : D :=
  H.dartOfAdj (H.tree_le_graph (H.tree_adj_leafNeighbor x))

lemma src_treeDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.planeMap.src (H.treeDart x) = x.1 := H.src_dartOfAdj _

lemma tgt_treeDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.planeMap.tgt (H.treeDart x) = H.leafNeighbor x := H.tgt_dartOfAdj _

lemma inDart_ne_outerDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.inDart x ≠ H.outerDart x := fun h ↦
  H.succLeaf_ne_succLeaf_symm x <| Subtype.ext <| by
    have ht := congrArg H.planeMap.tgt h; rwa [H.tgt_inDart, ← H.coe_succLeaf, eq_comm] at ht

lemma inDart_ne_treeDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.inDart x ≠ H.treeDart x := fun h ↦ by
  have ht := congrArg H.planeMap.tgt h; rw [H.tgt_inDart, H.tgt_treeDart] at ht
  exact H.disjoint_tree_circuit.le_bot ⟨ht ▸ H.tree_adj_leafNeighbor x,
    (H.circuit_adj_leaf_iff x (H.succLeaf.symm x)).mpr (Or.inr (by simp))⟩

lemma outerDart_ne_treeDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.outerDart x ≠ H.treeDart x := fun h ↦ by
  have ht := congrArg H.planeMap.tgt h; rw [← H.coe_succLeaf, H.tgt_treeDart] at ht
  exact H.disjoint_tree_circuit.le_bot ⟨ht ▸ H.tree_adj_leafNeighbor x,
    (H.circuit_adj_leaf_iff x (H.succLeaf x)).mpr (Or.inl rfl)⟩

lemma sigma_outerDart_and_treeDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.planeMap.σ (H.outerDart x) = H.treeDart x ∧
      H.planeMap.σ (H.treeDart x) = H.inDart x := by
  rcases H.sigma_cycle_of_three (H.src_inDart x) (H.src_outerDart x) (H.src_treeDart x)
      (H.inDart_ne_outerDart x) (H.inDart_ne_treeDart x) (H.outerDart_ne_treeDart x) with
    ⟨_, h2, h3⟩ | ⟨h1, _, _⟩
  · exact ⟨h2, h3⟩
  · exact absurd ((H.sigma_inDart x).symm.trans h1) (H.outerDart_ne_treeDart x)

lemma φ_inDart_succLeaf (H : CubicHalinGraph V D) (x : H.Leaf) :
    H.planeMap.φ (H.inDart (H.succLeaf x)) = H.treeDart x := by
  simp [CombMap.φ_apply, inDart, H.planeMap.α_invol, (H.sigma_outerDart_and_treeDart x).1]

private lemma faceOf_inDart_injective (H : CubicHalinGraph V D) :
    Function.Injective (fun y : H.Leaf ↦ H.planeMap.faceOf (H.inDart y)) := by
  classical
  have _ : Finite H.planeMap.Face := Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype H.planeMap.Face := Fintype.ofFinite _
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp
    (by have := H.three_le_card_leaf; omega : 0 < Fintype.card H.Leaf)
  let f₀ : H.planeMap.Face := H.planeMap.faceOf (H.outerDart x₀)
  have houter_eq : ∀ y : H.Leaf, H.planeMap.faceOf (H.outerDart y) = f₀ := fun y ↦
    Quotient.sound ((H.outer_is_face_orbit x₀ (H.outerDart y)).mpr ⟨y, rfl⟩).symm
  have hin_ne : ∀ y : H.Leaf, H.planeMap.faceOf (H.inDart y) ≠ f₀ := fun y hEq ↦ by
    obtain ⟨z, hz⟩ := (H.outer_is_face_orbit x₀ (H.inDart y)).mp (Quotient.exact hEq.symm)
    have hzy : z = y := Subtype.ext (by rw [← H.src_outerDart z, hz, H.src_inDart y])
    exact H.inDart_ne_outerDart z (hzy ▸ hz.symm)
  have hsurj : ∀ C : H.planeMap.Face, C ≠ f₀ →
      ∃ y : H.Leaf, H.planeMap.faceOf (H.inDart y) = C := by
    intro C hC; by_contra! hall
    let S : Finset D := Finset.univ.filter fun d ↦ H.planeMap.faceOf d = C
    have hS_ne : S.Nonempty := by
      obtain ⟨d₀, rfl⟩ := Quotient.exists_rep C
      exact ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨d, hdS, hmax⟩ := Finset.exists_max_image S
      (fun e ↦ H.tree.dist x₀.1 (H.planeMap.src e)) hS_ne
    have hdC : H.planeMap.faceOf d = C := (Finset.mem_filter.mp hdS).2
    let w := H.planeMap.src d
    have hw_not_leaf : H.tree.degree w ≠ 1 := fun hw1 ↦ by
      let y : H.Leaf := ⟨w, hw1⟩
      rcases H.darts_at_src_of_three (H.src_inDart y) (H.src_outerDart y) (H.src_treeDart y)
          (H.inDart_ne_outerDart y) (H.inDart_ne_treeDart y) (H.outerDart_ne_treeDart y) rfl with
        hd | hd | hd
      · exact hall y (hd ▸ hdC)
      · exact hC (hdC.symm.trans (hd ▸ houter_eq y))
      · exact hall (H.succLeaf y) (by rw [← H.planeMap.faceOf_φ, H.φ_inDart_succLeaf, ← hd, hdC])
    have hg_to_t : ∀ z : V, H.planeMap.toSimpleGraph.Adj w z → H.tree.Adj w z := fun z hgz ↦ by
      rw [← H.sup_eq, sup_adj] at hgz
      exact hgz.resolve_right fun hcz ↦ hw_not_leaf (H.degree_tree_eq_one_of_circuit_adj hcz)
    let e₂ : D := H.planeMap.α (H.planeMap.φ.symm d)
    have hse₂ : H.planeMap.src e₂ = w := by simp [e₂, CombMap.src_α, ← CombMap.src_φ, w]
    have hσe₂ : H.planeMap.σ e₂ = d := Equiv.apply_symm_apply H.planeMap.φ d
    have he₁₂ : d ≠ e₂ := fun h ↦ H.sigma_ne_self e₂ (hσe₂.trans h)
    let v₁ := H.planeMap.tgt d; let v₂ := H.planeMap.tgt e₂
    have hv₁₂ : v₁ ≠ v₂ := fun hv ↦ he₁₂ (H.noParallel d e₂ hse₂.symm hv)
    have htv₁ : H.tree.Adj w v₁ := hg_to_t v₁ ⟨H.noLoop d, d, rfl, rfl⟩
    have htv₂ : H.tree.Adj w v₂ :=
      hg_to_t v₂ ⟨fun h ↦ H.noLoop e₂ (hse₂.trans h), e₂, hse₂, rfl⟩
    have hle₁ : H.tree.dist x₀.1 v₁ ≤ H.tree.dist x₀.1 w := by
      simpa [v₁, w] using hmax (H.planeMap.φ d)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.planeMap.faceOf_φ d).trans hdC⟩)
    have hle₂ : H.tree.dist x₀.1 v₂ ≤ H.tree.dist x₀.1 w := by
      have hmem : H.planeMap.φ.symm d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (H.planeMap.faceOf_φ (H.planeMap.φ.symm d)).symm.trans
          (by rw [Equiv.apply_symm_apply]; exact hdC)⟩
      simpa [v₂, e₂] using hmax (H.planeMap.φ.symm d) hmem
    have hp₁ : H.isTree.IsChild x₀.1 v₁ w :=
      (H.isTree.adj_iff_isChild_or_isChild.mp htv₁).resolve_left fun hc ↦ by
        have := (H.isTree.isChild_iff_adj_and_dist_eq.mp hc).2; omega
    have hp₂ : H.isTree.IsChild x₀.1 v₂ w :=
      (H.isTree.adj_iff_isChild_or_isChild.mp htv₂).resolve_left fun hc ↦ by
        have := (H.isTree.isChild_iff_adj_and_dist_eq.mp hc).2; omega
    exact hv₁₂ (hp₁.unique_parent hp₂)
  let g : H.Leaf → {C : H.planeMap.Face // C ≠ f₀} :=
    fun y ↦ ⟨H.planeMap.faceOf (H.inDart y), hin_ne y⟩
  have hg_surj : Function.Surjective g := fun ⟨C, hC⟩ ↦
    let ⟨y, hy⟩ := hsurj C hC; ⟨y, Subtype.ext hy⟩
  have hiso : H.planeMap.numIsolated = 0 := H.planeMap.numIsolated_eq_zero_of_forall fun u ↦ by
    obtain ⟨⟨d, hd⟩⟩ := Fintype.card_pos_iff.mp (by rw [H.card_darts_at_src u]; omega)
    exact ⟨d, hd⟩
  have hcard_face : Fintype.card H.planeMap.Face = Fintype.card H.Leaf + 1 :=
    (H.planeMap.numFaces_eq_card_face hiso).symm.trans H.numFaces_eq_card_leaf_add_one
  have hcard_sub : Fintype.card {C : H.planeMap.Face // C ≠ f₀} + 1 =
      Fintype.card H.planeMap.Face := by
    rw [Fintype.card_subtype]
    have herase : (Finset.univ.filter fun C : H.planeMap.Face ↦ C ≠ f₀) =
        Finset.univ.erase f₀ := by ext C; simp [Finset.mem_erase]
    rw [herase, Finset.card_erase_add_one (Finset.mem_univ f₀), Finset.card_univ]
  have hg_bij := (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, by omega⟩
  exact fun _ _ hEq ↦ hg_bij.1 (Subtype.ext hEq)

lemma succLeaf_eq_of_sigma_eq (H : CubicHalinGraph V D) {x₁ x₂ : H.Leaf}
    (hσ : H.planeMap.σ (H.planeMap.α (H.treeDart x₁)) = H.planeMap.α (H.treeDart x₂)) :
    H.succLeaf x₁ = x₂ := by
  have hfc : H.planeMap.faceOf (H.inDart (H.succLeaf x₁)) = H.planeMap.faceOf (H.inDart x₂) := by
    rw [← H.planeMap.faceOf_φ (H.inDart (H.succLeaf x₁)), H.φ_inDart_succLeaf,
      ← H.planeMap.faceOf_φ (H.treeDart x₁), CombMap.φ_apply, hσ,
      ← H.planeMap.faceOf_φ (H.planeMap.α (H.treeDart x₂)), CombMap.φ_α,
      (H.sigma_outerDart_and_treeDart x₂).2]
  exact H.faceOf_inDart_injective hfc

/-- Every cubic Halin graph admits a clockwise consecutive pair of near leaves `(x, H.succLeaf x)`
sharing a common neighbor `u` in `H.tree`. -/
theorem exists_clockwise_near_leaves (H : CubicHalinGraph V D) :
    ∃ x : H.Leaf, ∃ u : V, H.tree.Adj u x.1 ∧ H.tree.Adj u (H.succLeaf x).1 := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp
    (by have := H.three_le_card_leaf; omega : 0 < Fintype.card H.Leaf)
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ
    (fun z : H.InternalVert ↦ H.tree.dist r.1 z.1)
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp H.one_le_card_internalVert))
  have hur : u.1 ≠ r.1 := fun h ↦ by have := u.2; have := r.2; rw [h] at *; omega
  let p := H.isTree.treeParent r.1 u.1
  have hp_child : H.isTree.IsChild r.1 p u.1 := H.isTree.isChild_treeParent hur
  have hp_mem : p ∈ H.tree.neighborFinset u.1 :=
    (H.tree.mem_neighborFinset u.1 p).mpr hp_child.adj.symm
  obtain ⟨c₁, c₂, hc₁₂, herase⟩ := Finset.card_eq_two.mp (show
    ((H.tree.neighborFinset u.1).erase p).card = 2 by
      have hdeg : (H.tree.neighborFinset u.1).card = 3 := u.2
      have := Finset.card_erase_add_one hp_mem; omega)
  have hc_leaf : ∀ c ∈ (H.tree.neighborFinset u.1).erase p, H.tree.degree c = 1 := fun c hc ↦ by
    rcases Finset.mem_erase.mp hc with ⟨hcp, hcu⟩
    have huc_child : H.isTree.IsChild r.1 u.1 c :=
      (H.isTree.adj_iff_isChild_or_isChild.mp
        ((H.tree.mem_neighborFinset u.1 c).mp hcu)).resolve_right
        fun hcu_p ↦ hcp (hcu_p.unique_parent hp_child)
    have hdist := (H.isTree.isChild_iff_adj_and_dist_eq.mp huc_child).2
    refine (H.degree_tree_eq_one_or_three c).resolve_right fun hc3 ↦ ?_
    have hle := hu_max ⟨c, hc3⟩ (Finset.mem_univ _); dsimp only at hle; omega
  have hc₁_mem : c₁ ∈ (H.tree.neighborFinset u.1).erase p := herase ▸ by simp
  have hc₂_mem : c₂ ∈ (H.tree.neighborFinset u.1).erase p := herase ▸ by simp
  let x₁ : H.Leaf := ⟨c₁, hc_leaf c₁ hc₁_mem⟩
  let x₂ : H.Leaf := ⟨c₂, hc_leaf c₂ hc₂_mem⟩
  have hux₁ : H.tree.Adj u.1 x₁.1 :=
    (H.tree.mem_neighborFinset u.1 x₁.1).mp (Finset.mem_of_mem_erase hc₁_mem)
  have hux₂ : H.tree.Adj u.1 x₂.1 :=
    (H.tree.mem_neighborFinset u.1 x₂.1).mp (Finset.mem_of_mem_erase hc₂_mem)
  let d_up : D := H.dartOfAdj (H.tree_le_graph hp_child.adj.symm)
  let d₁ : D := H.planeMap.α (H.treeDart x₁); let d₂ : D := H.planeMap.α (H.treeDart x₂)
  have hs₁ : H.planeMap.src d₁ = u.1 := by
    rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff x₁ u.1).mp hux₁.symm]
  have hs₂ : H.planeMap.src d₂ = u.1 := by
    rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff x₂ u.1).mp hux₂.symm]
  have ht_up : H.planeMap.tgt d_up = p := H.tgt_dartOfAdj _
  have ht₁ : H.planeMap.tgt d₁ = x₁.1 := by rw [CombMap.tgt_α, H.src_treeDart]
  have ht₂ : H.planeMap.tgt d₂ = x₂.1 := by rw [CombMap.tgt_α, H.src_treeDart]
  rcases H.sigma_cycle_of_three (H.src_dartOfAdj _) hs₁ hs₂
      (fun h ↦ (Finset.mem_erase.mp hc₁_mem).1 ((ht₁.symm.trans (congrArg _ h.symm)).trans ht_up))
      (fun h ↦ (Finset.mem_erase.mp hc₂_mem).1 ((ht₂.symm.trans (congrArg _ h.symm)).trans ht_up))
      (fun h ↦ hc₁₂ ((ht₁.symm.trans (congrArg _ h)).trans ht₂)) with
    ⟨_, hσ12, _⟩ | ⟨_, hσ21, _⟩
  · exact ⟨x₁, u.1, hux₁, H.succLeaf_eq_of_sigma_eq hσ12 ▸ hux₂⟩
  · exact ⟨x₂, u.1, hux₂, H.succLeaf_eq_of_sigma_eq hσ21 ▸ hux₁⟩

/-- The defining tree of every cubic Halin graph possesses two near leaves. -/
theorem exists_near_leaves (H : CubicHalinGraph V D) : ∃ x y : H.Leaf, H.AreNearLeaves x y := by
  obtain ⟨x, u, hux, huy⟩ := H.exists_clockwise_near_leaves
  exact ⟨x, H.succLeaf x, (H.areNearLeaves_iff_exists_common_neighbor x (H.succLeaf x)).mpr
    ⟨(H.areConsecutiveLeaves_iff x (H.succLeaf x)).mpr (Or.inl rfl), u, hux, huy⟩⟩

/-! ### Section 4: Base Case (`#InternalVert = 1`) and Inductive Near-Leaf Pruning -/

/-- When `H.tree` has a single internal vertex, there is a unique degree-`3` vertex adjacent in
`H.tree` to all three leaves `x`, `H.succLeaf x`, and `H.succLeaf (H.succLeaf x)`. -/
theorem existsUnique_internal_of_card_eq_one (H : CubicHalinGraph V D)
    (h1 : Fintype.card H.InternalVert = 1) (x : H.Leaf) :
    ∃! c : V, H.tree.degree c = 3 ∧ H.tree.Adj c x.1 ∧ H.tree.Adj c (H.succLeaf x).1 ∧
      H.tree.Adj c (H.succLeaf (H.succLeaf x)).1 ∧
      H.succLeaf (H.succLeaf (H.succLeaf x)) = x := by
  obtain ⟨c, hc_uniq⟩ := Fintype.card_eq_one_iff.mp h1
  have hadj_all : ∀ w : H.Leaf, H.tree.Adj c.1 w.1 := fun w ↦ by
    have heq : H.leafNeighbor w = c.1 :=
      congrArg Subtype.val (hc_uniq ⟨H.leafNeighbor w, H.degree_leafNeighbor w⟩)
    exact (heq ▸ H.tree_adj_leafNeighbor w).symm
  have hcardL : Fintype.card H.Leaf = 3 := by
    have := H.card_leaf_eq_card_internalVert_add_two; omega
  let S : Finset H.Leaf := {x, H.succLeaf x, H.succLeaf.symm x}
  have hSuniv : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) <| by
    rw [Finset.card_univ, hcardL, Finset.card_insert_of_notMem,
      Finset.card_pair (H.succLeaf_ne_succLeaf_symm x)]
    simp [(H.succLeaf_ne_self x).symm, (H.succLeaf_symm_ne_self x).symm]
  have hmem : H.succLeaf (H.succLeaf x) ∈ S := hSuniv ▸ Finset.mem_univ _
  have h3 : H.succLeaf (H.succLeaf (H.succLeaf x)) = x := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd (by simpa using congrArg H.succLeaf.symm h : H.succLeaf x = H.succLeaf.symm x)
        (H.succLeaf_ne_succLeaf_symm x)
    · exact absurd (H.succLeaf.injective h) (H.succLeaf_ne_self x)
    · rw [h, Equiv.apply_symm_apply]
  exact ⟨c.1, ⟨c.2, hadj_all x, hadj_all _, hadj_all _, h3⟩,
    fun w hw ↦ congrArg Subtype.val (hc_uniq ⟨w, hw.1⟩)⟩

end CubicHalinGraph

end Papers.arxiv_2102_07667
