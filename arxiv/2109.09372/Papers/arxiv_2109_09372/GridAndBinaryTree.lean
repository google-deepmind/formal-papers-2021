module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.BoxProdGeodesic

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Geodesic Transversals of Square Grids and Complete Binary Trees

Formalization of Propositions 3.1 and 3.2 from Section 3 (*Mesh of trees*) of:

* Paul Manuel, Boštjan Brešar, and Sandi Klavžar,
  *The geodesic transversal problem on some networks*,
  `arXiv:2109.09372v2` (`https://arxiv.org/abs/2109.09372`),
  dedicated to the public domain under `CC0 1.0 Universal`
  (`https://creativecommons.org/publicdomain/zero/1.0/`).

Specifically, this module covers lines 146–184 of
`geodesic_transversal_problem_on_networks.tex`:

1. **Rectangular and square grids (Proposition 3.1)**:
   for `2 ≤ r` and `2 ≤ s`, the two top corner vertices `{(0, 0), (0, s - 1)}` form a geodesic
   transversal of `pathGraph r □ pathGraph s`, whereas no single vertex hits all four boundary-walk
   maximal geodesics between opposite corners, giving
   `(pathGraph r □ pathGraph s).geodesicTransversalNum = 2` and
   `(Combinatorics.Grid.rectGridGraph r s).geodesicTransversalNum = 2` (`tgt_2d_grid`), together
   with the `(1, 2)` dimension-sharpness witness (`tgt_2d_grid_one_two_sharpness`) and the $2 \times
   2$ packing-gap witness (`rectGridGraph_two_two_witness`).
2. **Complete binary trees (Proposition 3.2)**:
   for `1 ≤ r`, the `2 ^ (r - 1)` depth-`(r - 1)` support vertices form a geodesic transversal of
   `perfectBinaryTree r`, matched by `2 ^ (r - 1)` pairwise vertex-disjoint length-`2` cherry
   geodesics, giving `(perfectBinaryTree r).geodesicPackingNum = 2 ^ (r - 1)` and
   `(perfectBinaryTree r).geodesicTransversalNum = 2 ^ (r - 1)` (`tgt_cbt`), along with the height
   `0` base case (`tgt_cbt_zero`) and height `2` witness (`perfectBinaryTree_two_witness`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2109_09372`:

* `isGeodesicTransversal_boxProd_pathGraph_topCorners`,
  `geodesicTransversalNum_boxProd_pathGraph`, `geodesicTransversalNum_rectGridGraph`,
  `tgt_2d_grid`, `tgt_2d_grid_one_two_sharpness`, `rectGridGraph_two_two_witness`.
* `isGeodesicTransversal_perfectBinaryTree_supportVerts`,
  `geodesicPackingNum_perfectBinaryTree`, `tgt_cbt`, `tgt_cbt_zero`,
  `perfectBinaryTree_two_witness`.

## Source correspondence

Corresponds to `geodesic_transversal_problem_on_networks.tex`
(Section 3, lines 146–184; all symbols in `Papers.arxiv_2109_09372`):

* Proposition 3.1 (lines 152–162): `isGeodesicTransversal_boxProd_pathGraph_topCorners`,
  `geodesicTransversalNum_boxProd_pathGraph`, `geodesicTransversalNum_rectGridGraph`,
  `tgt_2d_grid`, `tgt_2d_grid_one_two_sharpness`, `rectGridGraph_two_two_witness`.
* Proposition 3.2 (lines 172–182): `isGeodesicTransversal_perfectBinaryTree_supportVerts`,
  `geodesicPackingNum_perfectBinaryTree`, `tgt_cbt`, `tgt_cbt_zero`,
  `perfectBinaryTree_two_witness`.
-/

namespace Papers.arxiv_2109_09372

open SimpleGraph PaperLib.SimpleGraph

@[expose] public section

/-! ### 1. Rectangular Grids (Proposition 3.1) -/

section RectangularGrids

private lemma length_walk_boxProdLeft {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {a₁ a₂ : α} {b : β} (w : G.Walk a₁ a₂) :
    (w.boxProdLeft H b).length = w.length :=
  Walk.length_map _ w

private lemma length_walk_boxProdRight {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {a : α} {b₁ b₂ : β} (w : H.Walk b₁ b₂) :
    (w.boxProdRight G a).length = w.length :=
  Walk.length_map _ w

private lemma mem_support_walk_boxProdLeft {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {a₁ a₂ : α} {b : β} (w : G.Walk a₁ a₂) {z : α × β}
    (hz : z ∈ (w.boxProdLeft H b).support) : z.2 = b := by
  change z ∈ (w.map (G.boxProdLeft H b).toHom).support at hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨a, -, rfl⟩ := hz
  rfl

private lemma mem_support_walk_boxProdRight {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {a : α} {b₁ b₂ : β} (w : H.Walk b₁ b₂) {z : α × β}
    (hz : z ∈ (w.boxProdRight G a).support) : z.1 = a := by
  change z ∈ (w.map (G.boxProdRight H a).toHom).support at hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨b, -, rfl⟩ := hz
  rfl

/-- For `2 ≤ r` and `2 ≤ s`, the two top corner vertices `{(0, 0), (0, s - 1)}` form a geodesic
transversal of `pathGraph r □ pathGraph s`. -/
theorem isGeodesicTransversal_boxProd_pathGraph_topCorners {r s : ℕ} (hr : 2 ≤ r)
    (hs : 2 ≤ s) :
    (pathGraph r □ pathGraph s).IsGeodesicTransversal
      ({(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨s - 1, by omega⟩)} :
        Set (Fin r × Fin s)) := by
  intro x y p hp
  obtain ⟨-, hc⟩ := (isMaximalGeodesic_boxProd_pathGraph_iff hr hs p).mp hp
  rcases hc with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact ⟨_, p.start_mem_support, by simp⟩
  · exact ⟨_, p.end_mem_support, by simp⟩
  · exact ⟨_, p.start_mem_support, by simp⟩
  · exact ⟨_, p.end_mem_support, by simp⟩

/-- For `2 ≤ r` and `2 ≤ s`, the geodesic transversal number of `pathGraph r □ pathGraph s` is
`2`. -/
theorem geodesicTransversalNum_boxProd_pathGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (pathGraph r □ pathGraph s).geodesicTransversalNum = 2 := by
  let c00 : Fin r × Fin s := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c01 : Fin r × Fin s := (⟨0, by omega⟩, ⟨s - 1, by omega⟩)
  let c10 : Fin r × Fin s := (⟨r - 1, by omega⟩, ⟨0, by omega⟩)
  let c11 : Fin r × Fin s := (⟨r - 1, by omega⟩, ⟨s - 1, by omega⟩)
  have hcr : (pathGraph r).Connected := connected_pathGraph.mpr (by omega)
  have hcs : (pathGraph s).Connected := connected_pathGraph.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have hcov :
        (pathGraph r □ pathGraph s).IsGeodesicTransversal (({c00, c01} : Finset _) : Set _) := by
      simpa [c00, c01] using isGeodesicTransversal_boxProd_pathGraph_topCorners hr hs
    have hle := geodesicTransversalNum_le_of_isGeodesicTransversal hcov
    exact hle.trans (Finset.card_le_two)
  · by_contra! hlt
    have hne : Nonempty (Fin r × Fin s) := ⟨c00⟩
    have h1 : 1 ≤ (pathGraph r □ pathGraph s).geodesicTransversalNum :=
      one_le_geodesicTransversalNum _
    obtain ⟨S, hScard, hS⟩ :=
      (pathGraph r □ pathGraph s).exists_finset_card_eq_geodesicTransversalNum
    have hS1 : S.card = 1 := by omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hS1
    obtain ⟨qG, hqG⟩ := hcr.exists_walk_length_eq_dist ⟨0, by omega⟩ ⟨r - 1, by omega⟩
    obtain ⟨qH, hqH⟩ := hcs.exists_walk_length_eq_dist ⟨0, by omega⟩ ⟨s - 1, by omega⟩
    have hqGlen : qG.length = r - 1 := by
      rw [hqG, dist_pathGraph]; dsimp only; omega
    have hqHlen : qH.length = s - 1 := by
      rw [hqH, dist_pathGraph]; dsimp only; omega
    let p1 : (pathGraph r □ pathGraph s).Walk c00 c11 :=
      (qH.boxProdRight (pathGraph r) ⟨0, by omega⟩).append
        (qG.boxProdLeft (pathGraph s) ⟨s - 1, by omega⟩)
    let p2 : (pathGraph r □ pathGraph s).Walk c00 c11 :=
      (qG.boxProdLeft (pathGraph s) ⟨0, by omega⟩).append
        (qH.boxProdRight (pathGraph r) ⟨r - 1, by omega⟩)
    let p3 : (pathGraph r □ pathGraph s).Walk c01 c10 :=
      (qH.reverse.boxProdRight (pathGraph r) ⟨0, by omega⟩).append
        (qG.boxProdLeft (pathGraph s) ⟨0, by omega⟩)
    let p4 : (pathGraph r □ pathGraph s).Walk c01 c10 :=
      (qG.boxProdLeft (pathGraph s) ⟨s - 1, by omega⟩).append
        (qH.reverse.boxProdRight (pathGraph r) ⟨r - 1, by omega⟩)
    have hdist00 : (pathGraph r □ pathGraph s).dist c00 c11 = (r - 1) + (s - 1) := by
      rw [boxProd_dist hcr hcs, dist_pathGraph, dist_pathGraph]; dsimp [c00, c11]; omega
    have hdist01 : (pathGraph r □ pathGraph s).dist c01 c10 = (r - 1) + (s - 1) := by
      rw [boxProd_dist hcr hcs, dist_pathGraph, dist_pathGraph]; dsimp [c01, c10]; omega
    have hp1 : p1.IsMaximalGeodesic := (isMaximalGeodesic_boxProd_pathGraph_iff hr hs p1).mpr
      ⟨by rw [Walk.isGeodesic_iff, Walk.length_append, length_walk_boxProdRight,
            length_walk_boxProdLeft, hqHlen, hqGlen, hdist00]; omega,
        Or.inl ⟨rfl, rfl⟩⟩
    have hp2 : p2.IsMaximalGeodesic := (isMaximalGeodesic_boxProd_pathGraph_iff hr hs p2).mpr
      ⟨by rw [Walk.isGeodesic_iff, Walk.length_append, length_walk_boxProdLeft,
            length_walk_boxProdRight, hqGlen, hqHlen, hdist00],
        Or.inl ⟨rfl, rfl⟩⟩
    have hp3 : p3.IsMaximalGeodesic := (isMaximalGeodesic_boxProd_pathGraph_iff hr hs p3).mpr
      ⟨by rw [Walk.isGeodesic_iff, Walk.length_append, length_walk_boxProdRight,
            length_walk_boxProdLeft, Walk.length_reverse, hqHlen, hqGlen, hdist01]; omega,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have hp4 : p4.IsMaximalGeodesic := (isMaximalGeodesic_boxProd_pathGraph_iff hr hs p4).mpr
      ⟨by rw [Walk.isGeodesic_iff, Walk.length_append, length_walk_boxProdLeft,
            length_walk_boxProdRight, Walk.length_reverse, hqGlen, hqHlen, hdist01],
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    obtain ⟨z1, hz1p, hz1S⟩ := hS p1 hp1
    obtain ⟨z2, hz2p, hz2S⟩ := hS p2 hp2
    obtain ⟨z3, hz3p, hz3S⟩ := hS p3 hp3
    obtain ⟨z4, hz4p, hz4S⟩ := hS p4 hp4
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz1S hz2S hz3S hz4S
    subst z1 z2 z3 z4
    have hw1 : w.1.val = 0 ∨ w.2.val = s - 1 := by
      rcases (Walk.mem_support_append_iff _ _).mp hz1p with h | h
      · exact Or.inl (congrArg Fin.val (mem_support_walk_boxProdRight qH h))
      · exact Or.inr (congrArg Fin.val (mem_support_walk_boxProdLeft qG h))
    have hw2 : w.2.val = 0 ∨ w.1.val = r - 1 := by
      rcases (Walk.mem_support_append_iff _ _).mp hz2p with h | h
      · exact Or.inl (congrArg Fin.val (mem_support_walk_boxProdLeft qG h))
      · exact Or.inr (congrArg Fin.val (mem_support_walk_boxProdRight qH h))
    have hw3 : w.1.val = 0 ∨ w.2.val = 0 := by
      rcases (Walk.mem_support_append_iff _ _).mp hz3p with h | h
      · exact Or.inl (congrArg Fin.val (mem_support_walk_boxProdRight qH.reverse h))
      · exact Or.inr (congrArg Fin.val (mem_support_walk_boxProdLeft qG h))
    have hw4 : w.2.val = s - 1 ∨ w.1.val = r - 1 := by
      rcases (Walk.mem_support_append_iff _ _).mp hz4p with h | h
      · exact Or.inl (congrArg Fin.val (mem_support_walk_boxProdLeft qG h))
      · exact Or.inr (congrArg Fin.val (mem_support_walk_boxProdRight qH.reverse h))
    omega

/-- For `2 ≤ r` and `2 ≤ s`, the finite rectangular grid graph `rectGridGraph r s` has
geodesic transversal number `2`. -/
theorem geodesicTransversalNum_rectGridGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (Combinatorics.Grid.rectGridGraph r s).geodesicTransversalNum = 2 :=
  (Combinatorics.Grid.rectGridIsoBoxProd r s).geodesicTransversalNum_eq.trans
    (geodesicTransversalNum_boxProd_pathGraph hr hs)

/-- For `2 ≤ r` and `2 ≤ s`, the $2$-dimensional grid `pathGraph r □ pathGraph s` and
rectangular grid `Combinatorics.Grid.rectGridGraph r s` both have geodesic transversal number
`2`. -/
theorem tgt_2d_grid {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (pathGraph r □ pathGraph s).geodesicTransversalNum = 2 ∧
      (Combinatorics.Grid.rectGridGraph r s).geodesicTransversalNum = 2 :=
  ⟨geodesicTransversalNum_boxProd_pathGraph hr hs,
    geodesicTransversalNum_rectGridGraph hr hs⟩

/-- Hypothesis-sharpness witness for `2 ≤ r` in `Papers.arxiv_2109_09372.tgt_2d_grid`: on
`pathGraph 1 □ pathGraph 2`, the geodesic transversal number is `1 < 2`. -/
theorem tgt_2d_grid_one_two_sharpness :
    (pathGraph 1 □ pathGraph 2).geodesicTransversalNum = 1 ∧
      (pathGraph 1 □ pathGraph 2).geodesicTransversalNum < 2 := by
  have hgt : (pathGraph 1 □ pathGraph 2).geodesicTransversalNum = 1 := by
    refine le_antisymm ?_ (one_le_geodesicTransversalNum _)
    have hS : (pathGraph 1 □ pathGraph 2).IsGeodesicTransversal
        (({((0 : Fin 1), (0 : Fin 2))} : Finset (Fin 1 × Fin 2)) : Set (Fin 1 × Fin 2)) := by
      intro x y p hp
      have hne : x ≠ y := by
        rintro rfl
        let x' : Fin 1 × Fin 2 := (0, if x.2 = 0 then 1 else 0)
        have hadj : (pathGraph 1 □ pathGraph 2).Adj x' x := by
          rcases x with ⟨a, b⟩
          fin_cases a; fin_cases b <;> simp [x', boxProd_adj, pathGraph_adj]
        have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.1 x' hadj
        rw [dist_eq_one_iff_adj.mpr hadj, SimpleGraph.dist_self] at hle
        omega
      rcases x with ⟨a, b⟩
      rcases y with ⟨c, d⟩
      fin_cases a; fin_cases b <;> fin_cases c <;> fin_cases d
      · exact (hne rfl).elim
      · exact ⟨((0 : Fin 1), (0 : Fin 2)), p.start_mem_support, by simp⟩
      · exact ⟨((0 : Fin 1), (0 : Fin 2)), p.end_mem_support, by simp⟩
      · exact (hne rfl).elim
    simpa using geodesicTransversalNum_le_of_isGeodesicTransversal hS
  exact ⟨hgt, by omega⟩

/-- Concrete witness on the $2 \times 2$ grid `rectGridGraph 2 2`:
`gt = 2` while `gpack = 1 < 2 = gt`. -/
theorem rectGridGraph_two_two_witness :
    (Combinatorics.Grid.rectGridGraph 2 2).geodesicTransversalNum = 2 ∧
      (Combinatorics.Grid.rectGridGraph 2 2).geodesicPackingNum = 1 ∧
      (Combinatorics.Grid.rectGridGraph 2 2).geodesicPackingNum <
        (Combinatorics.Grid.rectGridGraph 2 2).geodesicTransversalNum := by
  have hgt : (Combinatorics.Grid.rectGridGraph 2 2).geodesicTransversalNum = 2 :=
    geodesicTransversalNum_rectGridGraph (by decide) (by decide)
  have hgpack : (Combinatorics.Grid.rectGridGraph 2 2).geodesicPackingNum = 1 := by
    refine le_antisymm ?_ (one_le_geodesicPackingNum _)
    have hmul : 3 * (Combinatorics.Grid.rectGridGraph 2 2).geodesicPackingNum ≤
        Fintype.card (Fin 2 × Fin 2) := by
      refine mul_geodesicPackingNum_le_card_of_forall_length_eq (k := 2) fun u v p hp ↦ ?_
      have hp' : (p.map (Combinatorics.Grid.rectGridIsoBoxProd 2 2).toHom).IsMaximalGeodesic :=
        hp.map_iso (Combinatorics.Grid.rectGridIsoBoxProd 2 2)
      obtain ⟨hgeo, hc⟩ :=
        (isMaximalGeodesic_boxProd_pathGraph_iff (by decide) (by decide) _).mp hp'
      rw [Walk.isGeodesic_iff] at hgeo
      rw [← p.length_map (Combinatorics.Grid.rectGridIsoBoxProd 2 2).toHom, hgeo,
        boxProd_dist (connected_pathGraph.mpr (by decide)) (connected_pathGraph.mpr (by decide)),
        dist_pathGraph, dist_pathGraph]
      rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1]; decide
      · rw [h0, h1]; decide
      · rw [h0, h1]; decide
      · rw [h0, h1]; decide
    simp only [Fintype.card_prod, Fintype.card_fin] at hmul
    omega
  exact ⟨hgt, hgpack, by omega⟩

end RectangularGrids

/-! ### 2. Complete Binary Trees (Proposition 3.2) -/

section CompleteBinaryTrees

/-- For `1 ≤ r`, the depth-`(r - 1)` support vertices form a geodesic transversal of
`perfectBinaryTree r`. -/
theorem isGeodesicTransversal_perfectBinaryTree_supportVerts {r : ℕ} (hr : 1 ≤ r) :
    (perfectBinaryTree r).IsGeodesicTransversal
      {s : PerfectBinaryTreeVertex r | s.depth = r - 1} := by
  intro u v p hp
  obtain ⟨-, huv, hu, -⟩ := (isMaximalGeodesic_perfectBinaryTree_iff hr p).mp hp
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne huv
  have huroot : u ≠ .root := by
    intro hroot
    rw [hroot, PerfectBinaryTreeVertex.depth_root] at hu
    omega
  have hdeg1 : (perfectBinaryTree r).degree u = 1 :=
    (degree_perfectBinaryTree_eq_one_iff hr).mpr hu
  obtain ⟨w, -, hwuniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
  have hpar_adj : (perfectBinaryTree r).Adj u u.parent :=
    PerfectBinaryTreeVertex.adj_parent_of_ne_root huroot
  have hsnd_eq : u.parent = p.snd :=
    (hwuniq u.parent hpar_adj).trans (hwuniq p.snd (p.adj_snd hnil)).symm
  refine ⟨u.parent, hsnd_eq ▸ List.mem_of_mem_tail (p.snd_mem_tail_support hnil), ?_⟩
  rw [Set.mem_ofPred_eq, PerfectBinaryTreeVertex.depth_parent_of_ne_root huroot, hu]

private noncomputable def perfectBinaryTreeCherry {r : ℕ} (hr : 1 ≤ r)
    (s : {v : PerfectBinaryTreeVertex r // v.depth = r - 1}) :
    Σ u v : PerfectBinaryTreeVertex r, (perfectBinaryTree r).Walk u v :=
  have hs : s.1.depth < r := by omega
  ⟨PerfectBinaryTreeVertex.leftChild s.1, PerfectBinaryTreeVertex.rightChild s.1,
    Walk.cons (PerfectBinaryTreeVertex.adj_leftChild hs).symm
      (Walk.cons (PerfectBinaryTreeVertex.adj_rightChild hs) Walk.nil)⟩

private lemma isMaximalGeodesic_perfectBinaryTreeCherry {r : ℕ} (hr : 1 ≤ r)
    (s : {v : PerfectBinaryTreeVertex r // v.depth = r - 1}) :
    (perfectBinaryTreeCherry hr s).2.2.IsMaximalGeodesic := by
  have hs : s.1.depth < r := by omega
  rw [isMaximalGeodesic_perfectBinaryTree_iff hr]
  have hne1 : PerfectBinaryTreeVertex.leftChild s.1 ≠ s.1 :=
    PerfectBinaryTreeVertex.leftChild_ne_self hs
  have hne2 : PerfectBinaryTreeVertex.leftChild s.1 ≠ PerfectBinaryTreeVertex.rightChild s.1 :=
    PerfectBinaryTreeVertex.leftChild_ne_rightChild hs
  have hne3 : s.1 ≠ PerfectBinaryTreeVertex.rightChild s.1 :=
    (PerfectBinaryTreeVertex.rightChild_ne_self hs).symm
  refine ⟨?_, hne2, ?_, ?_⟩
  · rw [Walk.isPath_def]
    simp [perfectBinaryTreeCherry, hne1, hne2, hne3]
  · simp [perfectBinaryTreeCherry, PerfectBinaryTreeVertex.depth_leftChild hs, s.2]; omega
  · simp [perfectBinaryTreeCherry, PerfectBinaryTreeVertex.depth_rightChild hs, s.2]; omega

private lemma eq_of_mem_support_perfectBinaryTreeCherry {r : ℕ} (hr : 1 ≤ r)
    {s₁ s₂ : {v : PerfectBinaryTreeVertex r // v.depth = r - 1}} {z : PerfectBinaryTreeVertex r}
    (hz1 : z ∈ (perfectBinaryTreeCherry hr s₁).2.2.support)
    (hz2 : z ∈ (perfectBinaryTreeCherry hr s₂).2.2.support) : s₁ = s₂ := by
  have hs1 : s₁.1.depth < r := by omega
  have hs2 : s₂.1.depth < r := by omega
  simp only [perfectBinaryTreeCherry, Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hz1 hz2
  rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
  · exact Subtype.ext (by
      simpa [PerfectBinaryTreeVertex.parent_leftChild hs1,
        PerfectBinaryTreeVertex.parent_leftChild hs2] using
        congrArg PerfectBinaryTreeVertex.parent h)
  · have hdep := PerfectBinaryTreeVertex.depth_leftChild hs1
    rw [h, s₂.2] at hdep
    omega
  · exact False.elim (PerfectBinaryTreeVertex.leftChild_ne_rightChild_of_lt hs1 hs2 h)
  · have hdep := PerfectBinaryTreeVertex.depth_leftChild hs2
    rw [← h, s₁.2] at hdep
    omega
  · exact Subtype.ext h
  · have hdep := PerfectBinaryTreeVertex.depth_rightChild hs2
    rw [← h, s₁.2] at hdep
    omega
  · exact False.elim (PerfectBinaryTreeVertex.leftChild_ne_rightChild_of_lt hs2 hs1 h.symm)
  · have hdep := PerfectBinaryTreeVertex.depth_rightChild hs1
    rw [h, s₂.2] at hdep
    omega
  · exact Subtype.ext (by
      simpa [PerfectBinaryTreeVertex.parent_rightChild hs1,
        PerfectBinaryTreeVertex.parent_rightChild hs2] using
        congrArg PerfectBinaryTreeVertex.parent h)

/-- For `1 ≤ r`, the geodesic packing number of `perfectBinaryTree r` equals `2 ^ (r - 1)`. -/
theorem geodesicPackingNum_perfectBinaryTree {r : ℕ} (hr : 1 ≤ r) :
    (perfectBinaryTree r).geodesicPackingNum = 2 ^ (r - 1) := by
  let S : Finset (PerfectBinaryTreeVertex r) :=
    Finset.univ.filter fun v : PerfectBinaryTreeVertex r ↦ v.depth = r - 1
  have hScard : S.card = 2 ^ (r - 1) := card_filter_depth_eq_perfectBinaryTreeVertex (by omega)
  have hStrans : (perfectBinaryTree r).IsGeodesicTransversal (S : Set _) := by
    simpa [S] using isGeodesicTransversal_perfectBinaryTree_supportVerts hr
  have hupper : (perfectBinaryTree r).geodesicPackingNum ≤ 2 ^ (r - 1) :=
    (geodesicPackingNum_le_geodesicTransversalNum _).trans
      ((geodesicTransversalNum_le_of_isGeodesicTransversal hStrans).trans_eq hScard)
  refine le_antisymm hupper ?_
  let emb : {v : PerfectBinaryTreeVertex r // v ∈ S} ↪
      Σ u v : PerfectBinaryTreeVertex r, (perfectBinaryTree r).Walk u v :=
    { toFun := fun s ↦ perfectBinaryTreeCherry hr ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
      inj' := fun s₁ s₂ heq ↦ by
        have hfst : (perfectBinaryTreeCherry hr ⟨s₁.1, (Finset.mem_filter.mp s₁.2).2⟩).1 =
            (perfectBinaryTreeCherry hr ⟨s₂.1, (Finset.mem_filter.mp s₂.2).2⟩).1 :=
          congrArg Sigma.fst heq
        have hs1 : s₁.1.depth < r := by have := (Finset.mem_filter.mp s₁.2).2; omega
        have hs2 : s₂.1.depth < r := by have := (Finset.mem_filter.mp s₂.2).2; omega
        have hpar := congrArg PerfectBinaryTreeVertex.parent hfst
        simp only [perfectBinaryTreeCherry, PerfectBinaryTreeVertex.parent_leftChild hs1,
          PerfectBinaryTreeVertex.parent_leftChild hs2] at hpar
        exact Subtype.ext hpar }
  let ℱ : Finset (Σ u v : PerfectBinaryTreeVertex r, (perfectBinaryTree r).Walk u v) :=
    S.attach.map emb
  have hℱ : (perfectBinaryTree r).IsGeodesicPacking (ℱ : Set _) := by
    rw [isGeodesicPacking_def]
    refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq z hzp hzq ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_map] at hp
      obtain ⟨s, -, rfl⟩ := hp
      exact isMaximalGeodesic_perfectBinaryTreeCherry hr _
    · rw [Finset.mem_coe, Finset.mem_map] at hp hq
      obtain ⟨s₁, -, rfl⟩ := hp
      obtain ⟨s₂, -, rfl⟩ := hq
      have hs := eq_of_mem_support_perfectBinaryTreeCherry hr hzp hzq
      have hsval : s₁.1 = s₂.1 :=
        congrArg (fun t : {v : PerfectBinaryTreeVertex r // v.depth = r - 1} ↦ t.1) hs
      exact hpq (congrArg emb (Subtype.ext hsval))
  have hcardℱ : ℱ.card = 2 ^ (r - 1) := by
    rw [Finset.card_map, Finset.card_attach, hScard]
  exact hcardℱ ▸ card_le_geodesicPackingNum hℱ

/-- For `1 ≤ r`, the $r$-dimensional complete binary tree `perfectBinaryTree r` has geodesic
transversal number `2 ^ (r - 1)`. -/
theorem tgt_cbt {r : ℕ} (hr : 1 ≤ r) :
    (perfectBinaryTree r).geodesicTransversalNum = 2 ^ (r - 1) := by
  let S : Finset (PerfectBinaryTreeVertex r) :=
    Finset.univ.filter fun v : PerfectBinaryTreeVertex r ↦ v.depth = r - 1
  have hScard : S.card = 2 ^ (r - 1) := card_filter_depth_eq_perfectBinaryTreeVertex (by omega)
  have hStrans : (perfectBinaryTree r).IsGeodesicTransversal (S : Set _) := by
    simpa [S] using isGeodesicTransversal_perfectBinaryTree_supportVerts hr
  refine le_antisymm
    ((geodesicTransversalNum_le_of_isGeodesicTransversal hStrans).trans_eq hScard) ?_
  rw [← geodesicPackingNum_perfectBinaryTree hr]
  exact geodesicPackingNum_le_geodesicTransversalNum _

/-- At dimension `0`, `perfectBinaryTree 0` has geodesic transversal number `1`. -/
theorem tgt_cbt_zero : (perfectBinaryTree 0).geodesicTransversalNum = 1 := by
  refine le_antisymm ?_ (one_le_geodesicTransversalNum _)
  exact (geodesicTransversalNum_le_card _).trans_eq (card_perfectBinaryTreeVertex 0)

/-- Concrete witness on the height-`2` perfect binary tree `perfectBinaryTree 2`:
`gt = 2 = gpack`. -/
theorem perfectBinaryTree_two_witness :
    (perfectBinaryTree 2).geodesicTransversalNum = 2 ∧
      (perfectBinaryTree 2).geodesicPackingNum = 2 ∧
      (perfectBinaryTree 2).geodesicTransversalNum =
        (perfectBinaryTree 2).geodesicPackingNum := by
  have hgt : (perfectBinaryTree 2).geodesicTransversalNum = 2 :=
    tgt_cbt (r := 2) (by decide)
  have hgpack : (perfectBinaryTree 2).geodesicPackingNum = 2 :=
    geodesicPackingNum_perfectBinaryTree (r := 2) (by decide)
  exact ⟨hgt, hgpack, hgt.trans hgpack.symm⟩

end CompleteBinaryTrees

end

end Papers.arxiv_2109_09372
