module

public import Papers.arxiv_2109_09372.GridAndBinaryTree

/-!
# Geodesic Transversals of Meshes of Trees

Formalization of Lemma 3.3 and Theorem 3.4 from Section 3 (*Mesh of trees*) of:

* Paul Manuel, Boštjan Brešar, and Sandi Klavžar,
  *The geodesic transversal problem on some networks*,
  `arXiv:2109.09372v2` (`https://arxiv.org/abs/2109.09372`),
  dedicated to the public domain under `CC0 1.0 Universal`
  (`https://creativecommons.org/publicdomain/zero/1.0/`).

Covers lines 185–225 of
`geodesic_transversal_problem_on_networks.tex` (Propositions 3.1 and 3.2 are formalized in
`GridAndBinaryTree.lean`):
meshes of trees $MoT(r)$ (Lemma 3.3, Theorem 3.4), the root-to-root maximal geodesic witness
(`motRootToRootWalk r`), and concrete witnesses at dimensions $r = 1$ and $r = 2$.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2109_09372`:

* `MeshOfTreesVertex`, `instDecidableEqMeshOfTreesVertex`, `instInhabitedMeshOfTreesVertex`,
  `instFintypeMeshOfTreesVertex`, `meshOfTrees`, `meshOfTrees_def`, `meshOfTrees_adj`,
  `connected_meshOfTrees`, `IsMotWhite`, `IsMotRed`, `IsMotBlue`, `motRowEmb`, `motColEmb`,
  `motSwapIso`, `dist_meshOfTrees_row`, `dist_meshOfTrees_col`.
* `MotCycleIndex`, `card_motCycleIndex`, `motCycleVert`, `motEightCycleVerts`,
  `motEightCycleWalk`, `motEightCycleWalk_isCycle`, `disjoint_motEightCycleVerts`,
  `motRedCycleVerts`, `card_motRedCycleVerts`.
* `lmot`, `isGeodesicTransversal_motRedCycleVerts`, `tmot`.
* `motRootToRootWalk`, `length_motRootToRootWalk`, `isMaximalGeodesic_motRootToRootWalk`,
  `motRootToRootWalk_endpoints_not_mem_motEightCycleVerts`, `motOneIsoCycleEight`,
  `meshOfTrees_one_witness`, `meshOfTrees_two_witness`.

## Source correspondence

Corresponds to `geodesic_transversal_problem_on_networks.tex`
(Section 3, lines 185–225; all symbols in `Papers.arxiv_2109_09372`):

* Mesh of trees and $8$-cycles (lines 185–215): `MeshOfTreesVertex`, `meshOfTrees`,
  `connected_meshOfTrees`, `IsMotWhite`, `IsMotRed`, `IsMotBlue`, `MotCycleIndex`,
  `card_motCycleIndex`, `motEightCycleVerts`, `motEightCycleWalk`, `motEightCycleWalk_isCycle`,
  `disjoint_motEightCycleVerts`, `motRedCycleVerts`, `card_motRedCycleVerts`.
* Lemma 3.3 (lines 194–215): `lmot`.
* Theorem 3.4 (lines 216–225): `tmot`.
* Root-to-root maximal geodesic and small-dimension witnesses: `motRootToRootWalk`,
  `isMaximalGeodesic_motRootToRootWalk`, `length_motRootToRootWalk`,
  `motRootToRootWalk_endpoints_not_mem_motEightCycleVerts`, `motOneIsoCycleEight`,
  `meshOfTrees_one_witness`, `meshOfTrees_two_witness`.

## Formalization notes

* Lemma 3.3 and Theorem 3.4 (Section 3, lines 199 and 221 of `arXiv:2109.09372v2`): the source
  proof asserts that no internal vertex of a complete binary tree (blue or red) can be an
  end-vertex of a maximal geodesic of $MoT(r)$, and infers that every maximal geodesic endpoint
  lies in an $8$-cycle. However, `motRootToRootWalk r` from `(leftmostLeaf r, .root)` down to
  `(leftmostLeaf r, leftmostLeaf r)`, across column `leftmostLeaf r` to
  `(rightmostLeaf r, leftmostLeaf r)`, and up to `(rightmostLeaf r, .root)` is a maximal geodesic
  of length `4 * r` for every `1 ≤ r`, and for every `2 ≤ r` its red endpoints belong to no
  $8$-cycle `motEightCycleVerts r s` (since `.root` has depth `0 < r - 1`). Both Lemma 3.3 and
  Theorem 3.4 hold for all `1 ≤ r` via the direct direction-switching proof (`lmot`, `tmot`).
* Theorem 3.4 (Section 3, line 218 of `arXiv:2109.09372v2`): the statement writes
  $\mathrm{gt}(G) = 2^{2r - 1}$ in place of $\mathrm{gt}(MoT(r)) = 2^{2r - 1}$, formalized cleanly
  on `meshOfTrees r`.
-/

namespace Papers.arxiv_2109_09372

open SimpleGraph PaperLib.SimpleGraph

@[expose] public section

/-! ### 1. Mesh of Trees Construction, Vertex Colors, Symmetries, and Metric -/

section MeshOfTreesConstruction

/-- Vertices of the $2^r \times 2^r$ mesh of trees $MoT(r)$, consisting of pairs in
`PerfectBinaryTreeVertex r × PerfectBinaryTreeVertex r` with at least one leaf coordinate
(`depth = r`). -/
@[ext]
structure MeshOfTreesVertex (r : ℕ) : Type where
  /-- Underlying pair of vertices in the row and column complete binary trees. -/
  val : PerfectBinaryTreeVertex r × PerfectBinaryTreeVertex r
  /-- Leaf membership in at least one coordinate binary tree. -/
  property : val.1.depth = r ∨ val.2.depth = r

/-- Decidable equality on `MeshOfTreesVertex r`. -/
instance instDecidableEqMeshOfTreesVertex (r : ℕ) : DecidableEq (MeshOfTreesVertex r) :=
  fun u v ↦ if h : u.1 = v.1 then isTrue (MeshOfTreesVertex.ext h)
    else isFalse fun huv ↦ h (congrArg MeshOfTreesVertex.val huv)

/-- Canonical equivalence between `MeshOfTreesVertex r` and the leaf-condition subtype. -/
def meshOfTreesVertexEquiv (r : ℕ) :
    MeshOfTreesVertex r ≃
      {p : PerfectBinaryTreeVertex r × PerfectBinaryTreeVertex r //
        p.1.depth = r ∨ p.2.depth = r} where
  toFun u := ⟨u.val, u.property⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `MeshOfTreesVertex r`. -/
instance instFintypeMeshOfTreesVertex (r : ℕ) : Fintype (MeshOfTreesVertex r) :=
  Fintype.ofEquiv _ (meshOfTreesVertexEquiv r).symm

/-- Canonical vertex `(leftmostLeaf r, .root)` witnessing `Inhabited (MeshOfTreesVertex r)`. -/
instance instInhabitedMeshOfTreesVertex (r : ℕ) : Inhabited (MeshOfTreesVertex r) :=
  ⟨⟨(PerfectBinaryTreeVertex.leftmostLeaf r, .root),
    Or.inl (PerfectBinaryTreeVertex.depth_leftmostLeaf r)⟩⟩

/-- The $2^r \times 2^r$ mesh of trees $MoT(r)$, defined as the induced subgraph of
`(perfectBinaryTree r) □ (perfectBinaryTree r)` on `MeshOfTreesVertex r`. -/
def meshOfTrees (r : ℕ) : SimpleGraph (MeshOfTreesVertex r) where
  Adj u v := ((perfectBinaryTree r) □ (perfectBinaryTree r)).Adj u.val v.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Definitional expansion of `Papers.arxiv_2109_09372.meshOfTrees`. -/
theorem meshOfTrees_def (r : ℕ) :
    meshOfTrees r =
      { Adj := fun u v ↦ ((perfectBinaryTree r) □ (perfectBinaryTree r)).Adj u.val v.val
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.ne rfl⟩ } := rfl

/-- Adjacency characterization in `Papers.arxiv_2109_09372.meshOfTrees`. -/
@[simp] theorem meshOfTrees_adj {r : ℕ} {u v : MeshOfTreesVertex r} :
    (meshOfTrees r).Adj u v ↔
      ((perfectBinaryTree r).Adj u.1.1 v.1.1 ∧ u.1.2 = v.1.2) ∨
        ((perfectBinaryTree r).Adj u.1.2 v.1.2 ∧ u.1.1 = v.1.1) :=
  boxProd_adj

/-- Computable decidability of adjacency in `Papers.arxiv_2109_09372.meshOfTrees`. -/
instance instDecidableRelMeshOfTreesAdj (r : ℕ) : DecidableRel (meshOfTrees r).Adj :=
  fun u v ↦ decidable_of_iff
    (((perfectBinaryTree r).Adj u.1.1 v.1.1 ∧ u.1.2 = v.1.2) ∨
      ((perfectBinaryTree r).Adj u.1.2 v.1.2 ∧ u.1.1 = v.1.1))
    meshOfTrees_adj.symm

/-- White (grid leaf) vertices of `meshOfTrees r`: both coordinates have depth `r`. -/
def IsMotWhite {r : ℕ} (v : MeshOfTreesVertex r) : Prop :=
  v.1.1.depth = r ∧ v.1.2.depth = r

/-- Definitional expansion of `Papers.arxiv_2109_09372.IsMotWhite`. -/
theorem isMotWhite_def {r : ℕ} :
    (IsMotWhite : MeshOfTreesVertex r → Prop) = fun v ↦ v.1.1.depth = r ∧ v.1.2.depth = r :=
  rfl

/-- Characterization of white vertices in `meshOfTrees r`. -/
@[simp] theorem isMotWhite_iff {r : ℕ} (v : MeshOfTreesVertex r) :
    IsMotWhite v ↔ v.1.1.depth = r ∧ v.1.2.depth = r := Iff.rfl

/-- Red (row-tree internal) vertices of `meshOfTrees r`: first coordinate has depth `r` and second
coordinate has depth `< r`. -/
def IsMotRed {r : ℕ} (v : MeshOfTreesVertex r) : Prop :=
  v.1.1.depth = r ∧ v.1.2.depth < r

/-- Definitional expansion of `Papers.arxiv_2109_09372.IsMotRed`. -/
theorem isMotRed_def {r : ℕ} :
    (IsMotRed : MeshOfTreesVertex r → Prop) = fun v ↦ v.1.1.depth = r ∧ v.1.2.depth < r :=
  rfl

/-- Characterization of red vertices in `meshOfTrees r`. -/
@[simp] theorem isMotRed_iff {r : ℕ} (v : MeshOfTreesVertex r) :
    IsMotRed v ↔ v.1.1.depth = r ∧ v.1.2.depth < r := Iff.rfl

/-- Blue (column-tree internal) vertices of `meshOfTrees r`: first coordinate has depth `< r` and
second coordinate has depth `r`. -/
def IsMotBlue {r : ℕ} (v : MeshOfTreesVertex r) : Prop :=
  v.1.1.depth < r ∧ v.1.2.depth = r

/-- Definitional expansion of `Papers.arxiv_2109_09372.IsMotBlue`. -/
theorem isMotBlue_def {r : ℕ} :
    (IsMotBlue : MeshOfTreesVertex r → Prop) = fun v ↦ v.1.1.depth < r ∧ v.1.2.depth = r :=
  rfl

/-- Characterization of blue vertices in `meshOfTrees r`. -/
@[simp] theorem isMotBlue_iff {r : ℕ} (v : MeshOfTreesVertex r) :
    IsMotBlue v ↔ v.1.1.depth < r ∧ v.1.2.depth = r := Iff.rfl

/-- Every vertex of `meshOfTrees r` is white, red, or blue. -/
theorem isMotWhite_or_isMotRed_or_isMotBlue {r : ℕ} (v : MeshOfTreesVertex r) :
    IsMotWhite v ∨ IsMotRed v ∨ IsMotBlue v := by
  have h1 := @PerfectBinaryTreeVertex.depth_le _ v.1.1
  have h2 := @PerfectBinaryTreeVertex.depth_le _ v.1.2
  rcases v.2 with ha | hb
  · rcases eq_or_lt_of_le h2 with h2eq | h2lt
    · exact Or.inl ⟨ha, h2eq⟩
    · exact Or.inr (Or.inl ⟨ha, h2lt⟩)
  · rcases eq_or_lt_of_le h1 with h1eq | h1lt
    · exact Or.inl ⟨h1eq, hb⟩
    · exact Or.inr (Or.inr ⟨h1lt, hb⟩)

/-- Canonical induced graph embedding of row `a` (`a.depth = r`) of `meshOfTrees r` as a copy of
`perfectBinaryTree r`. -/
def motRowEmb {r : ℕ} (a : PerfectBinaryTreeVertex r) (ha : a.depth = r) :
    perfectBinaryTree r ↪g meshOfTrees r where
  toEmbedding :=
    { toFun := fun y ↦ ⟨(a, y), Or.inl ha⟩
      inj' := by intro _ _ h; exact (Prod.mk.inj (MeshOfTreesVertex.mk.inj h)).2 }
  map_rel_iff' := by
    intro y₁ y₂
    rw [Function.Embedding.coeFn_mk, meshOfTrees_adj]
    simp

/-- Definitional expansion of `Papers.arxiv_2109_09372.motRowEmb`. -/
theorem motRowEmb_def {r : ℕ} (a : PerfectBinaryTreeVertex r) (ha : a.depth = r) :
    (motRowEmb a ha : PerfectBinaryTreeVertex r → MeshOfTreesVertex r) =
      fun y ↦ ⟨(a, y), Or.inl ha⟩ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2109_09372.motRowEmb`. -/
@[simp] theorem motRowEmb_apply {r : ℕ} (a : PerfectBinaryTreeVertex r) (ha : a.depth = r)
    (y : PerfectBinaryTreeVertex r) :
    motRowEmb a ha y = ⟨(a, y), Or.inl ha⟩ := rfl

/-- Homomorphism evaluation of `Papers.arxiv_2109_09372.motRowEmb`. -/
@[simp] theorem motRowEmb_toHom_apply {r : ℕ} (a : PerfectBinaryTreeVertex r) (ha : a.depth = r)
    (y : PerfectBinaryTreeVertex r) :
    (motRowEmb a ha).toHom y = ⟨(a, y), Or.inl ha⟩ := rfl

/-- Canonical induced graph embedding of column `b` (`b.depth = r`) of `meshOfTrees r` as a copy
of `perfectBinaryTree r`. -/
def motColEmb {r : ℕ} (b : PerfectBinaryTreeVertex r) (hb : b.depth = r) :
    perfectBinaryTree r ↪g meshOfTrees r where
  toEmbedding :=
    { toFun := fun x ↦ ⟨(x, b), Or.inr hb⟩
      inj' := by intro _ _ h; exact (Prod.mk.inj (MeshOfTreesVertex.mk.inj h)).1 }
  map_rel_iff' := by
    intro x₁ x₂
    rw [Function.Embedding.coeFn_mk, meshOfTrees_adj]
    simp

/-- Definitional expansion of `Papers.arxiv_2109_09372.motColEmb`. -/
theorem motColEmb_def {r : ℕ} (b : PerfectBinaryTreeVertex r) (hb : b.depth = r) :
    (motColEmb b hb : PerfectBinaryTreeVertex r → MeshOfTreesVertex r) =
      fun x ↦ ⟨(x, b), Or.inr hb⟩ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2109_09372.motColEmb`. -/
@[simp] theorem motColEmb_apply {r : ℕ} (b : PerfectBinaryTreeVertex r) (hb : b.depth = r)
    (x : PerfectBinaryTreeVertex r) :
    motColEmb b hb x = ⟨(x, b), Or.inr hb⟩ := rfl

/-- Homomorphism evaluation of `Papers.arxiv_2109_09372.motColEmb`. -/
@[simp] theorem motColEmb_toHom_apply {r : ℕ} (b : PerfectBinaryTreeVertex r) (hb : b.depth = r)
    (x : PerfectBinaryTreeVertex r) :
    (motColEmb b hb).toHom x = ⟨(x, b), Or.inr hb⟩ := rfl

/-- Coordinate-swap involution automorphism of `meshOfTrees r` exchanging rows and columns. -/
def motSwapIso (r : ℕ) : meshOfTrees r ≃g meshOfTrees r where
  toFun v := ⟨(v.1.2, v.1.1), v.2.symm⟩
  invFun v := ⟨(v.1.2, v.1.1), v.2.symm⟩
  left_inv _ := MeshOfTreesVertex.ext rfl
  right_inv _ := MeshOfTreesVertex.ext rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, meshOfTrees_adj]
    tauto

/-- Definitional expansion of `Papers.arxiv_2109_09372.motSwapIso`. -/
theorem motSwapIso_def (r : ℕ) :
    (motSwapIso r : MeshOfTreesVertex r → MeshOfTreesVertex r) =
      fun v ↦ ⟨(v.1.2, v.1.1), v.2.symm⟩ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2109_09372.motSwapIso`. -/
@[simp] theorem motSwapIso_apply {r : ℕ} (v : MeshOfTreesVertex r) :
    motSwapIso r v = ⟨(v.1.2, v.1.1), v.2.symm⟩ := rfl

/-- `Papers.arxiv_2109_09372.motSwapIso` is an involution. -/
@[simp] theorem motSwapIso_symm (r : ℕ) : (motSwapIso r).symm = motSwapIso r := rfl

/-- `Papers.arxiv_2109_09372.motSwapIso` swaps red and blue vertices. -/
theorem isMotRed_motSwapIso_iff {r : ℕ} (v : MeshOfTreesVertex r) :
    IsMotRed (motSwapIso r v) ↔ IsMotBlue v := by
  simp [and_comm]

/-- `Papers.arxiv_2109_09372.motSwapIso` swaps blue and red vertices. -/
theorem isMotBlue_motSwapIso_iff {r : ℕ} (v : MeshOfTreesVertex r) :
    IsMotBlue (motSwapIso r v) ↔ IsMotRed v := by
  simp [and_comm]

/-- `Papers.arxiv_2109_09372.motSwapIso` preserves white vertices. -/
theorem isMotWhite_motSwapIso_iff {r : ℕ} (v : MeshOfTreesVertex r) :
    IsMotWhite (motSwapIso r v) ↔ IsMotWhite v := by
  simp [and_comm]

/-- The mesh of trees `meshOfTrees r` is connected for every `r : ℕ`. -/
theorem connected_meshOfTrees (r : ℕ) : (meshOfTrees r).Connected := by
  let anchor : MeshOfTreesVertex r :=
    ⟨(PerfectBinaryTreeVertex.leftmostLeaf r, PerfectBinaryTreeVertex.leftmostLeaf r),
      Or.inl (PerfectBinaryTreeVertex.depth_leftmostLeaf r)⟩
  let hL : (PerfectBinaryTreeVertex.leftmostLeaf r).depth = r :=
    PerfectBinaryTreeVertex.depth_leftmostLeaf r
  have reach_fst : ∀ v : MeshOfTreesVertex r, v.1.1.depth = r →
      (meshOfTrees r).Reachable v anchor := by
    intro v ha
    obtain ⟨w₁⟩ := (connected_perfectBinaryTree r) v.1.2 (PerfectBinaryTreeVertex.leftmostLeaf r)
    obtain ⟨w₂⟩ := (connected_perfectBinaryTree r) v.1.1 (PerfectBinaryTreeVertex.leftmostLeaf r)
    have h1 : (meshOfTrees r).Reachable v
        ⟨(v.1.1, PerfectBinaryTreeVertex.leftmostLeaf r), Or.inl ha⟩ :=
      ⟨(w₁.map (motRowEmb v.1.1 ha).toHom).copy
        ((motRowEmb_toHom_apply v.1.1 ha v.1.2).trans (MeshOfTreesVertex.ext rfl))
        (motRowEmb_toHom_apply v.1.1 ha (PerfectBinaryTreeVertex.leftmostLeaf r))⟩
    have h2 : (meshOfTrees r).Reachable
        ⟨(v.1.1, PerfectBinaryTreeVertex.leftmostLeaf r), Or.inl ha⟩ anchor :=
      ⟨(w₂.map (motColEmb (PerfectBinaryTreeVertex.leftmostLeaf r) hL).toHom).copy
        ((motColEmb_toHom_apply (PerfectBinaryTreeVertex.leftmostLeaf r) hL v.1.1).trans
          (MeshOfTreesVertex.ext rfl))
        ((motColEmb_toHom_apply (PerfectBinaryTreeVertex.leftmostLeaf r) hL
          (PerfectBinaryTreeVertex.leftmostLeaf r)).trans
          (MeshOfTreesVertex.ext rfl))⟩
    exact h1.trans h2
  have hreach_anchor : ∀ v : MeshOfTreesVertex r, (meshOfTrees r).Reachable v anchor := by
    intro v
    rcases v.2 with ha | hb
    · exact reach_fst v ha
    · have hsw := reach_fst (motSwapIso r v) hb
      exact (motSwapIso r).reachable_iff.mp (by simpa [anchor] using hsw)
  exact ⟨fun u v ↦ (hreach_anchor u).trans (hreach_anchor v).symm⟩

/-- Walk-length lower bound in `meshOfTrees r` via the canonical embedding into
`(perfectBinaryTree r) □ (perfectBinaryTree r)`. -/
theorem dist_add_dist_le_length_meshOfTrees {r : ℕ} {u v : MeshOfTreesVertex r}
    (p : (meshOfTrees r).Walk u v) :
    (perfectBinaryTree r).dist u.1.1 v.1.1 + (perfectBinaryTree r).dist u.1.2 v.1.2 ≤ p.length := by
  let hom : meshOfTrees r →g (perfectBinaryTree r) □ (perfectBinaryTree r) :=
    ⟨MeshOfTreesVertex.val, fun h ↦ h⟩
  have hle := dist_le (p.map hom)
  have hlen : (p.map hom).length = p.length := Walk.length_map hom p
  rw [hlen, boxProd_dist (connected_perfectBinaryTree r) (connected_perfectBinaryTree r)]
    at hle
  exact hle

/-- Shortest-path distance lower bound in `meshOfTrees r` from `(perfectBinaryTree r) □
(perfectBinaryTree r)`. -/
theorem dist_boxProd_le_dist_meshOfTrees {r : ℕ} (u v : MeshOfTreesVertex r) :
    (perfectBinaryTree r).dist u.1.1 v.1.1 + (perfectBinaryTree r).dist u.1.2 v.1.2 ≤
      (meshOfTrees r).dist u v := by
  obtain ⟨p, hp⟩ := (connected_meshOfTrees r).exists_walk_length_eq_dist u v
  exact (dist_add_dist_le_length_meshOfTrees p).trans_eq hp

/-- Within a single row `a` (`a.depth = r`), distance in `meshOfTrees r` equals distance in
`perfectBinaryTree r`. -/
theorem dist_meshOfTrees_row {r : ℕ} {a y₁ y₂ : PerfectBinaryTreeVertex r} (ha : a.depth = r) :
    (meshOfTrees r).dist ⟨(a, y₁), Or.inl ha⟩ ⟨(a, y₂), Or.inl ha⟩ =
      (perfectBinaryTree r).dist y₁ y₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq⟩ := (connected_perfectBinaryTree r).exists_walk_length_eq_dist y₁ y₂
    have hle := dist_le ((q.map (motRowEmb a ha).toHom).copy
      (motRowEmb_toHom_apply a ha y₁) (motRowEmb_toHom_apply a ha y₂))
    rw [Walk.length_copy, Walk.length_map, hq] at hle
    exact hle
  · have hlb := dist_boxProd_le_dist_meshOfTrees
      (⟨(a, y₁), Or.inl ha⟩ : MeshOfTreesVertex r) ⟨(a, y₂), Or.inl ha⟩
    simpa using hlb

/-- Within a single column `b` (`b.depth = r`), distance in `meshOfTrees r` equals distance in
`perfectBinaryTree r` (via `Papers.arxiv_2109_09372.motSwapIso`). -/
theorem dist_meshOfTrees_col {r : ℕ} {x₁ x₂ b : PerfectBinaryTreeVertex r} (hb : b.depth = r) :
    (meshOfTrees r).dist ⟨(x₁, b), Or.inr hb⟩ ⟨(x₂, b), Or.inr hb⟩ =
      (perfectBinaryTree r).dist x₁ x₂ := by
  have hswap := (motSwapIso r).dist_eq
    (⟨(x₁, b), Or.inr hb⟩ : MeshOfTreesVertex r) ⟨(x₂, b), Or.inr hb⟩
  rw [← hswap]
  simp only [motSwapIso_apply]
  exact dist_meshOfTrees_row hb

end MeshOfTreesConstruction

/-! ### 3. The 8-Cycles and Red Cycle Vertices -/

section EightCycles

private lemma card_subtype_depth_eq {r d : ℕ} (hd : d ≤ r) :
    Fintype.card {v : PerfectBinaryTreeVertex r // v.depth = d} = 2 ^ d := by
  rw [Fintype.card_subtype]
  exact card_filter_depth_eq_perfectBinaryTreeVertex hd

/-- Index set of the $2^{2r - 2}$ vertex-disjoint $8$-cycles in `meshOfTrees r`: pairs of
support vertices at depth `r - 1` in `perfectBinaryTree r`. -/
abbrev MotCycleIndex (r : ℕ) : Type :=
  {s : PerfectBinaryTreeVertex r × PerfectBinaryTreeVertex r //
    s.1.depth = r - 1 ∧ s.2.depth = r - 1}

/-- For `1 ≤ r`, there are exactly `2 ^ (2 * r - 2)` $8$-cycle indices `MotCycleIndex r`. -/
theorem card_motCycleIndex {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (MotCycleIndex r) = 2 ^ (2 * r - 2) := by
  let e : MotCycleIndex r ≃
      {a : PerfectBinaryTreeVertex r // a.depth = r - 1} ×
        {b : PerfectBinaryTreeVertex r // b.depth = r - 1} :=
    { toFun := fun s ↦ (⟨s.1.1, s.2.1⟩, ⟨s.1.2, s.2.2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod,
    card_subtype_depth_eq (by omega : r - 1 ≤ r), ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

/-- Cyclic ordering `Fin 8 → MeshOfTreesVertex r` of the eight vertices in the $8$-cycle indexed
by `s : MotCycleIndex r`. -/
def motCycleVert {r : ℕ} (s : MotCycleIndex r) : Fin 8 → MeshOfTreesVertex r
  | 0 => ⟨(PerfectBinaryTreeVertex.leftChild s.1.1, PerfectBinaryTreeVertex.leftChild s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1)⟩
  | 1 => ⟨(PerfectBinaryTreeVertex.leftChild s.1.1, s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1)⟩
  | 2 => ⟨(PerfectBinaryTreeVertex.leftChild s.1.1, PerfectBinaryTreeVertex.rightChild s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1)⟩
  | 3 => ⟨(s.1.1, PerfectBinaryTreeVertex.rightChild s.1.2),
      Or.inr (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.2)⟩
  | 4 => ⟨(PerfectBinaryTreeVertex.rightChild s.1.1, PerfectBinaryTreeVertex.rightChild s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1)⟩
  | 5 => ⟨(PerfectBinaryTreeVertex.rightChild s.1.1, s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1)⟩
  | 6 => ⟨(PerfectBinaryTreeVertex.rightChild s.1.1, PerfectBinaryTreeVertex.leftChild s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1)⟩
  | 7 => ⟨(s.1.1, PerfectBinaryTreeVertex.leftChild s.1.2),
      Or.inr (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.2)⟩

/-- Definitional expansion of `Papers.arxiv_2109_09372.motCycleVert`. -/
theorem motCycleVert_def {r : ℕ} (s : MotCycleIndex r) (i : Fin 8) :
    motCycleVert s i =
      match i with
      | 0 => ⟨(PerfectBinaryTreeVertex.leftChild s.1.1, PerfectBinaryTreeVertex.leftChild s.1.2),
          Or.inl (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1)⟩
      | 1 => ⟨(PerfectBinaryTreeVertex.leftChild s.1.1, s.1.2),
          Or.inl (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1)⟩
      | 2 => ⟨(PerfectBinaryTreeVertex.leftChild s.1.1, PerfectBinaryTreeVertex.rightChild s.1.2),
          Or.inl (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1)⟩
      | 3 => ⟨(s.1.1, PerfectBinaryTreeVertex.rightChild s.1.2),
          Or.inr (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.2)⟩
      | 4 => ⟨(PerfectBinaryTreeVertex.rightChild s.1.1, PerfectBinaryTreeVertex.rightChild s.1.2),
          Or.inl (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1)⟩
      | 5 => ⟨(PerfectBinaryTreeVertex.rightChild s.1.1, s.1.2),
          Or.inl (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1)⟩
      | 6 => ⟨(PerfectBinaryTreeVertex.rightChild s.1.1, PerfectBinaryTreeVertex.leftChild s.1.2),
          Or.inl (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1)⟩
      | 7 => ⟨(s.1.1, PerfectBinaryTreeVertex.leftChild s.1.2),
          Or.inr (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.2)⟩ := by
  fin_cases i <;> rfl

@[simp] theorem motCycleVert_zero {r : ℕ} (s : MotCycleIndex r) : motCycleVert s 0 =
    ⟨(PerfectBinaryTreeVertex.leftChild s.1.1, PerfectBinaryTreeVertex.leftChild s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1)⟩ := rfl
@[simp] theorem motCycleVert_one {r : ℕ} (s : MotCycleIndex r) : motCycleVert s 1 =
    ⟨(PerfectBinaryTreeVertex.leftChild s.1.1, s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1)⟩ := rfl
@[simp] theorem motCycleVert_two {r : ℕ} (s : MotCycleIndex r) : motCycleVert s 2 =
    ⟨(PerfectBinaryTreeVertex.leftChild s.1.1, PerfectBinaryTreeVertex.rightChild s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1)⟩ := rfl
@[simp] theorem motCycleVert_three {r : ℕ} (s : MotCycleIndex r) : motCycleVert s 3 =
    ⟨(s.1.1, PerfectBinaryTreeVertex.rightChild s.1.2),
      Or.inr (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.2)⟩ := rfl
@[simp] theorem motCycleVert_four {r : ℕ} (s : MotCycleIndex r) : motCycleVert s 4 =
    ⟨(PerfectBinaryTreeVertex.rightChild s.1.1, PerfectBinaryTreeVertex.rightChild s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1)⟩ := rfl
@[simp] theorem motCycleVert_five {r : ℕ} (s : MotCycleIndex r) : motCycleVert s 5 =
    ⟨(PerfectBinaryTreeVertex.rightChild s.1.1, s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1)⟩ := rfl
@[simp] theorem motCycleVert_six {r : ℕ} (s : MotCycleIndex r) : motCycleVert s 6 =
    ⟨(PerfectBinaryTreeVertex.rightChild s.1.1, PerfectBinaryTreeVertex.leftChild s.1.2),
      Or.inl (PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1)⟩ := rfl
@[simp] theorem motCycleVert_seven {r : ℕ} (s : MotCycleIndex r) : motCycleVert s 7 =
    ⟨(s.1.1, PerfectBinaryTreeVertex.leftChild s.1.2),
      Or.inr (PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.2)⟩ := rfl

private lemma fin_three_child_inj {r : ℕ} {x : PerfectBinaryTreeVertex r} (hx : x.depth < r) :
    Function.Injective (fun t : Fin 3 ↦ match t with
      | 0 => PerfectBinaryTreeVertex.leftChild x
      | 1 => x
      | 2 => PerfectBinaryTreeVertex.rightChild x) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp only at hab
  all_goals first
    | rfl
    | exact absurd hab (PerfectBinaryTreeVertex.leftChild_ne_self hx)
    | exact absurd hab.symm (PerfectBinaryTreeVertex.leftChild_ne_self hx)
    | exact absurd hab (PerfectBinaryTreeVertex.rightChild_ne_self hx)
    | exact absurd hab.symm (PerfectBinaryTreeVertex.rightChild_ne_self hx)
    | exact absurd hab (PerfectBinaryTreeVertex.leftChild_ne_rightChild hx)
    | exact absurd hab.symm (PerfectBinaryTreeVertex.leftChild_ne_rightChild hx)

/-- For `1 ≤ r`, the eight vertices `motCycleVert s 0, ..., motCycleVert s 7` are pairwise
distinct. -/
theorem motCycleVert_injective {r : ℕ} (hr : 1 ≤ r) (s : MotCycleIndex r) :
    Function.Injective (motCycleVert s) := by
  have ha : s.1.1.depth < r := by have := s.2.1; omega
  have hb : s.1.2.depth < r := by have := s.2.2; omega
  let fa : Fin 3 → PerfectBinaryTreeVertex r := fun
    | 0 => PerfectBinaryTreeVertex.leftChild s.1.1
    | 1 => s.1.1
    | 2 => PerfectBinaryTreeVertex.rightChild s.1.1
  let fb : Fin 3 → PerfectBinaryTreeVertex r := fun
    | 0 => PerfectBinaryTreeVertex.leftChild s.1.2
    | 1 => s.1.2
    | 2 => PerfectBinaryTreeVertex.rightChild s.1.2
  let code : Fin 8 → Fin 3 × Fin 3
    | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (1, 2)
    | 4 => (2, 2) | 5 => (2, 1) | 6 => (2, 0) | 7 => (1, 0)
  have hcode_inj : Function.Injective code := by decide
  intro i j hij
  have h1 : fa (code i).1 = fa (code j).1 := by
    have := congrArg (fun z : MeshOfTreesVertex r ↦ z.1.1) hij
    fin_cases i <;> fin_cases j <;> exact this
  have h2 : fb (code i).2 = fb (code j).2 := by
    have := congrArg (fun z : MeshOfTreesVertex r ↦ z.1.2) hij
    fin_cases i <;> fin_cases j <;> exact this
  exact hcode_inj (Prod.ext (fin_three_child_inj ha h1) (fin_three_child_inj hb h2))

/-- Consecutive vertices along `motCycleVert s` are adjacent in `meshOfTrees r` when `1 ≤ r`. -/
theorem adj_motCycleVert {r : ℕ} (hr : 1 ≤ r) (s : MotCycleIndex r) (i : Fin 8) :
    (meshOfTrees r).Adj (motCycleVert s i) (motCycleVert s (i + 1)) := by
  have ha : s.1.1.depth < r := by have := s.2.1; omega
  have hb : s.1.2.depth < r := by have := s.2.2; omega
  fin_cases i <;> simp only [motCycleVert, meshOfTrees_adj]
  · exact Or.inr ⟨(PerfectBinaryTreeVertex.adj_leftChild hb).symm, rfl⟩
  · exact Or.inr ⟨PerfectBinaryTreeVertex.adj_rightChild hb, rfl⟩
  · exact Or.inl ⟨(PerfectBinaryTreeVertex.adj_leftChild ha).symm, rfl⟩
  · exact Or.inl ⟨PerfectBinaryTreeVertex.adj_rightChild ha, rfl⟩
  · exact Or.inr ⟨(PerfectBinaryTreeVertex.adj_rightChild hb).symm, rfl⟩
  · exact Or.inr ⟨PerfectBinaryTreeVertex.adj_leftChild hb, rfl⟩
  · exact Or.inl ⟨(PerfectBinaryTreeVertex.adj_rightChild ha).symm, rfl⟩
  · exact Or.inl ⟨PerfectBinaryTreeVertex.adj_leftChild ha, rfl⟩

/-- The finite set of eight vertices forming the $8$-cycle of `meshOfTrees r` indexed by
`s : MotCycleIndex r`. -/
def motEightCycleVerts (r : ℕ) (s : MotCycleIndex r) : Finset (MeshOfTreesVertex r) :=
  { motCycleVert s 0, motCycleVert s 1, motCycleVert s 2, motCycleVert s 3,
    motCycleVert s 4, motCycleVert s 5, motCycleVert s 6, motCycleVert s 7 }

/-- Definitional expansion of `Papers.arxiv_2109_09372.motEightCycleVerts`. -/
theorem motEightCycleVerts_def (r : ℕ) (s : MotCycleIndex r) :
    motEightCycleVerts r s =
      { motCycleVert s 0, motCycleVert s 1, motCycleVert s 2, motCycleVert s 3,
        motCycleVert s 4, motCycleVert s 5, motCycleVert s 6, motCycleVert s 7 } := rfl

/-- Membership characterization for `Papers.arxiv_2109_09372.motEightCycleVerts`. -/
@[simp] theorem mem_motEightCycleVerts {r : ℕ} {s : MotCycleIndex r}
    {z : MeshOfTreesVertex r} :
    z ∈ motEightCycleVerts r s ↔ ∃ i : Fin 8, motCycleVert s i = z := by
  simp only [motEightCycleVerts, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩

/-- For `1 ≤ r`, `motEightCycleVerts r s` has cardinality `8`. -/
theorem card_motEightCycleVerts {r : ℕ} (hr : 1 ≤ r) (s : MotCycleIndex r) :
    (motEightCycleVerts r s).card = 8 := by
  have heq : motEightCycleVerts r s = Finset.univ.image (motCycleVert s) := by
    ext z; simp [eq_comm]
  rw [heq, Finset.card_image_of_injective _ (motCycleVert_injective hr s),
    Finset.card_univ, Fintype.card_fin]

/-- Explicit closed walk of length `8` traversing the $8$-cycle `motEightCycleVerts r s`. -/
def motEightCycleWalk {r : ℕ} (hr : 1 ≤ r) (s : MotCycleIndex r) :
    (meshOfTrees r).Walk (motCycleVert s 0) (motCycleVert s 0) :=
  Walk.cons (adj_motCycleVert hr s 0)
    (Walk.cons (adj_motCycleVert hr s 1)
    (Walk.cons (adj_motCycleVert hr s 2)
    (Walk.cons (adj_motCycleVert hr s 3)
    (Walk.cons (adj_motCycleVert hr s 4)
    (Walk.cons (adj_motCycleVert hr s 5)
    (Walk.cons (adj_motCycleVert hr s 6)
    (Walk.cons (adj_motCycleVert hr s 7) Walk.nil)))))))

/-- Definitional expansion of `Papers.arxiv_2109_09372.motEightCycleWalk`. -/
theorem motEightCycleWalk_def {r : ℕ} (hr : 1 ≤ r) (s : MotCycleIndex r) :
    motEightCycleWalk hr s =
      Walk.cons (adj_motCycleVert hr s 0) (Walk.cons (adj_motCycleVert hr s 1)
      (Walk.cons (adj_motCycleVert hr s 2) (Walk.cons (adj_motCycleVert hr s 3)
      (Walk.cons (adj_motCycleVert hr s 4) (Walk.cons (adj_motCycleVert hr s 5)
      (Walk.cons (adj_motCycleVert hr s 6) (Walk.cons (adj_motCycleVert hr s 7) Walk.nil))))))) :=
  rfl

/-- The walk `motEightCycleWalk hr s` has length `8`. -/
@[simp] theorem length_motEightCycleWalk {r : ℕ} (hr : 1 ≤ r) (s : MotCycleIndex r) :
    (motEightCycleWalk hr s).length = 8 := rfl

/-- The walk `motEightCycleWalk hr s` is a graph cycle of length `8`. -/
theorem motEightCycleWalk_isCycle {r : ℕ} (hr : 1 ≤ r) (s : MotCycleIndex r) :
    (motEightCycleWalk hr s).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by rw [length_motEightCycleWalk]; omega⟩
  rw [Walk.isPath_def]
  change (([1, 2, 3, 4, 5, 6, 7, 0] : List (Fin 8)).map (motCycleVert s)).Nodup
  exact List.Nodup.map (motCycleVert_injective hr s) (by decide)

private lemma motCycle_center_eq {r : ℕ} (hr : 1 ≤ r) (s : MotCycleIndex r)
    {z : MeshOfTreesVertex r} (hz : z ∈ motEightCycleVerts r s) :
    (if z.1.1.depth = r then z.1.1.parent else z.1.1) = s.1.1 ∧
      (if z.1.2.depth = r then z.1.2.parent else z.1.2) = s.1.2 := by
  have ha : s.1.1.depth < r := by have := s.2.1; omega
  have hb : s.1.2.depth < r := by have := s.2.2; omega
  have haL := PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1
  have haR := PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1
  have hbL := PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.2
  have hbR := PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.2
  have hane : s.1.1.depth ≠ r := by omega
  have hbne : s.1.2.depth ≠ r := by omega
  obtain ⟨i, rfl⟩ := mem_motEightCycleVerts.mp hz
  fin_cases i <;>
    simp [ha, hb, haL, haR, hbL, hbR, hane, hbne, PerfectBinaryTreeVertex.parent_leftChild,
      PerfectBinaryTreeVertex.parent_rightChild]

/-- Distinct indices `s₁ ≠ s₂` yield vertex-disjoint $8$-cycles `motEightCycleVerts r s₁` and
`motEightCycleVerts r s₂`. -/
theorem disjoint_motEightCycleVerts {r : ℕ} (hr : 1 ≤ r) {s₁ s₂ : MotCycleIndex r}
    (hne : s₁ ≠ s₂) :
    Disjoint (motEightCycleVerts r s₁) (motEightCycleVerts r s₂) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have hc1 := motCycle_center_eq hr s₁ hz1
  have hc2 := motCycle_center_eq hr s₂ hz2
  exact hne (Subtype.ext (Prod.ext (hc1.1.symm.trans hc2.1) (hc1.2.symm.trans hc2.2)))

/-- The finset of all red vertices lying in $8$-cycles of `meshOfTrees r` (`a.depth = r` and
`b.depth = r - 1`). -/
def motRedCycleVerts (r : ℕ) : Finset (MeshOfTreesVertex r) :=
  Finset.univ.filter fun v : MeshOfTreesVertex r ↦
    v.1.1.depth = r ∧ v.1.2.depth = r - 1

/-- Definitional expansion of `Papers.arxiv_2109_09372.motRedCycleVerts`. -/
theorem motRedCycleVerts_def (r : ℕ) :
    motRedCycleVerts r =
      Finset.univ.filter fun v : MeshOfTreesVertex r ↦
        v.1.1.depth = r ∧ v.1.2.depth = r - 1 := rfl

/-- Membership characterization for `Papers.arxiv_2109_09372.motRedCycleVerts`. -/
@[simp] theorem mem_motRedCycleVerts {r : ℕ} (v : MeshOfTreesVertex r) :
    v ∈ motRedCycleVerts r ↔ v.1.1.depth = r ∧ v.1.2.depth = r - 1 := by
  simp [motRedCycleVerts]

/-- For `1 ≤ r`, any red vertex belonging to an $8$-cycle `motEightCycleVerts r s` lies in
`motRedCycleVerts r`. -/
theorem mem_motRedCycleVerts_of_isMotRed_mem_motEightCycleVerts {r : ℕ} (hr : 1 ≤ r)
    {s : MotCycleIndex r} {v : MeshOfTreesVertex r} (hred : IsMotRed v)
    (hv : v ∈ motEightCycleVerts r s) :
    v ∈ motRedCycleVerts r := by
  have hc := motCycle_center_eq hr s hv
  rw [isMotRed_iff] at hred
  have hne : v.1.2.depth ≠ r := by omega
  simp only [hne, ↓reduceIte] at hc
  rw [mem_motRedCycleVerts]
  exact ⟨hred.1, hc.2 ▸ s.2.2⟩

/-- For `1 ≤ r`, `motRedCycleVerts r` has cardinality `2 ^ (2 * r - 1)`. -/
theorem card_motRedCycleVerts {r : ℕ} (hr : 1 ≤ r) :
    (motRedCycleVerts r).card = 2 ^ (2 * r - 1) := by
  let e : {v : MeshOfTreesVertex r // v ∈ motRedCycleVerts r} ≃
      {a : PerfectBinaryTreeVertex r // a.depth = r} ×
        {b : PerfectBinaryTreeVertex r // b.depth = r - 1} :=
    { toFun := fun v ↦
        (⟨v.1.1.1, (mem_motRedCycleVerts v.1).mp v.2 |>.1⟩,
          ⟨v.1.1.2, (mem_motRedCycleVerts v.1).mp v.2 |>.2⟩)
      invFun := fun p ↦
        ⟨⟨(p.1.1, p.2.1), Or.inl p.1.2⟩,
          (mem_motRedCycleVerts _).mpr ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod,
    card_subtype_depth_eq le_rfl, card_subtype_depth_eq (by omega : r - 1 ≤ r), ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

end EightCycles

/-! ### 4. Direction-Switching Lemma (Lemma 3.3) and Exact Transversal Number (Theorem 3.4) -/

section LMotAndTMoT

private lemma adj_perfectBinaryTree_depth_succ {h : ℕ} {a b : PerfectBinaryTreeVertex h}
    (hadj : (perfectBinaryTree h).Adj a b) :
    b.depth = a.depth + 1 ∨ a.depth = b.depth + 1 := by
  induction h with
  | zero => simp only [perfectBinaryTree_zero, bot_adj] at hadj
  | succ h ih =>
    match a, b with
    | .root, .left u =>
      rcases perfectBinaryTree_adj_root_iff.mp hadj with hL | hR
      · obtain rfl := PerfectBinaryTreeVertex.left.inj hL; simp
      · cases hR
    | .root, .right u =>
      rcases perfectBinaryTree_adj_root_iff.mp hadj with hL | hR
      · cases hL
      · obtain rfl := PerfectBinaryTreeVertex.right.inj hR; simp
    | .left u, .root => rw [perfectBinaryTree_adj_left_root] at hadj; subst hadj; simp
    | .right u, .root => rw [perfectBinaryTree_adj_right_root] at hadj; subst hadj; simp
    | .left u, .left v => simpa using ih ((perfectBinaryTree_adj_left_left).mp hadj)
    | .right u, .right v => simpa using ih ((perfectBinaryTree_adj_right_right).mp hadj)
    | .root, .root | .left _, .right _ | .right _, .left _ =>
      exact False.elim ((by simp : ¬ (perfectBinaryTree _).Adj _ _) hadj)

private lemma adj_perfectBinaryTree_lt_depth {h : ℕ} {a b : PerfectBinaryTreeVertex h}
    (hadj : (perfectBinaryTree h).Adj a b) : a.depth < h ∨ b.depth < h := by
  have ha := @PerfectBinaryTreeVertex.depth_le _ a
  have hb := @PerfectBinaryTreeVertex.depth_le _ b
  rcases adj_perfectBinaryTree_depth_succ hadj with h1 | h2 <;> omega

private lemma adj_meshOfTrees_row_or_col {r : ℕ} {x y : MeshOfTreesVertex r}
    (hxy : (meshOfTrees r).Adj x y) :
    (x.1.1 = y.1.1 ∧ (perfectBinaryTree r).Adj x.1.2 y.1.2 ∧ x.1.1.depth = r) ∨
      (x.1.2 = y.1.2 ∧ (perfectBinaryTree r).Adj x.1.1 y.1.1 ∧ x.1.2.depth = r) := by
  rcases meshOfTrees_adj.mp hxy with ⟨hadj, h2⟩ | ⟨hadj, h1⟩
  · refine Or.inr ⟨h2, hadj, ?_⟩
    rcases adj_perfectBinaryTree_lt_depth hadj with hxlt | hylt
    · exact x.2.resolve_left (by omega)
    · rw [h2]; exact y.2.resolve_left (by omega)
  · refine Or.inl ⟨h1, hadj, ?_⟩
    rcases adj_perfectBinaryTree_lt_depth hadj with hxlt | hylt
    · exact x.2.resolve_right (by omega)
    · rw [h1]; exact y.2.resolve_right (by omega)

/-- For `1 ≤ r`, no maximal geodesic of `meshOfTrees r` lies in a single row tree (`u.1.1 = v.1.1`
with `u.1.1.depth = r`). -/
theorem not_isMaximalGeodesic_of_fst_eq_of_depth_eq {r : ℕ} (hr : 1 ≤ r)
    {u v : MeshOfTreesVertex r} (huv : u.1.1 = v.1.1) (ha : u.1.1.depth = r)
    (p : (meshOfTrees r).Walk u v) :
    ¬ p.IsMaximalGeodesic := by
  intro hp
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  have hv_eq : v = ⟨(u.1.1, v.1.2), Or.inl ha⟩ := MeshOfTreesVertex.ext (Prod.ext huv.symm rfl)
  have hdist_uv : (meshOfTrees r).dist u v = (perfectBinaryTree r).dist u.1.2 v.1.2 := by
    have hu_eq : u = ⟨(u.1.1, u.1.2), Or.inl ha⟩ := MeshOfTreesVertex.ext rfl
    rw [hu_eq, hv_eq, dist_meshOfTrees_row ha]
  by_cases hb : u.1.2.depth = r
  · have haroot : u.1.1 ≠ .root := fun hr0 ↦ by
      rw [hr0, PerfectBinaryTreeVertex.depth_root] at ha; omega
    have hadj_a : (perfectBinaryTree r).Adj u.1.1.parent u.1.1 :=
      (PerfectBinaryTreeVertex.adj_parent_of_ne_root haroot).symm
    let u' : MeshOfTreesVertex r := ⟨(u.1.1.parent, u.1.2), Or.inr hb⟩
    have hle := hfa.2.1 u' (meshOfTrees_adj.mpr (Or.inl ⟨hadj_a, rfl⟩))
    have hlb := dist_boxProd_le_dist_meshOfTrees u' v
    have hda : (perfectBinaryTree r).dist u'.1.1 v.1.1 = 1 := by
      change (perfectBinaryTree r).dist u.1.1.parent v.1.1 = 1
      rw [← huv]; exact dist_eq_one_iff_adj.mpr hadj_a
    have hdu' : (perfectBinaryTree r).dist u'.1.2 v.1.2 = (perfectBinaryTree r).dist u.1.2 v.1.2 :=
      rfl
    rw [hda, hdu', ← hdist_uv] at hlb; omega
  · have hlt : u.1.2.depth < r :=
      Nat.lt_of_le_of_ne (@PerfectBinaryTreeVertex.depth_le _ u.1.2) hb
    have hdeg2 : 2 ≤ (perfectBinaryTree r).degree u.1.2 := by
      by_cases hb0 : u.1.2.depth = 0
      · rw [PerfectBinaryTreeVertex.depth_eq_zero_iff.mp hb0, degree_perfectBinaryTree_root]
        split_ifs <;> omega
      · have h3 := (degree_perfectBinaryTree_eq_three_iff hr).mpr ⟨Nat.pos_of_ne_zero hb0, hlt⟩
        omega
    obtain ⟨w, hw, hdw⟩ :=
      PaperLib.SimpleGraph.IsTree.exists_adj_dist_eq_add_one_of_two_le_degree
        (isTree_perfectBinaryTree r) hdeg2 v.1.2
    let u' : MeshOfTreesVertex r := ⟨(u.1.1, w), Or.inl ha⟩
    have hle := hfa.2.1 u' (meshOfTrees_adj.mpr (Or.inr ⟨hw.symm, rfl⟩))
    have hdist_u'v : (meshOfTrees r).dist u' v = (perfectBinaryTree r).dist w v.1.2 := by
      rw [hv_eq]; exact dist_meshOfTrees_row ha
    rw [hdist_u'v, hdist_uv, hdw] at hle; omega

/-- For `1 ≤ r`, no maximal geodesic of `meshOfTrees r` lies in a single column tree
(`u.1.2 = v.1.2` with `u.1.2.depth = r`). -/
theorem not_isMaximalGeodesic_of_snd_eq_of_depth_eq {r : ℕ} (hr : 1 ≤ r)
    {u v : MeshOfTreesVertex r} (huv : u.1.2 = v.1.2) (hb : u.1.2.depth = r)
    (p : (meshOfTrees r).Walk u v) :
    ¬ p.IsMaximalGeodesic := fun hp ↦
  not_isMaximalGeodesic_of_fst_eq_of_depth_eq hr huv hb
    (p.map (motSwapIso r).toHom) (hp.map_iso (motSwapIso r))

private lemma exists_switch_of_ne {n : ℕ} (f : ℕ → Bool) {i₁ i₂ : ℕ}
    (h1 : i₁ < n) (h2 : i₂ < n) (hne : f i₁ ≠ f i₂) :
    ∃ i : ℕ, i + 1 < n ∧ f i ≠ f (i + 1) := by
  by_contra hnone; push Not at hnone
  have hconst : ∀ k, k < n → f k = f 0 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih => exact (hnone k hk).symm.trans (ih (by omega))
  exact hne ((hconst i₁ h1).trans (hconst i₂ h2).symm)

private lemma pos_length_of_isMaximalGeodesic_meshOfTrees {r : ℕ} (hr : 1 ≤ r)
    {u v : MeshOfTreesVertex r} {p : (meshOfTrees r).Walk u v} (hp : p.IsMaximalGeodesic) :
    0 < p.length := by
  by_contra hlen; have hlen0 : p.length = 0 := by omega
  cases p with
  | nil =>
    have hfa := (Walk.isMaximalGeodesic_iff_forall_adj (Walk.nil : (meshOfTrees r).Walk u u)).mp hp
    have hnt : Nontrivial (MeshOfTreesVertex r) :=
      ⟨⟨⟨(PerfectBinaryTreeVertex.leftmostLeaf r, .root),
            Or.inl (PerfectBinaryTreeVertex.depth_leftmostLeaf r)⟩,
        ⟨(PerfectBinaryTreeVertex.rightmostLeaf r, .root),
            Or.inl (PerfectBinaryTreeVertex.depth_rightmostLeaf r)⟩,
        fun h ↦ by
          have hdist := congrArg (fun x ↦ (perfectBinaryTree r).dist
            (PerfectBinaryTreeVertex.leftmostLeaf r) x)
            (congrArg (fun z : MeshOfTreesVertex r ↦ z.1.1) h)
          simp only [dist_self, dist_perfectBinaryTree_leftmostLeaf_rightmostLeaf] at hdist; omega⟩⟩
    obtain ⟨w, hw⟩ := exists_ne u
    obtain ⟨q, -⟩ := (connected_meshOfTrees r).exists_walk_length_eq_dist u w
    have hadj : (meshOfTrees r).Adj q.snd u := (q.adj_snd (Walk.not_nil_of_ne hw.symm)).symm
    have hle := hfa.2.1 q.snd hadj
    rw [dist_eq_one_iff_adj.mpr hadj, dist_self] at hle; omega
  | cons _ _ => simp at hlen0

private lemma exists_row_step_of_isMaximalGeodesic {r : ℕ} (hr : 1 ≤ r)
    {u v : MeshOfTreesVertex r} {p : (meshOfTrees r).Walk u v} (hp : p.IsMaximalGeodesic) :
    ∃ i < p.length, (p.getVert i).1.1 = (p.getVert (i + 1)).1.1 := by
  have hpos := pos_length_of_isMaximalGeodesic_meshOfTrees hr hp
  by_contra hno_row; push Not at hno_row
  have hsnd : ∀ k ≤ p.length, (p.getVert k).1.2 = u.1.2 ∧
      (k < p.length → (p.getVert k).1.2.depth = r) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by rw [Walk.getVert_zero], fun h0 ↦ ?_⟩
      rcases adj_meshOfTrees_row_or_col (p.adj_getVert_succ h0) with hrow | hcol
      · exact absurd hrow.1 (hno_row 0 h0)
      · exact hcol.2.2
    | succ k ih =>
      obtain ⟨hk_eq, _⟩ := ih (by omega)
      have heq_k : (p.getVert (k + 1)).1.2 = (p.getVert k).1.2 := by
        rcases adj_meshOfTrees_row_or_col (p.adj_getVert_succ hk) with hrow | hcol
        · exact absurd hrow.1 (hno_row k hk)
        · exact hcol.1.symm
      refine ⟨heq_k.trans hk_eq, fun hlt ↦ ?_⟩
      rcases adj_meshOfTrees_row_or_col (p.adj_getVert_succ hlt) with hrow | hcol
      · exact absurd hrow.1 (hno_row (k + 1) hlt)
      · exact hcol.2.2
  have hvu : u.1.2 = v.1.2 := by
    have hlast := (hsnd p.length le_rfl).1; rw [Walk.getVert_length] at hlast; exact hlast.symm
  have hb : u.1.2.depth = r := by
    have h0 := (hsnd 0 (Nat.zero_le _)).2 hpos; rw [Walk.getVert_zero] at h0; exact h0
  exact not_isMaximalGeodesic_of_snd_eq_of_depth_eq hr hvu hb p hp

private lemma row_and_col_step_of_isMaximalGeodesic {r : ℕ} (hr : 1 ≤ r)
    {u v : MeshOfTreesVertex r} {p : (meshOfTrees r).Walk u v} (hp : p.IsMaximalGeodesic) :
    (∃ i < p.length, (p.getVert i).1.1 = (p.getVert (i + 1)).1.1) ∧
      (∃ j < p.length, (p.getVert j).1.1 ≠ (p.getVert (j + 1)).1.1) := by
  refine ⟨exists_row_step_of_isMaximalGeodesic hr hp, ?_⟩
  obtain ⟨j, hj, hsw⟩ := exists_row_step_of_isMaximalGeodesic hr (hp.map_iso (motSwapIso r))
  rw [Walk.length_map] at hj
  rw [Walk.getVert_map, Walk.getVert_map] at hsw
  change (motSwapIso r (p.getVert j)).1.1 = (motSwapIso r (p.getVert (j + 1))).1.1 at hsw
  rw [motSwapIso_apply, motSwapIso_apply] at hsw
  refine ⟨j, hj, fun heq ↦ ?_⟩
  rcases adj_meshOfTrees_row_or_col (p.adj_getVert_succ hj) with hrow | hcol
  · exact hrow.2.1.ne hsw
  · exact hcol.2.1.ne heq

private lemma red_blue_corner_of_switch {r : ℕ} (hr : 1 ≤ r)
    {w yRow yCol : MeshOfTreesVertex r}
    (hrow : (meshOfTrees r).Adj w yRow ∧ w.1.1 = yRow.1.1)
    (hcol : (meshOfTrees r).Adj w yCol ∧ w.1.2 = yCol.1.2) :
    ∃ s : MotCycleIndex r,
      (IsMotRed yRow ∧ yRow ∈ motEightCycleVerts r s) ∧
      (IsMotBlue yCol ∧ yCol ∈ motEightCycleVerts r s) := by
  have hrow_adj : (perfectBinaryTree r).Adj w.1.2 yRow.1.2 ∧ w.1.1.depth = r := by
    rcases adj_meshOfTrees_row_or_col hrow.1 with h | h
    · exact ⟨h.2.1, h.2.2⟩
    · exact False.elim (h.2.1.ne hrow.2)
  have hcol_adj : (perfectBinaryTree r).Adj w.1.1 yCol.1.1 ∧ w.1.2.depth = r := by
    rcases adj_meshOfTrees_row_or_col hcol.1 with h | h
    · exact False.elim (h.2.1.ne hcol.2)
    · exact ⟨h.2.1, h.2.2⟩
  have ha := hrow_adj.2; have hb := hcol_adj.2
  have haroot : w.1.1 ≠ .root := fun hr0 ↦ by
    rw [hr0, PerfectBinaryTreeVertex.depth_root] at ha; omega
  have hbroot : w.1.2 ≠ .root := fun hr0 ↦ by
    rw [hr0, PerfectBinaryTreeVertex.depth_root] at hb; omega
  obtain ⟨_, _, ha_uniq⟩ :=
    degree_eq_one_iff_existsUnique_adj.mp ((degree_perfectBinaryTree_eq_one_iff hr).mpr ha)
  obtain ⟨_, _, hb_uniq⟩ :=
    degree_eq_one_iff_existsUnique_adj.mp ((degree_perfectBinaryTree_eq_one_iff hr).mpr hb)
  have hyCol_fst : yCol.1.1 = w.1.1.parent :=
    (ha_uniq yCol.1.1 hcol_adj.1).trans
      (ha_uniq w.1.1.parent (PerfectBinaryTreeVertex.adj_parent_of_ne_root haroot)).symm
  have hyRow_snd : yRow.1.2 = w.1.2.parent :=
    (hb_uniq yRow.1.2 hrow_adj.1).trans
      (hb_uniq w.1.2.parent (PerfectBinaryTreeVertex.adj_parent_of_ne_root hbroot)).symm
  let s : MotCycleIndex r :=
    ⟨(w.1.1.parent, w.1.2.parent),
      ⟨by rw [PerfectBinaryTreeVertex.depth_parent_of_ne_root haroot, ha],
        by rw [PerfectBinaryTreeVertex.depth_parent_of_ne_root hbroot, hb]⟩⟩
  refine ⟨s, ⟨⟨hrow.2 ▸ ha, ?_⟩, ?_⟩, ⟨⟨?_, hcol.2 ▸ hb⟩, ?_⟩⟩
  · rw [hyRow_snd, PerfectBinaryTreeVertex.depth_parent_of_ne_root hbroot, hb]; omega
  · rcases PerfectBinaryTreeVertex.eq_leftChild_or_rightChild_of_ne_root haroot with haL | haR
    · exact mem_motEightCycleVerts.mpr
        ⟨1, MeshOfTreesVertex.ext (Prod.ext (haL.symm.trans hrow.2) hyRow_snd.symm)⟩
    · exact mem_motEightCycleVerts.mpr
        ⟨5, MeshOfTreesVertex.ext (Prod.ext (haR.symm.trans hrow.2) hyRow_snd.symm)⟩
  · rw [hyCol_fst, PerfectBinaryTreeVertex.depth_parent_of_ne_root haroot, ha]; omega
  · rcases PerfectBinaryTreeVertex.eq_leftChild_or_rightChild_of_ne_root hbroot with hbL | hbR
    · exact mem_motEightCycleVerts.mpr
        ⟨7, MeshOfTreesVertex.ext (Prod.ext hyCol_fst.symm (hbL.symm.trans hcol.2))⟩
    · exact mem_motEightCycleVerts.mpr
        ⟨3, MeshOfTreesVertex.ext (Prod.ext hyCol_fst.symm (hbR.symm.trans hcol.2))⟩

/-- Every maximal geodesic of `meshOfTrees r` (`1 ≤ r`) passes through at least one red vertex
and at least one blue vertex of a common $8$-cycle `motEightCycleVerts r s`. -/
theorem lmot {r : ℕ} (hr : 1 ≤ r) {u v : MeshOfTreesVertex r}
    (p : (meshOfTrees r).Walk u v) (hp : p.IsMaximalGeodesic) :
    ∃ s : MotCycleIndex r,
      (∃ red ∈ p.support, IsMotRed red ∧ red ∈ motEightCycleVerts r s) ∧
      (∃ blue ∈ p.support, IsMotBlue blue ∧ blue ∈ motEightCycleVerts r s) := by
  classical
  obtain ⟨⟨i₁, hi₁, hrow₁⟩, ⟨i₂, hi₂, hcol₂⟩⟩ := row_and_col_step_of_isMaximalGeodesic hr hp
  let f : ℕ → Bool := fun k ↦ decide ((p.getVert k).1.1 = (p.getVert (k + 1)).1.1)
  have hf1 : f i₁ = true := decide_eq_true hrow₁
  have hf2 : f i₂ = false := decide_eq_false hcol₂
  obtain ⟨i, hi, hsw⟩ := exists_switch_of_ne f hi₁ hi₂ (by rw [hf1, hf2]; decide)
  have hadj1 : (meshOfTrees r).Adj (p.getVert (i + 1)) (p.getVert i) :=
    (p.adj_getVert_succ (by omega)).symm
  have hadj2 : (meshOfTrees r).Adj (p.getVert (i + 1)) (p.getVert (i + 2)) :=
    p.adj_getVert_succ hi
  by_cases hfi : f i = true
  · have hfi1 : f (i + 1) = false := by revert hsw; cases f (i + 1) <;> simp [hfi]
    have hcol_eq : (p.getVert (i + 1)).1.2 = (p.getVert (i + 2)).1.2 := by
      rcases adj_meshOfTrees_row_or_col hadj2 with hrow | hcol
      · exact absurd hrow.1 (of_decide_eq_false hfi1)
      · exact hcol.1
    obtain ⟨s, hred, hblue⟩ :=
      red_blue_corner_of_switch hr ⟨hadj1, (of_decide_eq_true hfi).symm⟩ ⟨hadj2, hcol_eq⟩
    exact ⟨s, ⟨_, p.getVert_mem_support i, hred⟩, ⟨_, p.getVert_mem_support (i + 2), hblue⟩⟩
  · have hfi_f : f i = false := Bool.eq_false_iff.mpr hfi
    have hfi1 : f (i + 1) = true := by revert hsw; cases f (i + 1) <;> simp [hfi_f]
    have hcol_eq : (p.getVert (i + 1)).1.2 = (p.getVert i).1.2 := by
      rcases adj_meshOfTrees_row_or_col hadj1 with hrow | hcol
      · exact absurd hrow.1.symm (of_decide_eq_false hfi_f)
      · exact hcol.1
    obtain ⟨s, hred, hblue⟩ :=
      red_blue_corner_of_switch hr ⟨hadj2, of_decide_eq_true hfi1⟩ ⟨hadj1, hcol_eq⟩
    exact ⟨s, ⟨_, p.getVert_mem_support (i + 2), hred⟩, ⟨_, p.getVert_mem_support i, hblue⟩⟩

/-- For `1 ≤ r`, the red $8$-cycle vertices `motRedCycleVerts r` form a geodesic transversal of
`meshOfTrees r`. -/
theorem isGeodesicTransversal_motRedCycleVerts {r : ℕ} (hr : 1 ≤ r) :
    (meshOfTrees r).IsGeodesicTransversal (motRedCycleVerts r : Set (MeshOfTreesVertex r)) := by
  intro u v p hp
  obtain ⟨s, ⟨red, hmem, hred, hcyc⟩, -⟩ := lmot hr p hp
  exact ⟨red, hmem, mem_motRedCycleVerts_of_isMotRed_mem_motEightCycleVerts hr hred hcyc⟩

private lemma dist_leftChild_rightChild {r : ℕ} {x : PerfectBinaryTreeVertex r}
    (hx : x.depth < r) :
    (perfectBinaryTree r).dist (PerfectBinaryTreeVertex.leftChild x)
      (PerfectBinaryTreeVertex.rightChild x) = 2 := by
  induction r with
  | zero => simp at hx
  | succ r ih =>
    cases x with
    | root => simp
    | left u => exact by simpa using ih (by simpa using hx)
    | right u => exact by simpa using ih (by simpa using hx)

private lemma isMaximalGeodesic_motEightCycle_antipodal {r : ℕ} (hr : 1 ≤ r)
    (s : MotCycleIndex r) {i j : Fin 8}
    (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) (hj : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6)
    (hfst : (motCycleVert s i).1.1 ≠ (motCycleVert s j).1.1)
    (hsnd : (motCycleVert s i).1.2 ≠ (motCycleVert s j).1.2)
    (q : (meshOfTrees r).Walk (motCycleVert s i) (motCycleVert s j)) (hqlen : q.length = 4) :
    q.IsMaximalGeodesic := by
  have ha : s.1.1.depth < r := by have := s.2.1; omega
  have hb : s.1.2.depth < r := by have := s.2.2; omega
  have hda : (perfectBinaryTree r).dist (motCycleVert s i).1.1 (motCycleVert s j).1.1 = 2 := by
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp only [motCycleVert_zero, motCycleVert_two, motCycleVert_four, motCycleVert_six] at *
    all_goals first
      | exact (hfst rfl).elim | exact dist_leftChild_rightChild ha
      | exact dist_comm.trans (dist_leftChild_rightChild ha)
  have hdb : (perfectBinaryTree r).dist (motCycleVert s i).1.2 (motCycleVert s j).1.2 = 2 := by
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp only [motCycleVert_zero, motCycleVert_two, motCycleVert_four, motCycleVert_six] at *
    all_goals first
      | exact (hsnd rfl).elim | exact dist_leftChild_rightChild hb
      | exact dist_comm.trans (dist_leftChild_rightChild hb)
  have hdist_ij : (meshOfTrees r).dist (motCycleVert s i) (motCycleVert s j) = 4 := by
    refine le_antisymm ((dist_le q).trans_eq hqlen) ?_
    have hlb := dist_boxProd_le_dist_meshOfTrees (motCycleVert s i) (motCycleVert s j)
    omega
  have hgeo : q.IsGeodesic := by rw [Walk.isGeodesic_iff, hqlen, hdist_ij]
  have white_props : ∀ {k : Fin 8}, (k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6) →
      (motCycleVert s k).1.1.depth = r ∧ (motCycleVert s k).1.2.depth = r ∧
      (motCycleVert s k).1.1.parent = s.1.1 ∧ (motCycleVert s k).1.2.parent = s.1.2 := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl <;>
      simp [ha, hb, PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.1,
        PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.1,
        PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one s.2.2,
        PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one s.2.2,
        PerfectBinaryTreeVertex.parent_leftChild, PerfectBinaryTreeVertex.parent_rightChild]
  have ext_bound : ∀ {a b : Fin 8},
      (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6) → (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6) →
      ∀ z : MeshOfTreesVertex r, (meshOfTrees r).Adj z (motCycleVert s a) →
      (meshOfTrees r).dist z (motCycleVert s b) ≤ 4 := by
    intro a b ha0 hb0 z hadj
    obtain ⟨hda_r, hdb_r, hpa, hpb⟩ := white_props ha0
    obtain ⟨hdb1_r, hdb2_r, hpa', hpb'⟩ := white_props hb0
    have hadj_a : (perfectBinaryTree r).Adj (motCycleVert s a).1.1 s.1.1 :=
      hpa ▸ PerfectBinaryTreeVertex.adj_parent_of_ne_root (fun h ↦ by
        rw [h, PerfectBinaryTreeVertex.depth_root] at hda_r; omega)
    have hadj_b : (perfectBinaryTree r).Adj (motCycleVert s a).1.2 s.1.2 :=
      hpb ▸ PerfectBinaryTreeVertex.adj_parent_of_ne_root (fun h ↦ by
        rw [h, PerfectBinaryTreeVertex.depth_root] at hdb_r; omega)
    have hadj_a' : (perfectBinaryTree r).Adj s.1.1 (motCycleVert s b).1.1 :=
      hpa' ▸ (PerfectBinaryTreeVertex.adj_parent_of_ne_root (fun h ↦ by
        rw [h, PerfectBinaryTreeVertex.depth_root] at hdb1_r; omega)).symm
    have hadj_b' : (perfectBinaryTree r).Adj s.1.2 (motCycleVert s b).1.2 :=
      hpb' ▸ (PerfectBinaryTreeVertex.adj_parent_of_ne_root (fun h ↦ by
        rw [h, PerfectBinaryTreeVertex.depth_root] at hdb2_r; omega)).symm
    obtain ⟨_, _, ha_uniq⟩ :=
      degree_eq_one_iff_existsUnique_adj.mp ((degree_perfectBinaryTree_eq_one_iff hr).mpr hda_r)
    obtain ⟨_, _, hb_uniq⟩ :=
      degree_eq_one_iff_existsUnique_adj.mp ((degree_perfectBinaryTree_eq_one_iff hr).mpr hdb_r)
    rcases meshOfTrees_adj.mp hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have hz1 : z.1.1 = s.1.1 := (ha_uniq z.1.1 h1.symm).trans (ha_uniq s.1.1 hadj_a).symm
      let m₁ : MeshOfTreesVertex r := ⟨((motCycleVert s b).1.1, z.1.2), Or.inl hdb1_r⟩
      let m₂ : MeshOfTreesVertex r := ⟨((motCycleVert s b).1.1, s.1.2), Or.inl hdb1_r⟩
      have hm01 : (meshOfTrees r).Adj z m₁ := meshOfTrees_adj.mpr (Or.inl ⟨hz1 ▸ hadj_a', rfl⟩)
      have hm12 : (meshOfTrees r).Adj m₁ m₂ := meshOfTrees_adj.mpr (Or.inr ⟨h2.symm ▸ hadj_b, rfl⟩)
      have hm23 : (meshOfTrees r).Adj m₂ (motCycleVert s b) :=
        meshOfTrees_adj.mpr (Or.inr ⟨hadj_b', rfl⟩)
      exact (dist_le (Walk.cons hm01 (Walk.cons hm12 (Walk.cons hm23 Walk.nil)))).trans
        (Nat.le_succ 3)
    · have hz2 : z.1.2 = s.1.2 := (hb_uniq z.1.2 h2.symm).trans (hb_uniq s.1.2 hadj_b).symm
      let m₁ : MeshOfTreesVertex r := ⟨(z.1.1, (motCycleVert s b).1.2), Or.inr hdb2_r⟩
      let m₂ : MeshOfTreesVertex r := ⟨(s.1.1, (motCycleVert s b).1.2), Or.inr hdb2_r⟩
      have hm01 : (meshOfTrees r).Adj z m₁ := meshOfTrees_adj.mpr (Or.inr ⟨hz2 ▸ hadj_b', rfl⟩)
      have hm12 : (meshOfTrees r).Adj m₁ m₂ := meshOfTrees_adj.mpr (Or.inl ⟨h1.symm ▸ hadj_a, rfl⟩)
      have hm23 : (meshOfTrees r).Adj m₂ (motCycleVert s b) :=
        meshOfTrees_adj.mpr (Or.inl ⟨hadj_a', rfl⟩)
      exact (dist_le (Walk.cons hm01 (Walk.cons hm12 (Walk.cons hm23 Walk.nil)))).trans
        (Nat.le_succ 3)
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨hgeo, fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
  · rw [hdist_ij]; exact ext_bound hi hj u' hu'
  · rw [hdist_ij, dist_comm]; exact ext_bound hj hi v' hv'.symm

private lemma two_le_card_inter_motEightCycleVerts {r : ℕ} (hr : 1 ≤ r)
    {S : Finset (MeshOfTreesVertex r)}
    (hS : (meshOfTrees r).IsGeodesicTransversal (S : Set (MeshOfTreesVertex r)))
    (s : MotCycleIndex r) :
    2 ≤ (S ∩ motEightCycleVerts r s).card := by
  have ha : s.1.1.depth < r := by have := s.2.1; omega
  have hb : s.1.2.depth < r := by have := s.2.2; omega
  have haLR := PerfectBinaryTreeVertex.leftChild_ne_rightChild ha
  have hbLR := PerfectBinaryTreeVertex.leftChild_ne_rightChild hb
  let p₁ : (meshOfTrees r).Walk (motCycleVert s 0) (motCycleVert s 4) :=
    Walk.cons (adj_motCycleVert hr s 0) (Walk.cons (adj_motCycleVert hr s 1)
      (Walk.cons (adj_motCycleVert hr s 2) (Walk.cons (adj_motCycleVert hr s 3) Walk.nil)))
  let p₂ : (meshOfTrees r).Walk (motCycleVert s 0) (motCycleVert s 4) :=
    Walk.cons (adj_motCycleVert hr s 7).symm (Walk.cons (adj_motCycleVert hr s 6).symm
      (Walk.cons (adj_motCycleVert hr s 5).symm
        (Walk.cons (adj_motCycleVert hr s 4).symm Walk.nil)))
  let p₃ : (meshOfTrees r).Walk (motCycleVert s 2) (motCycleVert s 6) :=
    Walk.cons (adj_motCycleVert hr s 2) (Walk.cons (adj_motCycleVert hr s 3)
      (Walk.cons (adj_motCycleVert hr s 4) (Walk.cons (adj_motCycleVert hr s 5) Walk.nil)))
  let p₄ : (meshOfTrees r).Walk (motCycleVert s 2) (motCycleVert s 6) :=
    Walk.cons (adj_motCycleVert hr s 1).symm (Walk.cons (adj_motCycleVert hr s 0).symm
      (Walk.cons (adj_motCycleVert hr s 7).symm
        (Walk.cons (adj_motCycleVert hr s 6).symm Walk.nil)))
  obtain ⟨z₁, hz₁p, hz₁S⟩ := hS p₁ (isMaximalGeodesic_motEightCycle_antipodal hr s (Or.inl rfl)
    (Or.inr (Or.inr (Or.inl rfl))) haLR hbLR p₁ rfl)
  obtain ⟨z₂, hz₂p, hz₂S⟩ := hS p₂ (isMaximalGeodesic_motEightCycle_antipodal hr s (Or.inl rfl)
    (Or.inr (Or.inr (Or.inl rfl))) haLR hbLR p₂ rfl)
  obtain ⟨z₃, hz₃p, hz₃S⟩ := hS p₃ (isMaximalGeodesic_motEightCycle_antipodal hr s
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) haLR hbLR.symm p₃ rfl)
  obtain ⟨z₄, hz₄p, hz₄S⟩ := hS p₄ (isMaximalGeodesic_motEightCycle_antipodal hr s
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) haLR hbLR.symm p₄ rfl)
  simp only [p₁, p₂, p₃, p₄, Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hz₁p hz₂p hz₃p hz₄p
  have mem_five : ∀ {w : MeshOfTreesVertex r} {a b c d e : Fin 8},
      (w = motCycleVert s a ∨ w = motCycleVert s b ∨ w = motCycleVert s c ∨
        w = motCycleVert s d ∨ w = motCycleVert s e) → w ∈ motEightCycleVerts r s := by
    rintro w a b c d e (rfl | rfl | rfl | rfl | rfl) <;> exact mem_motEightCycleVerts.mpr ⟨_, rfl⟩
  have hz₁c := mem_five hz₁p; have hz₂c := mem_five hz₂p
  have hz₃c := mem_five hz₃p; have hz₄c := mem_five hz₄p
  have hcard_pos : 0 < (S ∩ motEightCycleVerts r s).card :=
    Finset.card_pos.mpr ⟨z₁, Finset.mem_inter.mpr ⟨hz₁S, hz₁c⟩⟩
  by_contra hlt
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by omega : (S ∩ motEightCycleVerts r s).card = 1)
  have eq_z : ∀ w, w ∈ S → w ∈ motEightCycleVerts r s → w = z := fun w hwS hwc ↦
    Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_inter.mpr ⟨hwS, hwc⟩)
  have hzz1 := eq_z z₁ hz₁S hz₁c; have hzz2 := eq_z z₂ hz₂S hz₂c
  have hzz3 := eq_z z₃ hz₃S hz₃c; have hzz4 := eq_z z₄ hz₄S hz₄c
  obtain ⟨k, rfl⟩ := mem_motEightCycleVerts.mp
    (Finset.mem_inter.mp (hz_eq ▸ Finset.mem_singleton_self z)).2
  have hinj := motCycleVert_injective hr s
  subst hzz1 hzz2 hzz3 hzz4
  fin_cases k
  · rcases hz₃p with h | h | h | h | h <;> exact absurd (hinj h) (by decide)
  · rcases hz₂p with h | h | h | h | h <;> exact absurd (hinj h) (by decide)
  · rcases hz₂p with h | h | h | h | h <;> exact absurd (hinj h) (by decide)
  · rcases hz₂p with h | h | h | h | h <;> exact absurd (hinj h) (by decide)
  · rcases hz₄p with h | h | h | h | h <;> exact absurd (hinj h) (by decide)
  · rcases hz₁p with h | h | h | h | h <;> exact absurd (hinj h) (by decide)
  · rcases hz₁p with h | h | h | h | h <;> exact absurd (hinj h) (by decide)
  · rcases hz₁p with h | h | h | h | h <;> exact absurd (hinj h) (by decide)

/-- For `1 ≤ r`, the geodesic transversal number of `meshOfTrees r` equals `2 ^ (2 * r - 1)`. -/
theorem tmot {r : ℕ} (hr : 1 ≤ r) :
    (meshOfTrees r).geodesicTransversalNum = 2 ^ (2 * r - 1) := by
  refine le_antisymm ?_ ?_
  · exact (geodesicTransversalNum_le_of_isGeodesicTransversal
      (isGeodesicTransversal_motRedCycleVerts hr)).trans_eq (card_motRedCycleVerts hr)
  · obtain ⟨S, hScard, hS⟩ := (meshOfTrees r).exists_finset_card_eq_geodesicTransversalNum
    rw [← hScard]
    have hdisj : ((Finset.univ : Finset (MotCycleIndex r)) : Set (MotCycleIndex r)).PairwiseDisjoint
        fun s ↦ S ∩ motEightCycleVerts r s := fun s₁ _ s₂ _ hne ↦
      (disjoint_motEightCycleVerts hr hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum :
        (Finset.univ : Finset (MotCycleIndex r)).card * 2 ≤
          ∑ s : MotCycleIndex r, (S ∩ motEightCycleVerts r s).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun s _ ↦ two_le_card_inter_motEightCycleVerts hr hS s
    have hsub :
        (Finset.univ.biUnion fun s : MotCycleIndex r ↦ S ∩ motEightCycleVerts r s) ⊆ S :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion (fun s₁ h₁ s₂ h₂ hne ↦ hdisj h₁ h₂ hne)] at hle
    have hpow : 2 ^ (2 * r - 1) = (Finset.univ : Finset (MotCycleIndex r)).card * 2 := by
      rw [Finset.card_univ, card_motCycleIndex hr, ← pow_succ]
      exact congrArg (2 ^ ·) (by omega)
    omega

end LMotAndTMoT

/-! ### 5. Root-to-Root Maximal Geodesic Witness and Small-Dimension Witnesses -/

section ErratumAndWitnesses

/-- Canonical walk of length `4 * r` in `meshOfTrees r` from the red row-tree root
`(leftmostLeaf r, .root)` to `(rightmostLeaf r, .root)` via `(leftmostLeaf r, leftmostLeaf r)` and
`(rightmostLeaf r, leftmostLeaf r)`. -/
def motRootToRootWalk (r : ℕ) :
    (meshOfTrees r).Walk
      ⟨(PerfectBinaryTreeVertex.leftmostLeaf r, .root),
        Or.inl (PerfectBinaryTreeVertex.depth_leftmostLeaf r)⟩
      ⟨(PerfectBinaryTreeVertex.rightmostLeaf r, .root),
        Or.inl (PerfectBinaryTreeVertex.depth_rightmostLeaf r)⟩ :=
  let aL := PerfectBinaryTreeVertex.leftmostLeaf r
  let aR := PerfectBinaryTreeVertex.rightmostLeaf r
  let haL : aL.depth = r := PerfectBinaryTreeVertex.depth_leftmostLeaf r
  let haR : aR.depth = r := PerfectBinaryTreeVertex.depth_rightmostLeaf r
  let seg1 : (meshOfTrees r).Walk ⟨(aL, .root), Or.inl haL⟩ ⟨(aL, aL), Or.inl haL⟩ :=
    ((walkFromRoot aL).map (motRowEmb aL haL).toHom).copy
      (motRowEmb_toHom_apply aL haL .root) (motRowEmb_toHom_apply aL haL aL)
  let seg2 : (meshOfTrees r).Walk ⟨(aL, aL), Or.inl haL⟩ ⟨(aR, aL), Or.inl haR⟩ :=
    (((walkFromRoot aL).reverse.append (walkFromRoot aR)).map
      (motColEmb aL haL).toHom).copy
      ((motColEmb_toHom_apply aL haL aL).trans (MeshOfTreesVertex.ext rfl))
      ((motColEmb_toHom_apply aL haL aR).trans (MeshOfTreesVertex.ext rfl))
  let seg3 : (meshOfTrees r).Walk ⟨(aR, aL), Or.inl haR⟩ ⟨(aR, .root), Or.inl haR⟩ :=
    ((walkFromRoot aL).reverse.map (motRowEmb aR haR).toHom).copy
      (motRowEmb_toHom_apply aR haR aL) (motRowEmb_toHom_apply aR haR .root)
  seg1.append (seg2.append seg3)

/-- Definitional expansion of `Papers.arxiv_2109_09372.motRootToRootWalk`. -/
theorem motRootToRootWalk_def (r : ℕ) :
    motRootToRootWalk r =
      (((walkFromRoot (PerfectBinaryTreeVertex.leftmostLeaf r)).map
        (motRowEmb (PerfectBinaryTreeVertex.leftmostLeaf r)
          (PerfectBinaryTreeVertex.depth_leftmostLeaf r)).toHom).copy
        (motRowEmb_toHom_apply _ _ _) (motRowEmb_toHom_apply _ _ _)).append
        (((((walkFromRoot (PerfectBinaryTreeVertex.leftmostLeaf r)).reverse.append
            (walkFromRoot (PerfectBinaryTreeVertex.rightmostLeaf r))).map
          (motColEmb (PerfectBinaryTreeVertex.leftmostLeaf r)
            (PerfectBinaryTreeVertex.depth_leftmostLeaf r)).toHom).copy
            ((motColEmb_toHom_apply _ _ _).trans (MeshOfTreesVertex.ext rfl))
            ((motColEmb_toHom_apply _ _ _).trans (MeshOfTreesVertex.ext rfl))).append
          (((walkFromRoot (PerfectBinaryTreeVertex.leftmostLeaf r)).reverse.map
            (motRowEmb (PerfectBinaryTreeVertex.rightmostLeaf r)
              (PerfectBinaryTreeVertex.depth_rightmostLeaf r)).toHom).copy
            (motRowEmb_toHom_apply _ _ _) (motRowEmb_toHom_apply _ _ _))) := rfl

/-- The walk `motRootToRootWalk r` has exact length `4 * r`. -/
@[simp] theorem length_motRootToRootWalk (r : ℕ) :
    (motRootToRootWalk r).length = 4 * r := by
  rw [motRootToRootWalk_def, Walk.length_append, Walk.length_append, Walk.length_copy,
    Walk.length_copy, Walk.length_copy, Walk.length_map, Walk.length_map, Walk.length_map,
    Walk.length_append, Walk.length_reverse, walkFromRoot_length,
    walkFromRoot_length, PerfectBinaryTreeVertex.depth_leftmostLeaf,
    PerfectBinaryTreeVertex.depth_rightmostLeaf]
  omega

private lemma exists_split_leaf_of_snd_depth_lt {r : ℕ} :
    ∀ {u v : MeshOfTreesVertex r}, u.1.2.depth < r → v.1.2.depth = r →
      (w : (meshOfTrees r).Walk u v) →
      ∃ (b : PerfectBinaryTreeVertex r) (hb : b.depth = r)
        (w₁ : (meshOfTrees r).Walk u ⟨(u.1.1, b), Or.inr hb⟩)
        (w₂ : (meshOfTrees r).Walk ⟨(u.1.1, b), Or.inr hb⟩ v),
        w.length = w₁.length + w₂.length
  | _, _, hu, hv, .nil => by omega
  | u, v, hu, hv, .cons hadj w' => by
    rename_i y
    have hrow : u.1.1 = y.1.1 := by
      rcases adj_meshOfTrees_row_or_col hadj with h | h
      · exact h.1
      · omega
    by_cases hy : y.1.2.depth = r
    · have hadj' : (meshOfTrees r).Adj u ⟨(u.1.1, y.1.2), Or.inr hy⟩ := by
        have hy' : y = ⟨(u.1.1, y.1.2), Or.inr hy⟩ := MeshOfTreesVertex.ext (Prod.ext hrow.symm rfl)
        rwa [← hy']
      refine ⟨y.1.2, hy, Walk.cons hadj' Walk.nil,
        w'.copy (MeshOfTreesVertex.ext (Prod.ext hrow.symm rfl)) rfl, by
          simp only [Walk.length_cons, Walk.length_nil, Walk.length_copy]; omega⟩
    · have hylt : y.1.2.depth < r :=
        Nat.lt_of_le_of_ne (@PerfectBinaryTreeVertex.depth_le _ y.1.2) hy
      obtain ⟨b, hb, w₁, w₂, hlen⟩ := exists_split_leaf_of_snd_depth_lt hylt hv w'
      refine ⟨b, hb,
        Walk.cons hadj (w₁.copy rfl (MeshOfTreesVertex.ext (Prod.ext hrow.symm rfl))),
        w₂.copy (MeshOfTreesVertex.ext (Prod.ext hrow.symm rfl)) rfl, by
          simp only [Walk.length_cons, Walk.length_copy]; omega⟩

private lemma four_mul_le_length_root_to_root {r : ℕ} (hr : 1 ≤ r)
    (q : (meshOfTrees r).Walk
      ⟨(PerfectBinaryTreeVertex.leftmostLeaf r, .root),
        Or.inl (PerfectBinaryTreeVertex.depth_leftmostLeaf r)⟩
      ⟨(PerfectBinaryTreeVertex.rightmostLeaf r, .root),
        Or.inl (PerfectBinaryTreeVertex.depth_rightmostLeaf r)⟩) :
    4 * r ≤ q.length := by
  have haLR : PerfectBinaryTreeVertex.leftmostLeaf r ≠ PerfectBinaryTreeVertex.rightmostLeaf r :=
    fun heq ↦ by
      have h := congrArg
        (fun x ↦ (perfectBinaryTree r).dist (PerfectBinaryTreeVertex.leftmostLeaf r) x) heq
      simp only [dist_self, dist_perfectBinaryTree_leftmostLeaf_rightmostLeaf] at h
      omega
  have hcol_ex : ∃ i < q.length, (q.getVert i).1.1 ≠ (q.getVert (i + 1)).1.1 := by
    by_contra hno
    push Not at hno
    have hconst : ∀ k ≤ q.length, (q.getVert k).1.1 = PerfectBinaryTreeVertex.leftmostLeaf r := by
      intro k hk
      induction k with
      | zero => rw [Walk.getVert_zero]
      | succ k ih => exact (hno k hk).symm.trans (ih (by omega))
    have hlast := hconst q.length le_rfl
    rw [Walk.getVert_length] at hlast
    exact haLR hlast.symm
  obtain ⟨i, hi, hne⟩ := hcol_ex
  have hzi_depth : (q.getVert i).1.2.depth = r := by
    rcases adj_meshOfTrees_row_or_col (q.adj_getVert_succ hi) with hrow | hcol
    · exact absurd hrow.1 hne
    · exact hcol.2.2
  let z := q.getVert i
  have hz : z ∈ q.support := q.getVert_mem_support i
  have hq_split : (q.takeUntil z hz).length + (q.dropUntil z hz).length = q.length := by
    rw [← Walk.length_append, Walk.take_spec]
  obtain ⟨b₁, hb₁, w₁, w₂, hwlen⟩ := exists_split_leaf_of_snd_depth_lt
    (by simp only [PerfectBinaryTreeVertex.depth_root]; omega) hzi_depth (q.takeUntil z hz)
  let q_tail : (meshOfTrees r).Walk
      ⟨(PerfectBinaryTreeVertex.rightmostLeaf r, .root),
        Or.inl (PerfectBinaryTreeVertex.depth_rightmostLeaf r)⟩
      ⟨(PerfectBinaryTreeVertex.leftmostLeaf r, b₁), Or.inr hb₁⟩ :=
    (w₂.append (q.dropUntil z hz)).reverse
  obtain ⟨b₂, hb₂, u₁, u₂, hulen⟩ := exists_split_leaf_of_snd_depth_lt
    (by simp only [PerfectBinaryTreeVertex.depth_root]; omega) hb₁ q_tail
  have hw1_lb := dist_add_dist_le_length_meshOfTrees w₁
  have hu1_lb := dist_add_dist_le_length_meshOfTrees u₁
  have hu2_lb := dist_add_dist_le_length_meshOfTrees u₂
  change (perfectBinaryTree r).dist (PerfectBinaryTreeVertex.leftmostLeaf r)
      (PerfectBinaryTreeVertex.leftmostLeaf r) +
      (perfectBinaryTree r).dist .root b₁ ≤ w₁.length at hw1_lb
  change (perfectBinaryTree r).dist (PerfectBinaryTreeVertex.rightmostLeaf r)
      (PerfectBinaryTreeVertex.rightmostLeaf r) +
      (perfectBinaryTree r).dist .root b₂ ≤ u₁.length at hu1_lb
  change (perfectBinaryTree r).dist (PerfectBinaryTreeVertex.rightmostLeaf r)
      (PerfectBinaryTreeVertex.leftmostLeaf r) +
      (perfectBinaryTree r).dist b₂ b₁ ≤ u₂.length at hu2_lb
  rw [dist_self, dist_perfectBinaryTree_root] at hw1_lb
  rw [dist_self, dist_perfectBinaryTree_root] at hu1_lb
  rw [dist_comm, dist_perfectBinaryTree_leftmostLeaf_rightmostLeaf] at hu2_lb
  have hw1_r : r ≤ w₁.length := by have := hb₁; omega
  have hu1_r : r ≤ u₁.length := by have := hb₂; omega
  have htail_len : q_tail.length = w₂.length + (q.dropUntil z hz).length := by
    rw [Walk.length_reverse, Walk.length_append, Nat.add_comm]
  omega

private lemma dist_adj_root_le_four_mul {r : ℕ} (hr : 1 ≤ r) {a₁ a₂ : PerfectBinaryTreeVertex r}
    (ha₁ : a₁.depth = r) (ha₂ : a₂.depth = r) (hd : (perfectBinaryTree r).dist a₁ a₂ = 2 * r)
    (z : MeshOfTreesVertex r) (hadj : (meshOfTrees r).Adj z ⟨(a₁, .root), Or.inl ha₁⟩) :
    (meshOfTrees r).dist z ⟨(a₂, .root), Or.inl ha₂⟩ ≤ 4 * r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rcases adj_meshOfTrees_row_or_col hadj with hrow | hcol
  · have hadj_root : (perfectBinaryTree (k + 1)).Adj .root z.1.2 := hrow.2.1.symm
    rw [perfectBinaryTree_adj_root_iff] at hadj_root
    have hleaf : ∃ b : PerfectBinaryTreeVertex (k + 1),
        b.depth = k + 1 ∧ (perfectBinaryTree (k + 1)).dist z.1.2 b = k := by
      rcases hadj_root with hzL | hzR
      · refine ⟨PerfectBinaryTreeVertex.leftmostLeaf (k + 1),
          PerfectBinaryTreeVertex.depth_leftmostLeaf _, ?_⟩
        rw [hzL, PerfectBinaryTreeVertex.leftmostLeaf_succ, dist_perfectBinaryTree_left_left,
          dist_perfectBinaryTree_root, PerfectBinaryTreeVertex.depth_leftmostLeaf]
      · refine ⟨PerfectBinaryTreeVertex.rightmostLeaf (k + 1),
          PerfectBinaryTreeVertex.depth_rightmostLeaf _, ?_⟩
        rw [hzR, PerfectBinaryTreeVertex.rightmostLeaf_succ, dist_perfectBinaryTree_right_right,
          dist_perfectBinaryTree_root, PerfectBinaryTreeVertex.depth_rightmostLeaf]
    obtain ⟨b, hb, hzb⟩ := hleaf
    obtain ⟨w₁, hw₁⟩ := (connected_perfectBinaryTree (k + 1)).exists_walk_length_eq_dist z.1.2 b
    obtain ⟨w₂, hw₂⟩ := (connected_perfectBinaryTree (k + 1)).exists_walk_length_eq_dist a₁ a₂
    obtain ⟨w₃, hw₃⟩ := (connected_perfectBinaryTree (k + 1)).exists_walk_length_eq_dist b .root
    let p₁ : (meshOfTrees (k + 1)).Walk z ⟨(a₁, b), Or.inl ha₁⟩ :=
      (w₁.map (motRowEmb a₁ ha₁).toHom).copy
        ((motRowEmb_toHom_apply a₁ ha₁ z.1.2).trans
          (MeshOfTreesVertex.ext (Prod.ext hrow.1.symm rfl)))
        (motRowEmb_toHom_apply a₁ ha₁ b)
    let p₂ : (meshOfTrees (k + 1)).Walk ⟨(a₁, b), Or.inl ha₁⟩ ⟨(a₂, b), Or.inl ha₂⟩ :=
      (w₂.map (motColEmb b hb).toHom).copy
        ((motColEmb_toHom_apply b hb a₁).trans (MeshOfTreesVertex.ext rfl))
        ((motColEmb_toHom_apply b hb a₂).trans (MeshOfTreesVertex.ext rfl))
    let p₃ : (meshOfTrees (k + 1)).Walk ⟨(a₂, b), Or.inl ha₂⟩ ⟨(a₂, .root), Or.inl ha₂⟩ :=
      (w₃.map (motRowEmb a₂ ha₂).toHom).copy
        (motRowEmb_toHom_apply a₂ ha₂ b) (motRowEmb_toHom_apply a₂ ha₂ .root)
    have hle := dist_le (p₁.append (p₂.append p₃))
    rw [Walk.length_append, Walk.length_append] at hle
    have hp1 : p₁.length = k := by
      change ((w₁.map (motRowEmb a₁ ha₁).toHom).copy _ _).length = k
      rw [Walk.length_copy, Walk.length_map, hw₁, hzb]
    have hp2 : p₂.length = 2 * (k + 1) := by
      change ((w₂.map (motColEmb b hb).toHom).copy _ _).length = 2 * (k + 1)
      rw [Walk.length_copy, Walk.length_map, hw₂, hd]
    have hp3 : p₃.length = k + 1 := by
      change ((w₃.map (motRowEmb a₂ ha₂).toHom).copy _ _).length = k + 1
      rw [Walk.length_copy, Walk.length_map, hw₃, dist_perfectBinaryTree_root_right, hb]
    change (meshOfTrees (k + 1)).dist z ⟨(a₂, .root), Or.inl ha₂⟩ ≤ 4 * (k + 1)
    omega
  · have hz2 : z.1.2.depth = k + 1 := hcol.2.2
    rw [hcol.1, PerfectBinaryTreeVertex.depth_root] at hz2
    omega

/-- For `1 ≤ r`, `motRootToRootWalk r` is a maximal geodesic in `meshOfTrees r`. -/
theorem isMaximalGeodesic_motRootToRootWalk {r : ℕ} (hr : 1 ≤ r) :
    (motRootToRootWalk r).IsMaximalGeodesic := by
  let haL := PerfectBinaryTreeVertex.depth_leftmostLeaf r
  let haR := PerfectBinaryTreeVertex.depth_rightmostLeaf r
  have hdist_uv : (meshOfTrees r).dist
      ⟨(PerfectBinaryTreeVertex.leftmostLeaf r, .root), Or.inl haL⟩
      ⟨(PerfectBinaryTreeVertex.rightmostLeaf r, .root), Or.inl haR⟩ = 4 * r := by
    refine le_antisymm ((dist_le (motRootToRootWalk r)).trans_eq (length_motRootToRootWalk r)) ?_
    obtain ⟨q, hq⟩ := (connected_meshOfTrees r).exists_walk_length_eq_dist
      ⟨(PerfectBinaryTreeVertex.leftmostLeaf r, .root), Or.inl haL⟩
      ⟨(PerfectBinaryTreeVertex.rightmostLeaf r, .root), Or.inl haR⟩
    exact (four_mul_le_length_root_to_root hr q).trans_eq hq
  have hgeo : (motRootToRootWalk r).IsGeodesic := by
    rw [Walk.isGeodesic_iff, length_motRootToRootWalk, hdist_uv]
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨hgeo, fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
  · rw [hdist_uv]
    exact dist_adj_root_le_four_mul hr haL haR
      (dist_perfectBinaryTree_leftmostLeaf_rightmostLeaf r) u' hu'
  · rw [hdist_uv, dist_comm]
    exact dist_adj_root_le_four_mul hr haR haL
      (dist_comm.trans (dist_perfectBinaryTree_leftmostLeaf_rightmostLeaf r)) v' hv'.symm

/-- For `2 ≤ r`, neither endpoint of `motRootToRootWalk r` belongs to any $8$-cycle
`motEightCycleVerts r s`. -/
theorem motRootToRootWalk_endpoints_not_mem_motEightCycleVerts {r : ℕ} (hr : 2 ≤ r)
    (s : MotCycleIndex r) :
    ⟨(PerfectBinaryTreeVertex.leftmostLeaf r, .root),
          Or.inl (PerfectBinaryTreeVertex.depth_leftmostLeaf r)⟩ ∉
        motEightCycleVerts r s ∧
      ⟨(PerfectBinaryTreeVertex.rightmostLeaf r, .root),
          Or.inl (PerfectBinaryTreeVertex.depth_rightmostLeaf r)⟩ ∉
        motEightCycleVerts r s := by
  have hge1 : ∀ z ∈ motEightCycleVerts r s, 1 ≤ z.1.2.depth := by
    intro z hz
    obtain ⟨i, rfl⟩ := mem_motEightCycleVerts.mp hz
    have hb0 : s.1.2.depth = r - 1 := s.2.2
    have hbL : (PerfectBinaryTreeVertex.leftChild s.1.2).depth = r :=
      PerfectBinaryTreeVertex.depth_leftChild_of_eq_sub_one hb0
    have hbR : (PerfectBinaryTreeVertex.rightChild s.1.2).depth = r :=
      PerfectBinaryTreeVertex.depth_rightChild_of_eq_sub_one hb0
    fin_cases i <;> simp [hb0, hbL, hbR] <;> omega
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · have h1 := hge1 _ hL; simp only [PerfectBinaryTreeVertex.depth_root] at h1; omega
  · have h1 := hge1 _ hR; simp only [PerfectBinaryTreeVertex.depth_root] at h1; omega

/-- Vertex encoding `MeshOfTreesVertex 1 → Fin 8` along the $8$-cycle of $MoT(1)$. -/
def motOneToCycleIdx (u : MeshOfTreesVertex 1) : Fin 8 :=
  match u.1.1, u.1.2 with
  | .left .root, .left .root => 0 | .left .root, .root => 1
  | .left .root, .right .root => 2 | .root, .right .root => 3
  | .right .root, .right .root => 4 | .right .root, .root => 5
  | .right .root, .left .root => 6 | .root, .left .root => 7
  | .root, .root => 0

/-- Vertex decoding `Fin 8 → MeshOfTreesVertex 1` along the $8$-cycle of $MoT(1)$. -/
def cycleIdxToMotOne : Fin 8 → MeshOfTreesVertex 1
  | 0 => ⟨(.left .root, .left .root), Or.inl rfl⟩
  | 1 => ⟨(.left .root, .root), Or.inl rfl⟩
  | 2 => ⟨(.left .root, .right .root), Or.inl rfl⟩
  | 3 => ⟨(.root, .right .root), Or.inr rfl⟩
  | 4 => ⟨(.right .root, .right .root), Or.inl rfl⟩
  | 5 => ⟨(.right .root, .root), Or.inl rfl⟩
  | 6 => ⟨(.right .root, .left .root), Or.inl rfl⟩
  | 7 => ⟨(.root, .left .root), Or.inr rfl⟩

/-- Definitional expansion of `Papers.arxiv_2109_09372.motOneToCycleIdx`. -/
theorem motOneToCycleIdx_def (u : MeshOfTreesVertex 1) :
    motOneToCycleIdx u =
      match u.1.1, u.1.2 with
      | .left .root, .left .root => 0 | .left .root, .root => 1
      | .left .root, .right .root => 2 | .root, .right .root => 3
      | .right .root, .right .root => 4 | .right .root, .root => 5
      | .right .root, .left .root => 6 | .root, .left .root => 7
      | .root, .root => 0 := rfl

/-- Definitional expansion of `Papers.arxiv_2109_09372.cycleIdxToMotOne`. -/
theorem cycleIdxToMotOne_def (i : Fin 8) :
    cycleIdxToMotOne i =
      match i with
      | 0 => ⟨(.left .root, .left .root), Or.inl rfl⟩
      | 1 => ⟨(.left .root, .root), Or.inl rfl⟩
      | 2 => ⟨(.left .root, .right .root), Or.inl rfl⟩
      | 3 => ⟨(.root, .right .root), Or.inr rfl⟩
      | 4 => ⟨(.right .root, .right .root), Or.inl rfl⟩
      | 5 => ⟨(.right .root, .root), Or.inl rfl⟩
      | 6 => ⟨(.right .root, .left .root), Or.inl rfl⟩
      | 7 => ⟨(.root, .left .root), Or.inr rfl⟩ := by
  fin_cases i <;> rfl

/-- Explicit graph isomorphism `meshOfTrees 1 ≃g cycleGraph 8`. -/
def motOneIsoCycleEight : meshOfTrees 1 ≃g cycleGraph 8 where
  toFun := motOneToCycleIdx
  invFun := cycleIdxToMotOne
  left_inv := (by decide : ∀ u : MeshOfTreesVertex 1, cycleIdxToMotOne (motOneToCycleIdx u) = u)
  right_inv := (by decide : ∀ i : Fin 8, motOneToCycleIdx (cycleIdxToMotOne i) = i)
  map_rel_iff' {u v} :=
    (by decide : ∀ x y : MeshOfTreesVertex 1,
      (cycleGraph 8).Adj (motOneToCycleIdx x) (motOneToCycleIdx y) ↔
        (meshOfTrees 1).Adj x y) u v

/-- Definitional expansion of `Papers.arxiv_2109_09372.motOneIsoCycleEight`. -/
theorem motOneIsoCycleEight_def (u : MeshOfTreesVertex 1) :
    motOneIsoCycleEight u = motOneToCycleIdx u := rfl

/-- Forward evaluation of `Papers.arxiv_2109_09372.motOneIsoCycleEight`. -/
@[simp] theorem motOneIsoCycleEight_apply (u : MeshOfTreesVertex 1) :
    motOneIsoCycleEight u = motOneToCycleIdx u := rfl

/-- Inverse evaluation of `Papers.arxiv_2109_09372.motOneIsoCycleEight`. -/
@[simp] theorem motOneIsoCycleEight_symm_apply (i : Fin 8) :
    motOneIsoCycleEight.symm i = cycleIdxToMotOne i := rfl

/-- Concrete witness at dimension `r = 1`: `meshOfTrees 1` has `8` vertices, is isomorphic to
`cycleGraph 8`, and both have geodesic transversal number `2`. -/
theorem meshOfTrees_one_witness :
    Fintype.card (MeshOfTreesVertex 1) = 8 ∧
      (meshOfTrees 1).geodesicTransversalNum = 2 ∧
      (cycleGraph 8).geodesicTransversalNum = 2 := by
  have hcard : Fintype.card (MeshOfTreesVertex 1) = 8 := by decide
  have hgt : (meshOfTrees 1).geodesicTransversalNum = 2 := by
    simpa using tmot (r := 1) le_rfl
  exact ⟨hcard, hgt, motOneIsoCycleEight.geodesicTransversalNum_eq.symm.trans hgt⟩

/-- Concrete witness at dimension `r = 2`: `meshOfTrees 2` has `40` vertices, `4` disjoint
$8$-cycles, `8` red cycle vertices, `geodesicTransversalNum = 8`, and `motRootToRootWalk 2` is a
maximal geodesic of length `8` whose endpoints lie in no $8$-cycle. -/
theorem meshOfTrees_two_witness :
    Fintype.card (MeshOfTreesVertex 2) = 40 ∧
      Fintype.card (MotCycleIndex 2) = 4 ∧
      (motRedCycleVerts 2).card = 8 ∧
      (meshOfTrees 2).geodesicTransversalNum = 8 ∧
      (motRootToRootWalk 2).IsMaximalGeodesic ∧
      (motRootToRootWalk 2).length = 8 ∧
      ∀ s : MotCycleIndex 2,
        ⟨(PerfectBinaryTreeVertex.leftmostLeaf 2, .root),
              Or.inl (PerfectBinaryTreeVertex.depth_leftmostLeaf 2)⟩ ∉
            motEightCycleVerts 2 s ∧
          ⟨(PerfectBinaryTreeVertex.rightmostLeaf 2, .root),
              Or.inl (PerfectBinaryTreeVertex.depth_rightmostLeaf 2)⟩ ∉
            motEightCycleVerts 2 s := by
  have hcardV : Fintype.card (MeshOfTreesVertex 2) = 40 := by decide
  have hcardI : Fintype.card (MotCycleIndex 2) = 4 := by
    simpa using card_motCycleIndex (r := 2) (by decide)
  have hcardR : (motRedCycleVerts 2).card = 8 := by
    simpa using card_motRedCycleVerts (r := 2) (by decide)
  have hgt : (meshOfTrees 2).geodesicTransversalNum = 8 := by
    simpa using tmot (r := 2) (by decide)
  have hmax := isMaximalGeodesic_motRootToRootWalk (r := 2) (by decide)
  have hlen : (motRootToRootWalk 2).length = 8 := by
    simpa using length_motRootToRootWalk 2
  exact ⟨hcardV, hcardI, hcardR, hgt, hmax, hlen,
    motRootToRootWalk_endpoints_not_mem_motEightCycleVerts (r := 2) (by decide)⟩

end ErratumAndWitnesses

end

end Papers.arxiv_2109_09372
