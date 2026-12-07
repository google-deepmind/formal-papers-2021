module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Hat guessing number and
   guaranteed subgraphs", arXiv:2109.13422, https://arxiv.org/abs/2109.13422. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2109.13422/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

/-!
# Treedepth, Depth-First Search Closures, Dirac's Path-Cycle Bound, and Golomb's Constant

This module formalizes the structural and analytic ingredients for bounding hat guessing numbers of
graphs of bounded circumference under standard Lean axioms:

1. **Rooted tree height, ancestor closure, and leaf deletion** (`rootedTreeHeight`, `treeClosure`,
   `exists_max_dist_leaf`): height of a finite rooted tree, its ancestor-descendant closure
   $\mathrm{cl}(T)$, and the leaf-deletion interface identifying the closure neighborhood of a
   maximum-depth leaf with the ancestors along its unique root-to-leaf path while preserving root
   distances and `treeClosure` on the induced subtree.
2. **Treedepth** (`HasTreedepthLe`, `treedepth`): definition of treedepth via containment in the
   ancestor closure of a rooted tree on `Fin n`, exact height-attainment equivalence by prepending a
   root path, monotonicity under subgraph copies, and upper bound by `Nat.card V`.
3. **Depth-first search spanning trees, Dirac's path-cycle inequality, and treedepth-circumference
   bounds** (`exists_dfs_tree_le_treeClosure`, `two_mul_length_le_circumference_mul_sub_one`,
   `exists_isCycle_sqrt_two_mul_lt_length`, `treedepth_le_circumference_sq_div_two`,
   `treedepth_le_half_circumference_sq`): inductive construction of a depth-first search spanning
   tree `T ≤ G` with `G ≤ treeClosure hT r`, proof via Menger's common-cycle theorem that every path
   of length `ℓ` in a `2`-vertex-connected finite graph of circumference `c` satisfies
   `2 * ℓ ≤ c * (c - 1)`, Dirac's $\sqrt{2\ell}$ cycle bound, and the $\frac{1}{2} c^2$ treedepth
   bound for `2`-vertex-connected graphs.
4. **Sylvester-type recurrences and Golomb's constant** (`sylvesterSeq`, `twoGuessSylvesterSeq`,
   `golombLowerSeq`, `golombUpperSeq`, `golombTheta`, `twoGuessSylvesterSeq_le_golombTheta`,
   `twoGuessSylvesterSeq_lt_sixty_four_div_twenty_five`): Sylvester's sequence $s_n$, its
   two-guess counterpart $a_n$, strict monotonicity of the Golomb lower approximations and strict
   antitonicity of the upper approximations, convergence to $\theta \in (2.5533, 2.5534)$, and the
   doubly exponential upper bounds $a_n \le \theta^{2^{n-1}} + \frac{1}{2} <
   (64/25)^{2^{n-1}} + \frac{1}{2}$ for $n \ge 1$.
5. **Non-degenerate benchmark witness** (`isVertexConnected_two_k23`, `circumference_k23`,
   `exists_isCycle_sqrt_eight_lt_k23`, `treedepth_k23_le_eight`): verification on $K_{2,3}$ that all
   hypotheses of the $2$-connected path-cycle and treedepth bounds are jointly inhabited.

## Main declarations

- `Papers.«arxiv-2109.13422».rootedTreeHeight`, `Papers.«arxiv-2109.13422».treeClosure`,
  `Papers.«arxiv-2109.13422».exists_max_dist_leaf`
- `Papers.«arxiv-2109.13422».HasTreedepthLe`, `Papers.«arxiv-2109.13422».treedepth`,
  `Papers.«arxiv-2109.13422».hasTreedepthLe_iff_exists_eq_height`,
  `Papers.«arxiv-2109.13422».hasTreedepthLe_of_le_treeClosure`,
  `Papers.«arxiv-2109.13422».treedepth_le_iff`
- `Papers.«arxiv-2109.13422».exists_dfs_tree_le_treeClosure`,
  `Papers.«arxiv-2109.13422».two_mul_length_le_circumference_mul_sub_one`,
  `Papers.«arxiv-2109.13422».exists_isCycle_sqrt_two_mul_lt_length`,
  `Papers.«arxiv-2109.13422».exists_isCycle_sqrt_two_mul_lt_of_hasPath`,
  `Papers.«arxiv-2109.13422».treedepth_le_circumference_sq_div_two`,
  `Papers.«arxiv-2109.13422».treedepth_le_half_circumference_sq`
- `Papers.«arxiv-2109.13422».sylvesterSeq`, `Papers.«arxiv-2109.13422».twoGuessSylvesterSeq`,
  `Papers.«arxiv-2109.13422».golombLowerSeq`, `Papers.«arxiv-2109.13422».golombUpperSeq`,
  `Papers.«arxiv-2109.13422».golombTheta`, `Papers.«arxiv-2109.13422».golombTheta_bounds`,
  `Papers.«arxiv-2109.13422».golombTheta_lt_sixty_four_div_twenty_five`,
  `Papers.«arxiv-2109.13422».twoGuessSylvesterSeq_le_golombTheta`,
  `Papers.«arxiv-2109.13422».twoGuessSylvesterSeq_lt_sixty_four_div_twenty_five`

## Source correspondence

Corresponds to Subsection 3.2 (`Hats_forbiddden_tree.tex`, lines 207–241) of Peter Bradshaw,
*On the hat guessing number and guaranteed subgraphs*, `arXiv:2109.13422v2`:
- Line 208 (definitions of rooted tree height, closure $\mathrm{cl}(T)$, and treedepth):
  `rootedTreeHeight`, `treeClosure`, `HasTreedepthLe`, `treedepth`, `exists_max_dist_leaf`.
- Lines 211–215 (`\label{lem:Dirac}`): `two_mul_length_le_circumference_mul_sub_one`,
  `exists_isCycle_sqrt_two_mul_lt_length`, `exists_isCycle_sqrt_two_mul_lt_of_hasPath`.
- Lines 216–222 (`\label{lem:td}` and DFS tree construction): `exists_dfs_tree_le_treeClosure`,
  `treedepth_le_circumference_sq_div_two`, `treedepth_le_half_circumference_sq`.
- Lines 229–239 (`s_n`, `a_n`, Golomb constant $\theta$, and `\label{eqn:theta}`): `sylvesterSeq`,
  `twoGuessSylvesterSeq`, `golombTheta`, `golombTheta_bounds`,
  `golombTheta_lt_sixty_four_div_twenty_five`, `twoGuessSylvesterSeq_le_golombTheta`,
  `twoGuessSylvesterSeq_lt_sixty_four_div_twenty_five`.

## Formalization notes

None (note the harmless typographical index `s_n` / `a_n` inside `\prod_{i=0}^n` on lines 229 and
233 of `Hats_forbiddden_tree.tex`, whose intended product $\prod_{i=0}^n s_i$ and
$\prod_{i=0}^n a_i$ is unambiguous from line 252).
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2109_13422

/-! ### 1. Rooted Tree Height, Ancestor Closure, and Leaf-Deletion Interface -/

/-- The height of a graph `T` rooted at `r`, defined as the supremum of `T.dist r v` over all
vertices `v`. -/
noncomputable def rootedTreeHeight {W : Type*} (T : SimpleGraph W) (r : W) : ℕ :=
  sSup (Set.range (T.dist r))

/-- Definitional expansion of `rootedTreeHeight`. -/
theorem rootedTreeHeight_def {W : Type*} (T : SimpleGraph W) (r : W) :
    rootedTreeHeight T r = sSup (Set.range (T.dist r)) := rfl

/-- On a finite vertex type, every vertex has distance from `r` at most `rootedTreeHeight T r`. -/
theorem dist_le_rootedTreeHeight {W : Type*} [Finite W] (T : SimpleGraph W) (r v : W) :
    T.dist r v ≤ rootedTreeHeight T r :=
  le_csSup (Set.finite_range (T.dist r)).bddAbove ⟨v, rfl⟩

/-- On a finite vertex type, `rootedTreeHeight T r ≤ h` holds iff every vertex has distance at most
`h` from `r`. -/
theorem rootedTreeHeight_le_iff {W : Type*} [Finite W] {T : SimpleGraph W} {r : W} {h : ℕ} :
    rootedTreeHeight T r ≤ h ↔ ∀ v : W, T.dist r v ≤ h := by
  refine ⟨fun hle v ↦ (dist_le_rootedTreeHeight T r v).trans hle, fun hall ↦ ?_⟩
  rw [rootedTreeHeight_def]
  exact csSup_le ⟨T.dist r r, ⟨r, rfl⟩⟩ (by rintro _ ⟨v, rfl⟩; exact hall v)

/-- Every finite rooted graph has a vertex attaining `rootedTreeHeight T r`. -/
theorem exists_dist_eq_rootedTreeHeight {W : Type*} [Finite W] (T : SimpleGraph W) (r : W) :
    ∃ v : W, T.dist r v = rootedTreeHeight T r := by
  have hmem : sSup (Set.range (T.dist r)) ∈ Set.range (T.dist r) :=
    Nat.sSup_mem ⟨T.dist r r, ⟨r, rfl⟩⟩ (Set.finite_range (T.dist r)).bddAbove
  exact hmem

/-- The ancestor-descendant closure $\mathrm{cl}(T)$ of a tree `T` rooted at `r`: distinct vertices
are adjacent iff one is an ancestor of the other relative to `r`. -/
def treeClosure {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ (hT.IsAncestor r u v ∨ hT.IsAncestor r v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `treeClosure hT r` holds iff the vertices are distinct and comparable in the
rooted ancestor order. -/
@[simp, grind =]
theorem treeClosure_adj {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r u v : W) :
    (treeClosure hT r).Adj u v ↔ u ≠ v ∧ (hT.IsAncestor r u v ∨ hT.IsAncestor r v u) := Iff.rfl

/-- Every rooted tree is a spanning subgraph of its ancestor closure `treeClosure hT r`. -/
theorem le_treeClosure {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    T ≤ treeClosure hT r := by
  intro u v hadj
  refine ⟨hadj.ne, ?_⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with h | h
  · exact Or.inl h.isAncestor
  · exact Or.inr h.isAncestor

private lemma dist_getVert_uniquePath {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r v : W)
    {k : ℕ} (hk : k ≤ T.dist r v) :
    T.dist r ((hT.uniquePath r v).getVert k) = k := by
  classical
  let p := hT.uniquePath r v
  have hp : p.IsPath := hT.uniquePath_isPath r v
  have hkl : k ≤ p.length := (hT.uniquePath_length_eq_dist r v) ▸ hk
  let w := p.getVert k
  have hw : w ∈ p.support := p.getVert_mem_support k
  have htake : p.takeUntil w hw = hT.uniquePath r w := hT.uniquePath_eq_of_isPath (hp.takeUntil hw)
  have hdist : T.dist r w = p.support.idxOf w := by
    rw [← hT.uniquePath_length_eq_dist r w, ← htake, SimpleGraph.Walk.length_takeUntil]
  have hidx_lt : p.support.idxOf w < p.support.length := List.idxOf_lt_length_of_mem hw
  rw [p.length_support] at hidx_lt
  rw [hdist]
  exact hp.getVert_injOn (Nat.lt_succ_iff.mp hidx_lt) hkl (p.getVert_support_idxOf hw)

/-- For a nontrivial finite rooted tree `(T, r)`, there exists a leaf `v ≠ r` maximizing
`T.dist r v` (hence having no proper descendants), whose neighborhood in `treeClosure hT r`
consists of its `T.dist r v` strict ancestors (with an explicit equivalence from
`Fin (T.dist r v)` indexing their exact root distances), and whose deletion induces a rooted tree
preserving all root distances and `treeClosure`. -/
theorem exists_max_dist_leaf {W : Type*} [Fintype W] (hcard : 1 < Fintype.card W)
    {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    ∃ (v : W) (hvr : v ≠ r),
      T.dist r v = rootedTreeHeight T r ∧
      1 ≤ T.dist r v ∧
      (∀ w : W, hT.IsAncestor r v w → w = v) ∧
      (treeClosure hT r).neighborSet v = {w : W | w ≠ v ∧ hT.IsAncestor r w v} ∧
      (∃ e : Fin (T.dist r v) ≃ (treeClosure hT r).neighborSet v,
        ∀ i : Fin (T.dist r v), T.dist r (e i).1 = i.1) ∧
      ∃ hT' : (T.induce {w : W | w ≠ v}).IsTree,
        (∀ w : {w : W | w ≠ v},
          (T.induce {w : W | w ≠ v}).dist ⟨r, hvr.symm⟩ w = T.dist r w.1) ∧
        treeClosure hT' ⟨r, hvr.symm⟩ = (treeClosure hT r).induce {w : W | w ≠ v} := by
  obtain ⟨v, hv_max⟩ := exists_dist_eq_rootedTreeHeight T r
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨x₀, hx₀⟩ := exists_ne r
  have hx₀_pos : 0 < T.dist r x₀ := hT.connected.pos_dist_of_ne hx₀.symm
  have hx₀_le : T.dist r x₀ ≤ T.dist r v := hv_max ▸ dist_le_rootedTreeHeight T r x₀
  have hv_pos : 1 ≤ T.dist r v := by omega
  have hvr : v ≠ r := by rintro rfl; simp at hv_pos
  have hno_desc : ∀ w : W, hT.IsAncestor r v w → w = v := by
    intro w hw
    by_contra hne
    have hlt := hT.vertexLength_lt_of_isAncestor_ne hw (Ne.symm hne)
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt
    have hle : T.dist r w ≤ T.dist r v := hv_max ▸ dist_le_rootedTreeHeight T r w
    omega
  have hnbhd : (treeClosure hT r).neighborSet v = {w : W | w ≠ v ∧ hT.IsAncestor r w v} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, treeClosure_adj, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hne, hanc⟩ ↦ ⟨hne.symm, ?_⟩, fun ⟨hne, hanc⟩ ↦ ⟨hne.symm, Or.inr hanc⟩⟩
    exact hanc.elim (fun hvw ↦ (hne.symm (hno_desc w hvw)).elim) id
  let p := hT.uniquePath r v
  have hp : p.IsPath := hT.uniquePath_isPath r v
  have hplen : p.length = T.dist r v := hT.uniquePath_length_eq_dist r v
  have he_mem : ∀ i : Fin (T.dist r v), p.getVert i.1 ∈ (treeClosure hT r).neighborSet v := by
    intro i
    rw [hnbhd, Set.mem_ofPred_eq, hT.isAncestor_def]
    refine ⟨fun heq ↦ ?_, p.getVert_mem_support i.1⟩
    have hi_eq := (hp.getVert_eq_end_iff (by omega : i.1 ≤ p.length)).mp heq
    omega
  have hinv_lt : ∀ u : (treeClosure hT r).neighborSet v, T.dist r u.1 < T.dist r v := by
    intro u
    have hu : u.1 ≠ v ∧ hT.IsAncestor r u.1 v := by simpa [hnbhd] using u.2
    simpa [SimpleGraph.vertexLength_def] using hT.vertexLength_lt_of_isAncestor_ne hu.2 hu.1
  let e : Fin (T.dist r v) ≃ (treeClosure hT r).neighborSet v :=
    { toFun := fun i ↦ ⟨p.getVert i.1, he_mem i⟩
      invFun := fun u ↦ ⟨T.dist r u.1, hinv_lt u⟩
      left_inv := fun i ↦ Fin.ext (dist_getVert_uniquePath hT r v i.2.le)
      right_inv := fun u ↦ by
        apply Subtype.ext
        change p.getVert (T.dist r u.1) = u.1
        have hu : u.1 ≠ v ∧ hT.IsAncestor r u.1 v := by simpa [hnbhd] using u.2
        obtain ⟨k, hk_eq, hk_le⟩ :=
          SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ((hT.isAncestor_def r u.1 v).mp hu.2)
        have hdist_k : T.dist r u.1 = k := by
          rw [← hk_eq]; exact dist_getVert_uniquePath hT r v (hplen ▸ hk_le)
        rw [hdist_k, hk_eq] }
  let S : Set W := {w : W | w ≠ v}
  let r' : S := ⟨r, hvr.symm⟩
  have havoid : ∀ w : S, ∀ z ∈ (hT.uniquePath r w.1).support, z ∈ S := by
    intro w z hz hzv
    subst hzv
    exact w.2 (hno_desc w.1 ((hT.isAncestor_def r z w.1).mpr hz))
  let liftP (w : S) : (T.induce S).Walk r' w := (hT.uniquePath r w.1).induce S (havoid w)
  have hmap_lift (w : S) :
      (liftP w).map (SimpleGraph.Embedding.induce S).toHom = hT.uniquePath r w.1 :=
    SimpleGraph.Walk.map_induce (hT.uniquePath r w.1) (havoid w)
  have hconn' : (T.induce S).Connected :=
    (SimpleGraph.connected_iff _).mpr
      ⟨fun x y ↦ (liftP x).reachable.symm.trans (liftP y).reachable, ⟨r'⟩⟩
  have hT' : (T.induce S).IsTree := ⟨hconn', hT.isAcyclic.induce S⟩
  have huniq_eq (w : S) : hT'.uniquePath r' w = liftP w :=
    (hT'.uniquePath_eq_of_isPath
      (SimpleGraph.Walk.IsPath.of_map ((hmap_lift w).symm ▸ hT.uniquePath_isPath r w.1))).symm
  have hdist' (w : S) : (T.induce S).dist r' w = T.dist r w.1 := by
    rw [← hT'.uniquePath_length_eq_dist r' w, ← hT.uniquePath_length_eq_dist r w.1, huniq_eq w]
    apply Nat.add_right_cancel (m := 1)
    rw [← SimpleGraph.Walk.length_support, ← SimpleGraph.Walk.length_support,
      SimpleGraph.Walk.support_induce, List.length_attachWith]
  have hanc' (x y : S) : hT'.IsAncestor r' x y ↔ hT.IsAncestor r x.1 y.1 := by
    rw [hT'.isAncestor_def, hT.isAncestor_def, huniq_eq y]
    simp [liftP, SimpleGraph.Walk.support_induce]
  have hcl' : treeClosure hT' r' = (treeClosure hT r).induce S := by
    ext x y
    simp [treeClosure_adj, hanc', Subtype.ext_iff]
  exact ⟨v, hvr, hv_max, hv_pos, hno_desc, hnbhd,
    ⟨e, fun i ↦ dist_getVert_uniquePath hT r v i.2.le⟩, ⟨hT', hdist', hcl'⟩⟩

/-! ### 2. Treedepth -/

/-- A graph `G : SimpleGraph V` has treedepth at most `d` if `d = 0` and `V` is empty, or `d ≥ 1`
and `G` is isomorphic to a subgraph of `treeClosure hT r` for some rooted tree `(T, r)` on `Fin n`
of height at most `d - 1`. -/
def HasTreedepthLe {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  if d = 0 then IsEmpty V
  else ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n),
    rootedTreeHeight T r ≤ d - 1 ∧ G ⊑ treeClosure hT r

/-- Definitional expansion of `HasTreedepthLe`. -/
theorem hasTreedepthLe_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    HasTreedepthLe G d ↔
      (if d = 0 then IsEmpty V
       else ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n),
         rootedTreeHeight T r ≤ d - 1 ∧ G ⊑ treeClosure hT r) := Iff.rfl

/-- Having treedepth at most `0` is equivalent to having an empty vertex type. -/
@[simp, grind =]
theorem hasTreedepthLe_zero_iff {V : Type*} {G : SimpleGraph V} :
    HasTreedepthLe G 0 ↔ IsEmpty V := by
  simp [HasTreedepthLe]

/-- Having treedepth at most `d + 1` is equivalent to embedding as a subgraph into the closure of a
rooted tree on `Fin n` of height at most `d`. -/
@[simp, grind =]
theorem hasTreedepthLe_succ_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    HasTreedepthLe G (d + 1) ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n),
        rootedTreeHeight T r ≤ d ∧ G ⊑ treeClosure hT r := by
  simp [HasTreedepthLe]

/-- Monotonicity of `HasTreedepthLe` in the threshold `d`. -/
theorem HasTreedepthLe.mono {V : Type*} {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : HasTreedepthLe G d₁) (hd : d₁ ≤ d₂) : HasTreedepthLe G d₂ := by
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · rw [hasTreedepthLe_zero_iff] at h
    rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂
    · exact hasTreedepthLe_zero_iff.mpr h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d₂ ≠ 0)
      rw [hasTreedepthLe_succ_iff]
      refine ⟨1, ⊥, SimpleGraph.IsTree.of_subsingleton, 0, ?_, ?_⟩
      · rw [rootedTreeHeight_le_iff]
        intro v
        rw [Subsingleton.elim v 0, SimpleGraph.dist_self]
        exact Nat.zero_le k
      · exact ⟨⟨⟨isEmptyElim, fun {a} _ ↦ isEmptyElim a⟩, fun a ↦ isEmptyElim a⟩⟩
  · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d₁ ≠ 0)
    obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d₂ ≠ 0)
    rw [hasTreedepthLe_succ_iff] at h ⊢
    obtain ⟨n, T, hT, r, hht, hsub⟩ := h
    exact ⟨n, T, hT, r, hht.trans (by omega), hsub⟩

/-- Subgraph copies preserve `HasTreedepthLe`. -/
theorem HasTreedepthLe.of_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (f : H.Copy G) (h : HasTreedepthLe G d) : HasTreedepthLe H d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [hasTreedepthLe_zero_iff] at h ⊢
    exact Function.isEmpty f
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d ≠ 0)
    rw [hasTreedepthLe_succ_iff] at h ⊢
    obtain ⟨n, T, hT, r, hht, ⟨g⟩⟩ := h
    exact ⟨n, T, hT, r, hht, ⟨g.comp f⟩⟩

private lemma extend_tree_height_succ {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n) (hsub : G ⊑ treeClosure hT r) :
    ∃ (T' : SimpleGraph (Fin (n + 1))) (hT' : T'.IsTree) (r' : Fin (n + 1)),
      rootedTreeHeight T' r' = rootedTreeHeight T r + 1 ∧ G ⊑ treeClosure hT' r' := by
  let H : SimpleGraph (Fin (n + 1)) := T.map Fin.succ
  have h0_iso : ∀ b : Fin (n + 1), ¬H.Adj 0 b := by
    rintro _ ⟨_, x, _, _, h0, _⟩
    exact Fin.succ_ne_zero x h0
  have h0_nreach : ¬H.Reachable 0 r.succ := by
    rintro ⟨p⟩
    cases p with
    | cons hadj _ => exact h0_iso _ hadj
  have hH_acyc : H.IsAcyclic := by
    intro u c hc
    let sPos : Set (Fin (n + 1)) := Set.range Fin.succ
    have hsPos : ∀ z ∈ c.support, z ∈ sPos := by
      intro z hz
      cases z using Fin.cases with
      | zero =>
        let cRot := c.rotate 0 hz
        have hcRot : cRot.IsCycle := hc.rotate hz
        have hlen3 : 3 ≤ cRot.length := hcRot.three_le_length
        revert hlen3
        cases cRot with
        | nil => intro hlen; simp at hlen
        | cons hadj _ => intro _; exact (h0_iso _ hadj).elim
      | succ y => exact ⟨y, rfl⟩
    let isoMap : T ≃g H.induce sPos :=
      { toEquiv := Equiv.ofInjective Fin.succ (Fin.succ_injective n)
        map_rel_iff' := by
          intro x y
          rw [SimpleGraph.induce_adj]
          dsimp only [Equiv.ofInjective_apply, H, SimpleGraph.map_adj']
          refine ⟨?_, fun h ↦ ⟨(Fin.succ_injective n).ne h.ne, x, y, h, rfl, rfl⟩⟩
          rintro ⟨_, x', y', h, hx, hy⟩
          obtain rfl := Fin.succ_injective n hx
          obtain rfl := Fin.succ_injective n hy
          exact h }
    have hInd_acyc : (H.induce sPos).IsAcyclic := isoMap.isAcyclic_iff.mp hT.isAcyclic
    let cInd := c.induce sPos hsPos
    have hcInd : cInd.IsCycle :=
      SimpleGraph.Walk.IsCycle.of_map ((c.map_induce hsPos).symm ▸ hc)
    exact hInd_acyc cInd hcInd
  let T' : SimpleGraph (Fin (n + 1)) := H ⊔ SimpleGraph.edge 0 r.succ
  have hT'_acyc : T'.IsAcyclic := hH_acyc.sup_edge_of_not_reachable h0_nreach
  let emb : T →g T' :=
    { toFun := Fin.succ
      map_rel' := fun h ↦ Or.inl ⟨(Fin.succ_injective n).ne h.ne, _, _, h, rfl, rfl⟩ }
  have hadj0 : T'.Adj 0 (emb r) :=
    Or.inr (SimpleGraph.edge_adj _ _ _ _ |>.mpr ⟨Or.inl ⟨rfl, rfl⟩, (Fin.succ_ne_zero r).symm⟩)
  have hemb_inj : Function.Injective emb := Fin.succ_injective n
  let pathTo (x : Fin n) : T'.Walk 0 (emb x) := .cons hadj0 ((hT.uniquePath r x).map emb)
  have hpathTo_isPath (x : Fin n) : (pathTo x).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨(hT.uniquePath_isPath r x).map hemb_inj, ?_⟩
    rw [SimpleGraph.Walk.support_map]
    intro hmem
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hmem
    exact Fin.succ_ne_zero y hy
  have hT'_conn : T'.Connected := by
    refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩
    have hreach0 : ∀ z : Fin (n + 1), T'.Reachable 0 z := fun z ↦
      Fin.cases (.refl 0) (fun x ↦ (pathTo x).reachable) z
    exact (hreach0 a).symm.trans (hreach0 b)
  have hT' : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  have huniq (x : Fin n) : hT'.uniquePath 0 (emb x) = pathTo x :=
    (hT'.uniquePath_eq_of_isPath (hpathTo_isPath x)).symm
  have hdist_succ (x : Fin n) : T'.dist 0 x.succ = T.dist r x + 1 := by
    change T'.dist 0 (emb x) = T.dist r x + 1
    rw [← hT'.uniquePath_length_eq_dist 0 (emb x), huniq x, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_map, hT.uniquePath_length_eq_dist]
  have hht : rootedTreeHeight T' 0 = rootedTreeHeight T r + 1 := by
    apply le_antisymm
    · rw [rootedTreeHeight_le_iff]
      exact fun z ↦ Fin.cases (by simp)
        (fun x ↦ (hdist_succ x).trans_le
          (Nat.add_le_add_right (dist_le_rootedTreeHeight T r x) 1)) z
    · obtain ⟨v, hv⟩ := exists_dist_eq_rootedTreeHeight T r
      rw [← hv, ← hdist_succ v]
      exact dist_le_rootedTreeHeight T' 0 v.succ
  have hanc_succ {x y : Fin n} (hxy : hT.IsAncestor r x y) : hT'.IsAncestor 0 x.succ y.succ := by
    change hT'.IsAncestor 0 (emb x) (emb y)
    rw [hT'.isAncestor_def, huniq y, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_map,
      List.mem_cons]
    exact Or.inr (List.mem_map_of_mem ((hT.isAncestor_def r x y).mp hxy))
  let clCopy : (treeClosure hT r).Copy (treeClosure hT' 0) :=
    { toHom :=
        { toFun := Fin.succ
          map_rel' := fun h ↦ ⟨(Fin.succ_injective n).ne h.1, h.2.imp hanc_succ hanc_succ⟩ }
      injective' := Fin.succ_injective n }
  obtain ⟨f⟩ := hsub
  exact ⟨T', hT', 0, hht, ⟨clCopy.comp f⟩⟩

/-- For `1 ≤ d`, having treedepth at most `d` is equivalent to embedding into `treeClosure hT r`
for a rooted tree `(T, r)` on `Fin n` of height *equal* to `d - 1` (obtained by prepending a path
above the root when the initial tree has strictly smaller height). -/
theorem hasTreedepthLe_iff_exists_eq_height {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) :
    HasTreedepthLe G d ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n),
        rootedTreeHeight T r = d - 1 ∧ G ⊑ treeClosure hT r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d ≠ 0)
  simp only [hasTreedepthLe_succ_iff, Nat.add_sub_cancel]
  refine ⟨?_, fun ⟨n, T, hT, r, heq, hsub⟩ ↦ ⟨n, T, hT, r, heq.le, hsub⟩⟩
  rintro ⟨n, T, hT, r, hle, hsub⟩
  suffices ∀ m : ℕ, ∀ (n₀ : ℕ) (T₀ : SimpleGraph (Fin n₀)) (hT₀ : T₀.IsTree) (r₀ : Fin n₀),
      G ⊑ treeClosure hT₀ r₀ →
      ∃ (n₁ : ℕ) (T₁ : SimpleGraph (Fin n₁)) (hT₁ : T₁.IsTree) (r₁ : Fin n₁),
        rootedTreeHeight T₁ r₁ = rootedTreeHeight T₀ r₀ + m ∧ G ⊑ treeClosure hT₁ r₁ by
    obtain ⟨n₁, T₁, hT₁, r₁, hht₁, hsub₁⟩ := this (k - rootedTreeHeight T r) n T hT r hsub
    exact ⟨n₁, T₁, hT₁, r₁, by omega, hsub₁⟩
  intro m
  induction m with
  | zero => exact fun n₀ T₀ hT₀ r₀ hsub₀ ↦ ⟨n₀, T₀, hT₀, r₀, by simp, hsub₀⟩
  | succ m ih =>
    intro n₀ T₀ hT₀ r₀ hsub₀
    obtain ⟨n₁, T₁, hT₁, r₁, hht₁, hsub₁⟩ := ih n₀ T₀ hT₀ r₀ hsub₀
    obtain ⟨T₂, hT₂, r₂, hht₂, hsub₂⟩ := extend_tree_height_succ hT₁ r₁ hsub₁
    exact ⟨n₁ + 1, T₂, hT₂, r₂, by omega, hsub₂⟩

/-- If a finite graph `G : SimpleGraph V` satisfies `G ≤ treeClosure hT r` for a spanning tree `T`
on `V` whose distances from `r` are strictly less than `d`, then `HasTreedepthLe G d`. -/
theorem hasTreedepthLe_of_le_treeClosure {V : Type*} [Finite V] {G T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {d : ℕ} (hd : ∀ v : V, T.dist r v < d)
    (hle : G ≤ treeClosure hT r) : HasTreedepthLe G d := by
  cases nonempty_fintype V
  have hd_pos : 0 < d := by simpa using hd r
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d ≠ 0)
  rw [hasTreedepthLe_succ_iff]
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let T₀ : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ T.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.ne rfl⟩ }
  let iso : T ≃g T₀ := { toEquiv := e, map_rel_iff' := by intro a b; simp [T₀] }
  have hT₀ : T₀.IsTree := iso.isTree_iff.mp hT
  have huniq (v : V) : hT₀.uniquePath (iso.toHom r) (iso.toHom v) =
      (hT.uniquePath r v).map iso.toHom :=
    (hT₀.uniquePath_eq_of_isPath
      ((hT.uniquePath_isPath r v).map (f := iso.toHom) iso.injective)).symm
  have hht : rootedTreeHeight T₀ (e r) ≤ k := by
    rw [rootedTreeHeight_le_iff]
    intro i
    obtain ⟨v, rfl⟩ := e.surjective i
    have hdist : T₀.dist (iso.toHom r) (iso.toHom v) = T.dist r v := by
      rw [← hT₀.uniquePath_length_eq_dist, huniq v, SimpleGraph.Walk.length_map,
        hT.uniquePath_length_eq_dist]
    have hv := hd v
    change T₀.dist (iso.toHom r) (iso.toHom v) ≤ k
    omega
  have hanc (u v : V) (huv : hT.IsAncestor r u v) : hT₀.IsAncestor (e r) (e u) (e v) := by
    change hT₀.IsAncestor (iso.toHom r) (iso.toHom u) (iso.toHom v)
    rw [hT₀.isAncestor_def, huniq v, SimpleGraph.Walk.support_map]
    exact List.mem_map_of_mem ((hT.isAncestor_def r u v).mp huv)
  let f : G.Copy (treeClosure hT₀ (e r)) :=
    { toHom :=
        { toFun := e
          map_rel' := fun {u v} huv ↦ by
            have hcl := (treeClosure_adj hT r u v).mp (hle huv)
            exact ⟨e.injective.ne hcl.1, hcl.2.imp (hanc u v) (hanc v u)⟩ }
      injective' := e.injective }
  exact ⟨n, T₀, hT₀, e r, hht, ⟨f⟩⟩

/-- The *treedepth* of a simple graph `G`, defined as the least `d : ℕ` with `HasTreedepthLe G d`.
-/
noncomputable def treedepth {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | HasTreedepthLe G d}

/-- Definitional expansion of `treedepth`. -/
theorem treedepth_def {V : Type*} (G : SimpleGraph V) :
    treedepth G = sInf {d : ℕ | HasTreedepthLe G d} := rfl

/-- Every finite graph `G : SimpleGraph V` has treedepth at most `Nat.card V`, witnessed by the
path graph on `Fin (Nat.card V)`. -/
theorem hasTreedepthLe_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasTreedepthLe G (Nat.card V) := by
  cases nonempty_fintype V
  by_cases hempty : IsEmpty V
  · rw [Finite.card_eq_zero_iff.mpr hempty, hasTreedepthLe_zero_iff]
    exact hempty
  · rw [not_isEmpty_iff] at hempty
    have hpos : 0 < Nat.card V := Nat.card_pos
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : Nat.card V ≠ 0)
    rw [hm, hasTreedepthLe_succ_iff]
    let T := SimpleGraph.pathGraph (m + 1)
    have hT : T.IsTree := SimpleGraph.isTree_pathGraph_add_one m
    let r : Fin (m + 1) := 0
    have hht : rootedTreeHeight T r ≤ m := by
      rw [rootedTreeHeight_le_iff]
      intro v
      rw [← hT.uniquePath_length_eq_dist r v]
      have hlt := (hT.uniquePath_isPath r v).length_lt
      rw [Fintype.card_fin] at hlt
      omega
    have hcl_top : treeClosure hT r = ⊤ := by
      ext u v
      simp only [treeClosure_adj, SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
      rcases le_total u v with huv | hvu
      · exact Or.inl ((hT.isAncestor_def r u v).mpr
          (SimpleGraph.Walk.mem_support_hasse_of_ge_of_le (Fin (m + 1)) (hT.uniquePath r v)
            (Fin.zero_le u) huv))
      · exact Or.inr ((hT.isAncestor_def r v u).mpr
          (SimpleGraph.Walk.mem_support_hasse_of_ge_of_le (Fin (m + 1)) (hT.uniquePath r u)
            (Fin.zero_le v) hvu))
    have hcard_eq : Fintype.card V = m + 1 := by rw [← Nat.card_eq_fintype_card, hm]
    let e : V ≃ Fin (m + 1) := (Fintype.equivFin V).trans (finCongr hcard_eq)
    let f : G.Copy (treeClosure hT r) :=
      { toHom :=
          { toFun := e
            map_rel' := fun huv ↦ by
              rw [hcl_top, SimpleGraph.top_adj]
              exact e.injective.ne huv.ne }
        injective' := e.injective }
    exact ⟨m + 1, T, hT, r, hht, ⟨f⟩⟩

/-- Every finite graph attains its `treedepth`. -/
theorem hasTreedepthLe_treedepth {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasTreedepthLe G (treedepth G) := by
  have hmem : sInf {d : ℕ | HasTreedepthLe G d} ∈ {d : ℕ | HasTreedepthLe G d} :=
    Nat.sInf_mem ⟨Nat.card V, hasTreedepthLe_natCard G⟩
  exact hmem

/-- On a finite vertex type, `treedepth G ≤ d` holds iff `HasTreedepthLe G d`. -/
theorem treedepth_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ} :
    treedepth G ≤ d ↔ HasTreedepthLe G d :=
  ⟨fun h ↦ (hasTreedepthLe_treedepth G).mono h, fun h ↦ Nat.sInf_le h⟩

/-- A finite graph has `treedepth G = 0` if and only if its vertex type is empty. -/
theorem treedepth_eq_zero_iff_isEmpty {V : Type*} [Finite V] {G : SimpleGraph V} :
    treedepth G = 0 ↔ IsEmpty V := by
  rw [← Nat.le_zero, treedepth_le_iff, hasTreedepthLe_zero_iff]

/-- Every finite graph satisfies `treedepth G ≤ Nat.card V`. -/
theorem treedepth_le_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    treedepth G ≤ Nat.card V :=
  treedepth_le_iff.mpr (hasTreedepthLe_natCard G)

/-- Treedepth is monotone under subgraph copies between finite graphs. -/
theorem treedepth_le_of_copy {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H.Copy G) : treedepth H ≤ treedepth G :=
  treedepth_le_iff.mpr ((hasTreedepthLe_treedepth G).of_copy f)

/-! ### 3. Depth-First Search Trees, Dirac's Lemma, and Circumference-Treedepth Bound -/

private lemma exists_adj_of_walk_to_root {V : Type*} {G : SimpleGraph V} {r x : V}
    (p : G.Walk x r) (hx : x ≠ r) :
    ∃ (z : V) (hz : z ≠ r), G.Adj r z ∧
      (G.induce {w : V | w ≠ r}).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
  suffices ∀ {u v : V} (w : G.Walk u v) (hvr : v = r) (hur : u ≠ r),
      ∃ (z : V) (hz : z ≠ r), G.Adj r z ∧
        (G.induce {y : V | y ≠ r}).Reachable ⟨u, hur⟩ ⟨z, hz⟩ from
    this p rfl hx
  intro u v w
  induction w with
  | nil => intro hvr hur; exact (hur hvr).elim
  | @cons a b c hab q ih =>
    intro hcr har
    by_cases hbr : b = r
    · subst hbr
      exact ⟨a, har, hab.symm, .refl _⟩
    · obtain ⟨z, hz, hadj, hreach⟩ := ih hcr hbr
      exact ⟨z, hz, hadj, (SimpleGraph.induce_adj.mpr hab).reachable.trans hreach⟩

/-- Every finite connected graph `G` rooted at `r` admits a depth-first search spanning tree
`T ≤ G` whose ancestor closure `treeClosure hT r` contains `G` as a spanning subgraph. -/
theorem exists_dfs_tree_le_treeClosure {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (r : V) :
    ∃ (T : SimpleGraph V) (hT : T.IsTree), T ≤ G ∧ G ≤ treeClosure hT r := by
  let rec aux : ∀ (n : ℕ) {W : Type _} [Finite W] {H : SimpleGraph W},
      Nat.card W = n → H.Connected → ∀ r₀ : W,
        ∃ (T : SimpleGraph W) (hT : T.IsTree), T ≤ H ∧ H ≤ treeClosure hT r₀ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W _ H hcard hconn r₀
      classical
      cases nonempty_fintype W
      have _ : Nonempty W := hconn.nonempty
      by_cases hn1 : n ≤ 1
      · have _ : Subsingleton W := Finite.card_le_one_iff_subsingleton.mp (hcard ▸ hn1)
        exact ⟨⊥, SimpleGraph.IsTree.of_subsingleton, bot_le,
          fun u v huv ↦ (huv.ne (Subsingleton.elim u v)).elim⟩
      · let S : Set W := {x : W | x ≠ r₀}
        let H' : SimpleGraph S := H.induce S
        let U (C : H'.ConnectedComponent) : Set W :=
          {x : W | ∃ hx : x ≠ r₀, H'.connectedComponentMk ⟨x, hx⟩ = C}
        have hU_disj {C₁ C₂ : H'.ConnectedComponent} {x : W}
            (h₁ : x ∈ U C₁) (h₂ : x ∈ U C₂) : C₁ = C₂ := h₁.2.symm.trans h₂.2
        have hroot_child (C : H'.ConnectedComponent) : ∃ z : U C, H.Adj r₀ z.1 := by
          obtain ⟨y, hy⟩ := C.nonempty_supp
          obtain ⟨p⟩ := hconn y.1 r₀
          obtain ⟨z, hz, hadj, hreach⟩ := exists_adj_of_walk_to_root p y.2
          exact ⟨⟨z, hz, hy ▸ (SimpleGraph.ConnectedComponent.sound hreach).symm⟩, hadj⟩
        choose rC hrC_adj using hroot_child
        have hU_conn (C : H'.ConnectedComponent) : (H.induce (U C)).Connected := by
          refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨rC C⟩⟩
          obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (a.2.2.trans b.2.2.symm)
          have liftComp : ∀ {u v : S} (w : H'.Walk u v) (hu : H'.connectedComponentMk u = C)
              (hv : H'.connectedComponentMk v = C),
              (H.induce (U C)).Reachable ⟨u.1, u.2, hu⟩ ⟨v.1, v.2, hv⟩ := by
            intro u v w hu hv
            induction w with
            | nil => exact .refl _
            | @cons x y z hxy w' ihw =>
              have hy : H'.connectedComponentMk y = C :=
                (SimpleGraph.ConnectedComponent.sound hxy.reachable).symm.trans hu
              have hadjU : (H.induce (U C)).Adj ⟨x.1, x.2, hu⟩ ⟨y.1, y.2, hy⟩ :=
                SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp hxy)
              exact hadjU.reachable.trans (ihw hy hv)
          exact liftComp q a.2.2 b.2.2
        have hU_card (C : H'.ConnectedComponent) : Nat.card (U C) < n := by
          have _ : Fintype (U C) := Fintype.ofFinite (U C)
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have hsub : (Finset.univ.image (Subtype.val : U C → W)) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
            refine ⟨r₀, Finset.mem_univ r₀, ?_⟩
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            rintro ⟨x, hxr⟩
            exact x.2.1 hxr
          simpa [Finset.card_image_of_injective _ Subtype.val_injective] using
            Finset.card_lt_card hsub
        choose TC hTC hTC_le hTC_cl using
          fun C ↦ ih (Nat.card (U C)) (hU_card C) rfl (hU_conn C) (rC C)
        let T : SimpleGraph W :=
          { Adj := fun u v ↦
              (u = r₀ ∧ ∃ C, v = (rC C).1) ∨
              (v = r₀ ∧ ∃ C, u = (rC C).1) ∨
              ∃ (C : H'.ConnectedComponent) (hu : u ∈ U C) (hv : v ∈ U C),
                (TC C).Adj ⟨u, hu⟩ ⟨v, hv⟩
            symm := ⟨by
              rintro u v (⟨rfl, C, rfl⟩ | ⟨rfl, C, rfl⟩ | ⟨C, hu, hv, h⟩)
              · exact Or.inr (Or.inl ⟨rfl, C, rfl⟩)
              · exact Or.inl ⟨rfl, C, rfl⟩
              · exact Or.inr (Or.inr ⟨C, hv, hu, h.symm⟩)⟩
            loopless := ⟨by
              rintro u (⟨rfl, C, h⟩ | ⟨rfl, C, h⟩ | ⟨C, _, _, h⟩)
              · exact (rC C).2.1 h.symm
              · exact (rC C).2.1 h.symm
              · exact h.ne rfl⟩ }
        have hT_le : T ≤ H := by
          rintro u v (⟨rfl, C, rfl⟩ | ⟨rfl, C, rfl⟩ | ⟨C, _, _, h⟩)
          · exact hrC_adj C
          · exact (hrC_adj C).symm
          · exact SimpleGraph.induce_adj.mp (hTC_le C h)
        let embC (C : H'.ConnectedComponent) : TC C →g T :=
          { toFun := Subtype.val, map_rel' := fun {a b} h ↦ Or.inr (Or.inr ⟨C, a.2, b.2, h⟩) }
        have hadj_rC (C : H'.ConnectedComponent) : T.Adj r₀ (embC C (rC C)) := Or.inl ⟨rfl, C, rfl⟩
        let pathT (C : H'.ConnectedComponent) (x : U C) : T.Walk r₀ (embC C x) :=
          .cons (hadj_rC C) (((hTC C).uniquePath (rC C) x).map (embC C))
        have hpathT_isPath (C : H'.ConnectedComponent) (x : U C) : (pathT C x).IsPath := by
          rw [SimpleGraph.Walk.cons_isPath_iff]
          refine ⟨((hTC C).uniquePath_isPath (rC C) x).map Subtype.val_injective, ?_⟩
          rw [SimpleGraph.Walk.support_map]
          intro hmem
          obtain ⟨y, _, hy⟩ := List.mem_map.mp hmem
          exact y.2.1 hy
        have hT_conn : T.Connected := by
          refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨r₀⟩⟩
          have hreach0 (z : W) : T.Reachable r₀ z := by
            by_cases hzr : z = r₀
            · subst hzr; exact .refl z
            · exact (pathT (H'.connectedComponentMk ⟨z, hzr⟩) ⟨z, hzr, rfl⟩).reachable
          exact (hreach0 a).symm.trans (hreach0 b)
        have stayInComp : ∀ {a b : W} (w : T.Walk a b) (hw : r₀ ∉ w.support)
            {C : H'.ConnectedComponent} (ha : a ∈ U C),
            ∃ (hb : b ∈ U C) (q : (TC C).Walk ⟨a, ha⟩ ⟨b, hb⟩), q.map (embC C) = w := by
          intro a b w hw C ha
          induction w with
          | nil => exact ⟨ha, .nil, rfl⟩
          | @cons x y z hadj w' ihw =>
            have hxr : x ≠ r₀ := fun h ↦ hw (by simp [h])
            have hyr : y ≠ r₀ := fun h ↦ hw (List.mem_cons_of_mem x (h ▸ w'.start_mem_support))
            rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨C', hx', hy', hadj'⟩
            · exact (hxr rfl).elim
            · exact (hyr rfl).elim
            · obtain rfl : C' = C := hU_disj hx' ha
              obtain ⟨hz, q', hq'⟩ := ihw (fun h ↦ hw (by simp [h])) hy'
              exact ⟨hz, .cons hadj' q', by simp [hq', embC]⟩
        have hT_acyc : T.IsAcyclic := by
          intro u c hc
          by_cases hr_mem : r₀ ∈ c.support
          · let c' := c.rotate r₀ hr_mem
            have hc' : c'.IsCycle := hc.rotate hr_mem
            have hlen3 : 3 ≤ c'.length := hc'.three_le_length
            revert hc' hlen3
            cases c' with
            | nil => intro _ hlen; simp at hlen
            | @cons _ v₁ _ hadj₁ q =>
              intro hc' hlen3
              have hq_path : q.IsPath := ((SimpleGraph.Walk.cons_isCycle_iff _ _).mp hc').1
              have hq_nnil : ¬q.Nil := by
                rw [SimpleGraph.Walk.not_nil_iff_lt_length]
                have : 2 ≤ q.length := by simpa using hlen3
                omega
              let v₂ := q.penultimate
              have hv₂_adj : T.Adj v₂ r₀ := q.adj_penultimate hq_nnil
              have hv₁_ne_v₂ : v₁ ≠ v₂ := by
                have hpen := SimpleGraph.Walk.penultimate_cons_of_not_nil hadj₁ q hq_nnil
                simpa [hpen] using hc'.snd_ne_penultimate
              have hv₁_ne : r₀ ≠ v₁ := hadj₁.ne
              have hv₂_ne : v₂ ≠ r₀ := hv₂_adj.ne
              obtain ⟨C₁, hv₁_eq⟩ : ∃ C₁, v₁ = (rC C₁).1 := by
                rcases hadj₁ with ⟨_, C₁, hv₁⟩ | ⟨hr, _⟩ | ⟨_, hu, _, _⟩
                exacts [⟨C₁, hv₁⟩, (hv₁_ne hr.symm).elim, (hu.1 rfl).elim]
              obtain ⟨C₂, hv₂_eq⟩ : ∃ C₂, v₂ = (rC C₂).1 := by
                rcases hv₂_adj with ⟨hr, _⟩ | ⟨_, C₂, hv₂⟩ | ⟨_, _, hv, _⟩
                exacts [(hv₂_ne hr).elim, ⟨C₂, hv₂⟩, (hv.1 rfl).elim]
              have hv₂_supp : v₂ ∈ q.support := q.getVert_mem_support (q.length - 1)
              have hr_nmem : r₀ ∉ (q.takeUntil v₂ hv₂_supp).support :=
                SimpleGraph.Walk.endpoint_notMem_support_takeUntil hq_path hv₂_supp hv₂_ne.symm
              obtain ⟨hv₂_mem₁, _, _⟩ :=
                stayInComp (q.takeUntil v₂ hv₂_supp) hr_nmem (hv₁_eq ▸ (rC C₁).2)
              obtain rfl : C₂ = C₁ := hU_disj (hv₂_eq ▸ (rC C₂).2) hv₂_mem₁
              exact hv₁_ne_v₂ (hv₁_eq.trans hv₂_eq.symm)
          · have hur : u ≠ r₀ := fun h ↦ hr_mem (h ▸ c.start_mem_support)
            obtain ⟨_, q, hq⟩ :=
              stayInComp c hr_mem (C := H'.connectedComponentMk ⟨u, hur⟩) ⟨hur, rfl⟩
            exact (hTC _).isAcyclic q (SimpleGraph.Walk.IsCycle.of_map (hq ▸ hc))
        have hT : T.IsTree := ⟨hT_conn, hT_acyc⟩
        have huniq_T (C : H'.ConnectedComponent) (x : U C) :
            hT.uniquePath r₀ (embC C x) = pathT C x :=
          (hT.uniquePath_eq_of_isPath (hpathT_isPath C x)).symm
        have hanc_T (C : H'.ConnectedComponent) (x y : U C)
            (hxy : (hTC C).IsAncestor (rC C) x y) : hT.IsAncestor r₀ x.1 y.1 := by
          change hT.IsAncestor r₀ (embC C x) (embC C y)
          rw [hT.isAncestor_def, huniq_T C y, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_map, List.mem_cons]
          exact Or.inr (List.mem_map_of_mem (((hTC C).isAncestor_def (rC C) x y).mp hxy))
        have hH_cl : H ≤ treeClosure hT r₀ := by
          intro u v huv
          refine ⟨huv.ne, ?_⟩
          by_cases hur : u = r₀
          · exact Or.inl (hur ▸ hT.isAncestor_root r₀ v)
          · by_cases hvr : v = r₀
            · exact Or.inr (hvr ▸ hT.isAncestor_root r₀ u)
            · have hadj' : H'.Adj ⟨u, hur⟩ ⟨v, hvr⟩ := SimpleGraph.induce_adj.mpr huv
              let C := H'.connectedComponentMk ⟨u, hur⟩
              let u' : U C := ⟨u, hur, rfl⟩
              let v' : U C := ⟨v, hvr, (SimpleGraph.ConnectedComponent.sound hadj'.reachable).symm⟩
              have hclU := (treeClosure_adj (hTC C) (rC C) u' v').mp
                (hTC_cl C (SimpleGraph.induce_adj.mpr huv))
              exact hclU.2.imp (hanc_T C u' v') (hanc_T C v' u')
        exact ⟨T, hT, hT_le, hH_cl⟩
  exact aux (Nat.card V) rfl hG r

private lemma isPath_dropUntil_of_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {c : G.Walk x x} (hc : c.IsCycle) (hy : y ∈ c.support) (hxy : x ≠ y) :
    (c.dropUntil y hy).IsPath := by
  have hidx_pos : 0 < c.support.idxOf y := by
    by_contra h0
    have hi0 : c.support.idxOf y = 0 := by omega
    have hget := c.getVert_support_idxOf hy
    rw [hi0, SimpleGraph.Walk.getVert_zero] at hget
    exact hxy hget
  rw [c.dropUntil_eq_drop hy]
  exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hc.isPath_drop hidx_pos)

private lemma chord_length_bound {V : Type*} [Finite V] {G : SimpleGraph V}
    {w₀ : V} {c₀ : G.Walk w₀ w₀} (hc₀ : c₀.IsCycle) {x y : V}
    (hx : x ∈ c₀.support) (hy : y ∈ c₀.support) (hxy : x ≠ y)
    {Q : G.Walk x y} (hQ : Q.IsPath)
    (hint : ∀ z ∈ Q.support, z ≠ x → z ≠ y → z ∉ c₀.support) :
    2 * Q.length + c₀.length ≤ 2 * G.circumference := by
  classical
  have hm_ge3 : 3 ≤ c₀.length := hc₀.three_le_length
  have hm_le : c₀.length ≤ G.circumference :=
    SimpleGraph.HasCycleOfLength.le_circumference ⟨w₀, c₀, hc₀, rfl⟩
  by_cases hQ1 : Q.length ≤ 1
  · omega
  · let c₁ := c₀.rotate x hx
    have hc₁ : c₁.IsCycle := hc₀.rotate hx
    have hc₁_len : c₁.length = c₀.length := by
      dsimp only [c₁, SimpleGraph.Walk.rotate]
      rw [SimpleGraph.Walk.length_append, add_comm, ← SimpleGraph.Walk.length_append,
        c₀.take_spec hx]
    have hy₁ : y ∈ c₁.support := (c₀.mem_support_rotate_iff x hx).mpr hy
    have hsupp_iff (z : V) : z ∈ c₁.support ↔ z ∈ c₀.support := c₀.mem_support_rotate_iff x hx
    let A₁ : G.Walk x y := c₁.takeUntil y hy₁
    let A₂ : G.Walk x y := (c₁.dropUntil y hy₁).reverse
    have hA₁_path : A₁.IsPath := hc₁.isPath_takeUntil hy₁
    have hA₂_path : A₂.IsPath := (isPath_dropUntil_of_isCycle hc₁ hy₁ hxy).reverse
    have hlen_sum : A₁.length + A₂.length = c₀.length := by
      dsimp only [A₁, A₂]
      rw [SimpleGraph.Walk.length_reverse, ← SimpleGraph.Walk.length_append, c₁.take_spec hy₁,
        hc₁_len]
    have hdisj₁ : Q.InternallyDisjoint A₁ := by
      rw [SimpleGraph.Walk.internallyDisjoint_def]
      intro z hzQ hzA₁
      have hzc₀ := (hsupp_iff z).mp (c₁.support_takeUntil_subset_support hy₁ hzA₁)
      by_contra hne; push Not at hne
      exact hint z hzQ hne.1 hne.2 hzc₀
    have hdisj₂ : Q.InternallyDisjoint A₂ := by
      rw [SimpleGraph.Walk.internallyDisjoint_def]
      intro z hzQ hzA₂
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzA₂
      have hzc₀ := (hsupp_iff z).mp (c₁.support_dropUntil_subset_support hy₁ hzA₂)
      by_contra hne; push Not at hne
      exact hint z hzQ hne.1 hne.2 hzc₀
    let z₀ := Q.snd
    have hz₀Q : z₀ ∈ Q.support := Q.getVert_mem_support 1
    have hzx : z₀ ≠ x := fun h ↦ by
      have := (hQ.getVert_eq_start_iff (by omega : 1 ≤ Q.length)).mp h; omega
    have hzy : z₀ ≠ y := fun h ↦ by
      have := (hQ.getVert_eq_end_iff (by omega : 1 ≤ Q.length)).mp h; omega
    have hz₀c₀ : z₀ ∉ c₀.support := hint z₀ hz₀Q hzx hzy
    have hne₁ : Q ≠ A₁ := fun heq ↦ by
      have hzA₁ : z₀ ∈ A₁.support := heq ▸ hz₀Q
      exact hz₀c₀ ((hsupp_iff z₀).mp (c₁.support_takeUntil_subset_support hy₁ hzA₁))
    have hne₂ : Q ≠ A₂ := fun heq ↦ by
      have hzA₂ : z₀ ∈ A₂.support := heq ▸ hz₀Q
      have hz_drop : z₀ ∈ (c₁.dropUntil y hy₁).support := by simpa [A₂] using hzA₂
      exact hz₀c₀ ((hsupp_iff z₀).mp (c₁.support_dropUntil_subset_support hy₁ hz_drop))
    have hle₁ : Q.length + A₁.length ≤ G.circumference := by
      simpa [SimpleGraph.Walk.length_append] using SimpleGraph.HasCycleOfLength.le_circumference
        ⟨x, Q.append A₁.reverse, hdisj₁.isCycle_append_reverse hQ hA₁_path hne₁, rfl⟩
    have hle₂ : Q.length + A₂.length ≤ G.circumference := by
      simpa [SimpleGraph.Walk.length_append] using SimpleGraph.HasCycleOfLength.le_circumference
        ⟨x, Q.append A₂.reverse, hdisj₂.isCycle_append_reverse hQ hA₂_path hne₂, rfl⟩
    omega

/-- Every path `p` in a finite `2`-vertex-connected graph `G` satisfies
`2 * p.length ≤ G.circumference * (G.circumference - 1)`. -/
theorem two_mul_length_le_circumference_mul_sub_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    2 * p.length ≤ G.circumference * (G.circumference - 1) := by
  classical
  cases nonempty_fintype V
  rcases Nat.eq_zero_or_pos p.length with h0 | hpos
  · simp [h0]
  · have huv : u ≠ v := by
      rintro rfl
      have hpos' : 0 < p.length := hpos
      rw [← SimpleGraph.Walk.not_nil_iff_lt_length] at hpos'
      exact hpos' (hp.nil_iff_eq.mpr rfl)
    obtain ⟨c₀, hc₀, hvc₀⟩ := hG.exists_isCycle_mem_support huv
    let F : Finset V := c₀.support.toFinset
    have hmemF (z : V) : z ∈ F ↔ z ∈ c₀.support := List.mem_toFinset
    have hF_card : F.card = c₀.length := by
      have htail_eq : F = c₀.support.tail.toFinset := by
        ext z
        simp only [F, List.mem_toFinset]
        rw [← c₀.cons_tail_support, List.mem_cons]
        exact ⟨fun h ↦ h.elim (fun hzu ↦ hzu ▸ c₀.end_mem_tail_support hc₀.not_nil) id, Or.inr⟩
      rw [htail_eq, List.toFinset_card_of_nodup hc₀.support_nodup, List.length_tail,
        c₀.length_support, Nat.add_sub_cancel]
    have hstep : ∀ (n : ℕ) {x y : V} (q : G.Walk x y),
        q.length = n → q.IsPath → x ∈ F → y ∈ F → x ≠ y →
        2 * q.length + (q.support.countP (· ∈ F) - 1) * c₀.length ≤
          (q.support.countP (· ∈ F) - 1) * (2 * G.circumference) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x y q hqn hq hx hy hxy
        cases q with
        | nil => exact (hxy rfl).elim
        | @cons _ w _ hadj q' =>
          obtain ⟨b, B, W₂, rfl, hbF, hB_avoid, hB_cnt⟩ :=
            SimpleGraph.Walk.exists_eq_append_of_exists_mem_support F q'
              ⟨y, q'.end_mem_support, hy⟩
          let Q : G.Walk x b := .cons hadj B
          have hq_eq : SimpleGraph.Walk.cons hadj (B.append W₂) = Q.append W₂ := rfl
          have hQ_path : Q.IsPath := SimpleGraph.Walk.IsPath.of_append_left (hq_eq ▸ hq)
          have hW₂_path : W₂.IsPath := SimpleGraph.Walk.IsPath.of_append_right (hq_eq ▸ hq)
          have hxb : x ≠ b := fun h ↦ SimpleGraph.Walk.not_nil_cons (hQ_path.nil_iff_eq.mpr h)
          have hQ_avoid (z : V) (hz : z ∈ Q.support) (hzx : z ≠ x) (hzb : z ≠ b)
              (hzc₀ : z ∈ c₀.support) : False := by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            exact hB_avoid z (hz.resolve_left hzx) hzb ((hmemF z).mpr hzc₀)
          have hQ_bound :=
            chord_length_bound hc₀ ((hmemF x).mp hx) ((hmemF b).mp hbF) hxb hQ_path hQ_avoid
          have hQ_cnt : Q.support.countP (· ∈ F) = 2 := by simp [Q, hx, hB_cnt]
          by_cases hby : b = y
          · subst hby
            have hW₂_nil : W₂ = .nil := by
              cases W₂ with
              | nil => rfl
              | cons _ _ =>
                exact (SimpleGraph.Walk.not_nil_cons (hW₂_path.nil_iff_eq.mpr rfl)).elim
            subst hW₂_nil
            have hsupp : (SimpleGraph.Walk.cons hadj (B.append .nil)).support = Q.support := by
              simp [Q]
            have hlenQ : (SimpleGraph.Walk.cons hadj (B.append .nil)).length = Q.length := by
              simp [Q]
            rw [hsupp, hQ_cnt, hlenQ]
            simpa using hQ_bound
          · have hW₂_lt : W₂.length < n := by
              rw [← hqn, hq_eq, SimpleGraph.Walk.length_append]
              have : 0 < Q.length := by simp [Q]
              omega
            have hih := ih W₂.length hW₂_lt W₂ rfl hW₂_path hbF hy hby
            have hW₂_split : W₂.support.countP (· ∈ F) =
                W₂.support.tail.countP (· ∈ F) + 1 := by
              rw [← W₂.cons_tail_support, List.countP_cons]; simp [hbF, add_comm]
            have hW₂_cnt_ge2 : 2 ≤ W₂.support.countP (· ∈ F) := by
              have hy_tail := W₂.end_mem_tail_support (SimpleGraph.Walk.not_nil_of_ne hby)
              have hpos_tail : 0 < W₂.support.tail.countP (· ∈ F) :=
                List.countP_pos_iff.mpr ⟨y, hy_tail, decide_eq_true hy⟩
              omega
            have hcnt_eq : (Q.append W₂).support.countP (· ∈ F) =
                W₂.support.countP (· ∈ F) + 1 := by
              rw [SimpleGraph.Walk.support_append, List.countP_append, hQ_cnt]; omega
            have hsub_eq : W₂.support.countP (· ∈ F) + 1 - 1 =
                1 + (W₂.support.countP (· ∈ F) - 1) := by omega
            rw [hq_eq, SimpleGraph.Walk.length_append, hcnt_eq, hsub_eq, add_mul, one_mul,
              add_mul, one_mul]
            omega
    have hmain := hstep p.length p rfl hp ((hmemF u).mpr c₀.start_mem_support)
      ((hmemF v).mpr hvc₀) huv
    let s := p.support.countP (· ∈ F)
    have hs_le_m : s ≤ c₀.length := by
      dsimp only [s]
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hp.support_nodup.filter _), ← hF_card]
      exact Finset.card_le_card fun z hz ↦ of_decide_eq_true (List.mem_filter.mp
        (List.mem_toFinset.mp hz)).2
    have hm_ge3 : 3 ≤ c₀.length := hc₀.three_le_length
    have hm_le_c : c₀.length ≤ G.circumference :=
      SimpleGraph.HasCycleOfLength.le_circumference ⟨u, c₀, hc₀, rfl⟩
    have h1 : 2 * p.length ≤ (s - 1) * (2 * G.circumference - c₀.length) := by
      have := Nat.mul_sub (s - 1) (2 * G.circumference) c₀.length
      change 2 * p.length + (s - 1) * c₀.length ≤ (s - 1) * (2 * G.circumference) at hmain
      omega
    have h2 : (s - 1) * (2 * G.circumference - c₀.length) ≤
        (c₀.length - 1) * (2 * G.circumference - c₀.length) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (c₀.length - 1) * (2 * G.circumference - c₀.length) ≤
        G.circumference * (G.circumference - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, c₀.length = k + 3 := ⟨c₀.length - 3, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, G.circumference = c₀.length + d :=
        ⟨G.circumference - c₀.length, by omega⟩
      rw [hd, hk]
      have hsub1 : k + 3 - 1 = k + 2 := by omega
      have hsub2 : 2 * (k + 3 + d) - (k + 3) = k + 3 + 2 * d := by omega
      have hsub3 : k + 3 + d - 1 = k + 2 + d := by omega
      rw [hsub1, hsub2, hsub3]
      nlinarith
    exact (h1.trans h2).trans h3

private lemma not_isAcyclic_of_isVertexConnected_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) : ¬G.IsAcyclic := by
  have hcard : 3 ≤ Nat.card V := hG.add_one_le_natCard (n := 2)
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨c, hc, _⟩ := hG.exists_isCycle_mem_support huv
  exact fun hacyc ↦ hacyc c hc

/-- Dirac's path-cycle bound: in any finite `2`-vertex-connected simple graph `G`, if `p` is a path,
then `G` contains a cycle of length strictly greater than $\sqrt{2 \, \mathrm{length}(p)}$. -/
theorem exists_isCycle_sqrt_two_mul_lt_length {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ Real.sqrt (2 * (p.length : ℝ)) < c.length := by
  have hnot_acyc := not_isAcyclic_of_isVertexConnected_two hG
  have h3 : 3 ≤ G.circumference := SimpleGraph.three_le_circumference hnot_acyc
  obtain ⟨w, c, hc, hlen⟩ :=
    SimpleGraph.hasCycleOfLength_iff.mp (SimpleGraph.hasCycleOfLength_circumference hnot_acyc)
  have hbound := two_mul_length_le_circumference_mul_sub_one hG hp
  have hlt_nat : 2 * p.length < c.length ^ 2 := by
    rw [hlen]
    obtain ⟨k, hk⟩ : ∃ k, G.circumference = k + 3 := ⟨G.circumference - 3, by omega⟩
    rw [hk] at hbound ⊢
    have hsub : k + 3 - 1 = k + 2 := by omega
    rw [hsub] at hbound
    nlinarith
  have hlt_real : (2 : ℝ) * (p.length : ℝ) < (c.length : ℝ) ^ 2 := by exact_mod_cast hlt_nat
  have hpos : (0 : ℝ) < (c.length : ℝ) := by exact_mod_cast (by omega : 0 < c.length)
  exact ⟨w, c, hc, (Real.sqrt_lt' hpos).mpr hlt_real⟩

/-- Existential-length formulation of Dirac's path-cycle bound: if a finite `2`-vertex-connected
graph `G` contains a path of length `ℓ`, then `G` contains a cycle of length strictly greater than
$\sqrt{2\ell}$. -/
theorem exists_isCycle_sqrt_two_mul_lt_of_hasPath {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {ℓ : ℕ}
    (hpath : ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = ℓ) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ Real.sqrt (2 * (ℓ : ℝ)) < c.length := by
  obtain ⟨u, v, p, hp, rfl⟩ := hpath
  exact exists_isCycle_sqrt_two_mul_lt_length hG p hp

/-- Every finite `2`-vertex-connected graph `G` has treedepth at most `G.circumference ^ 2 / 2`. -/
theorem treedepth_le_circumference_sq_div_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) : treedepth G ≤ G.circumference ^ 2 / 2 := by
  have hconn : G.Connected := hG.connected (by decide)
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨T, hT, hTG, hGcl⟩ := exists_dfs_tree_le_treeClosure hconn r
  have h3 : 3 ≤ G.circumference :=
    SimpleGraph.three_le_circumference (not_isAcyclic_of_isVertexConnected_two hG)
  refine treedepth_le_iff.mpr (hasTreedepthLe_of_le_treeClosure hT r (fun v ↦ ?_) hGcl)
  let pG := (hT.uniquePath r v).mapLe hTG
  have hpG : pG.IsPath := (hT.uniquePath_isPath r v).mapLe hTG
  have hbound := two_mul_length_le_circumference_mul_sub_one hG hpG
  rw [SimpleGraph.Walk.length_mapLe, hT.uniquePath_length_eq_dist] at hbound
  have hsq : 2 * T.dist r v + 2 ≤ G.circumference ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, G.circumference = k + 3 := ⟨G.circumference - 3, by omega⟩
    rw [hk] at hbound ⊢
    have hsub : k + 3 - 1 = k + 2 := by omega
    rw [hsub] at hbound
    nlinarith
  omega

/-- Real-valued treedepth bound for finite `2`-vertex-connected graphs:
$\mathrm{treedepth}(G) \le \frac{1}{2} c(G)^2$. -/
theorem treedepth_le_half_circumference_sq {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) :
    (treedepth G : ℝ) ≤ (G.circumference : ℝ) ^ 2 / 2 := by
  have hnat := treedepth_le_circumference_sq_div_two hG
  have hreal : (2 : ℝ) * (treedepth G : ℝ) ≤ (G.circumference : ℝ) ^ 2 := by
    exact_mod_cast (by omega : 2 * treedepth G ≤ G.circumference ^ 2)
  linarith

/-! ### 4. Sylvester-Type Sequences, Golomb's Constant, and Doubly Exponential Bounds -/

/-- Sylvester's sequence $s_0 = 1$, $s_{n+1} = 1 + \prod_{i=0}^n s_i$. -/
def sylvesterSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + ∏ i : Fin (n + 1), sylvesterSeq i.1
termination_by n => n
decreasing_by exact i.2

/-- Initial value `sylvesterSeq 0 = 1`. -/
@[simp, grind =]
theorem sylvesterSeq_zero : sylvesterSeq 0 = 1 := by rw [sylvesterSeq]

/-- Step equation for `sylvesterSeq`. -/
@[simp, grind =]
theorem sylvesterSeq_succ (n : ℕ) :
    sylvesterSeq (n + 1) = 1 + ∏ i ∈ Finset.range (n + 1), sylvesterSeq i := by
  rw [sylvesterSeq, ← Fin.prod_univ_eq_prod_range]

/-- Two-guess Sylvester sequence $a_0 = 1$, $a_{n+1} = 1 + 2 \prod_{i=0}^n a_i$. -/
def twoGuessSylvesterSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + 2 * ∏ i : Fin (n + 1), twoGuessSylvesterSeq i.1
termination_by n => n
decreasing_by exact i.2

/-- Initial value `twoGuessSylvesterSeq 0 = 1`. -/
@[simp, grind =]
theorem twoGuessSylvesterSeq_zero : twoGuessSylvesterSeq 0 = 1 := by rw [twoGuessSylvesterSeq]

/-- Step equation for `twoGuessSylvesterSeq`. -/
@[simp, grind =]
theorem twoGuessSylvesterSeq_succ (n : ℕ) :
    twoGuessSylvesterSeq (n + 1) = 1 + 2 * ∏ i ∈ Finset.range (n + 1), twoGuessSylvesterSeq i := by
  rw [twoGuessSylvesterSeq, ← Fin.prod_univ_eq_prod_range]

/-- Exact value `twoGuessSylvesterSeq 1 = 3`. -/
theorem twoGuessSylvesterSeq_one : twoGuessSylvesterSeq 1 = 3 := by simp [twoGuessSylvesterSeq_succ]

/-- Exact value `twoGuessSylvesterSeq 2 = 7`. -/
theorem twoGuessSylvesterSeq_two : twoGuessSylvesterSeq 2 = 7 := by
  simp [Finset.prod_range_succ, twoGuessSylvesterSeq_succ]

/-- Exact value `twoGuessSylvesterSeq 3 = 43`. -/
theorem twoGuessSylvesterSeq_three : twoGuessSylvesterSeq 3 = 43 := by
  simp [Finset.prod_range_succ, twoGuessSylvesterSeq_succ]

/-- Exact value `twoGuessSylvesterSeq 4 = 1807`. -/
theorem twoGuessSylvesterSeq_four : twoGuessSylvesterSeq 4 = 1807 := by
  simp [Finset.prod_range_succ, twoGuessSylvesterSeq_succ]

/-- For `1 ≤ n`, `sylvesterSeq (n + 1) = twoGuessSylvesterSeq n`. -/
theorem sylvesterSeq_succ_eq_twoGuessSylvesterSeq {n : ℕ} (hn : 1 ≤ n) :
    sylvesterSeq (n + 1) = twoGuessSylvesterSeq n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [Finset.prod_range_succ, sylvesterSeq_succ]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [sylvesterSeq_succ, twoGuessSylvesterSeq_succ]
      congr 1
      have hsplit : (∏ i ∈ Finset.range (m + 2), sylvesterSeq i) =
          sylvesterSeq 0 * (∏ j ∈ Finset.range (m + 1), sylvesterSeq (j + 1)) := by
        simpa [mul_comm] using Finset.prod_range_succ' sylvesterSeq (m + 1)
      have hsplit2 : (∏ j ∈ Finset.range (m + 1), sylvesterSeq (j + 1)) =
          sylvesterSeq 1 * (∏ k ∈ Finset.range m, sylvesterSeq (k + 2)) := by
        simpa [mul_comm] using Finset.prod_range_succ' (fun j ↦ sylvesterSeq (j + 1)) m
      have hsplit_a : (∏ i ∈ Finset.range (m + 1), twoGuessSylvesterSeq i) =
          twoGuessSylvesterSeq 0 * (∏ k ∈ Finset.range m, twoGuessSylvesterSeq (k + 1)) := by
        simpa [mul_comm] using Finset.prod_range_succ' twoGuessSylvesterSeq m
      have hprod_eq : (∏ k ∈ Finset.range m, sylvesterSeq (k + 2)) =
          ∏ k ∈ Finset.range m, twoGuessSylvesterSeq (k + 1) :=
        Finset.prod_congr rfl fun k hk ↦ ih (k + 1) (by rw [Finset.mem_range] at hk; omega)
          (by omega)
      have hs1 : sylvesterSeq 1 = 2 := by simp [sylvesterSeq_succ]
      rw [hsplit, hsplit2, hsplit_a, hprod_eq, sylvesterSeq_zero, hs1, twoGuessSylvesterSeq_zero]
      ring

/-- Every term of `twoGuessSylvesterSeq` is strictly positive. -/
theorem twoGuessSylvesterSeq_pos (n : ℕ) : 0 < twoGuessSylvesterSeq n := by
  cases n with
  | zero => simp
  | succ _ => rw [twoGuessSylvesterSeq_succ]; omega

/-- Quadratic recurrence $a_{n+1} = a_n^2 - a_n + 1$ for `1 ≤ n`. -/
theorem twoGuessSylvesterSeq_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    twoGuessSylvesterSeq (n + 1) = twoGuessSylvesterSeq n ^ 2 - twoGuessSylvesterSeq n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let P := ∏ i ∈ Finset.range (m + 1), twoGuessSylvesterSeq i
  have h1 : twoGuessSylvesterSeq (m + 1) = 1 + 2 * P := twoGuessSylvesterSeq_succ m
  have h2 : twoGuessSylvesterSeq (m + 2) = 1 + 2 * (P * (1 + 2 * P)) := by
    rw [twoGuessSylvesterSeq_succ, Finset.prod_range_succ, h1]
  rw [h2, h1]
  have hle : 1 + 2 * P ≤ (1 + 2 * P) ^ 2 := Nat.le_self_pow two_ne_zero _
  zify [hle]
  ring

/-- The sequence `twoGuessSylvesterSeq` is strictly increasing. -/
theorem strictMono_twoGuessSylvesterSeq : StrictMono twoGuessSylvesterSeq := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases n with _ | m
  · simp
  · have hge3 : 3 ≤ twoGuessSylvesterSeq (m + 1) := by
      rw [twoGuessSylvesterSeq_succ]
      have hP : 1 ≤ ∏ i ∈ Finset.range (m + 1), twoGuessSylvesterSeq i :=
        Finset.one_le_prod fun i _ ↦ twoGuessSylvesterSeq_pos i
      omega
    have hrec := twoGuessSylvesterSeq_succ_eq (Nat.succ_pos m)
    change twoGuessSylvesterSeq (m + 1) < twoGuessSylvesterSeq (m + 2)
    change twoGuessSylvesterSeq (m + 2) =
      twoGuessSylvesterSeq (m + 1) ^ 2 - twoGuessSylvesterSeq (m + 1) + 1 at hrec
    rw [hrec]
    have : 3 * twoGuessSylvesterSeq (m + 1) ≤ twoGuessSylvesterSeq (m + 1) ^ 2 := by nlinarith
    omega

/-- Golomb's strictly increasing lower approximations
$u_n = (a_{n+1} - \frac{1}{2})^{2^{-n}}$ ($n \ge 0$). -/
noncomputable def golombLowerSeq (n : ℕ) : ℝ :=
  ((twoGuessSylvesterSeq (n + 1) : ℝ) - 1 / 2) ^ ((1 / 2 : ℝ) ^ n)

/-- Definitional expansion of `golombLowerSeq`. -/
theorem golombLowerSeq_def (n : ℕ) :
    golombLowerSeq n = ((twoGuessSylvesterSeq (n + 1) : ℝ) - 1 / 2) ^ ((1 / 2 : ℝ) ^ n) := rfl

/-- Golomb's strictly decreasing upper approximations
$v_n = (b_n + \frac{1}{4 b_n})^{2^{-n}}$ where $b_n = a_{n+1} - \frac{1}{2}$. -/
noncomputable def golombUpperSeq (n : ℕ) : ℝ :=
  let b : ℝ := (twoGuessSylvesterSeq (n + 1) : ℝ) - 1 / 2
  (b + 1 / (4 * b)) ^ ((1 / 2 : ℝ) ^ n)

/-- Definitional expansion of `golombUpperSeq`. -/
theorem golombUpperSeq_def (n : ℕ) :
    golombUpperSeq n =
      (((twoGuessSylvesterSeq (n + 1) : ℝ) - 1 / 2) +
        1 / (4 * ((twoGuessSylvesterSeq (n + 1) : ℝ) - 1 / 2))) ^ ((1 / 2 : ℝ) ^ n) := rfl

/-- Golomb's constant $\theta = \sup_{n \ge 0} (a_{n+1} - \frac{1}{2})^{2^{-n}} \approx 2.553317$.
-/
noncomputable def golombTheta : ℝ :=
  sSup (Set.range golombLowerSeq)

/-- Definitional expansion of `golombTheta`. -/
theorem golombTheta_def : golombTheta = sSup (Set.range golombLowerSeq) := rfl

private lemma golombBase_ge_five_halves (n : ℕ) :
    (5 / 2 : ℝ) ≤ (twoGuessSylvesterSeq (n + 1) : ℝ) - 1 / 2 := by
  have h3 : 3 ≤ twoGuessSylvesterSeq (n + 1) :=
    twoGuessSylvesterSeq_one ▸ strictMono_twoGuessSylvesterSeq.monotone (Nat.succ_pos n)
  have h3r : (3 : ℝ) ≤ (twoGuessSylvesterSeq (n + 1) : ℝ) := by exact_mod_cast h3
  linarith

private lemma golombBase_succ (n : ℕ) :
    (twoGuessSylvesterSeq (n + 2) : ℝ) - 1 / 2 =
      ((twoGuessSylvesterSeq (n + 1) : ℝ) - 1 / 2) ^ 2 + 1 / 4 := by
  have hrec := twoGuessSylvesterSeq_succ_eq (Nat.succ_pos n)
  have hle : twoGuessSylvesterSeq (n + 1) ≤ twoGuessSylvesterSeq (n + 1) ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  have hcast : (twoGuessSylvesterSeq (n + 2) : ℝ) =
      (twoGuessSylvesterSeq (n + 1) : ℝ) ^ 2 - (twoGuessSylvesterSeq (n + 1) : ℝ) + 1 := by
    rw [hrec, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
  rw [hcast]
  ring

private lemma sq_rpow_half_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ 2) ^ ((1 / 2 : ℝ) ^ (n + 1)) = x ^ ((1 / 2 : ℝ) ^ n) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  congr 1
  ring

/-- `golombLowerSeq` is strictly increasing. -/
theorem strictMono_golombLowerSeq : StrictMono golombLowerSeq := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hb0 : 0 ≤ (twoGuessSylvesterSeq (n + 1) : ℝ) - 1 / 2 := by
    linarith [golombBase_ge_five_halves n]
  rw [golombLowerSeq_def, golombLowerSeq_def, golombBase_succ n, ← sq_rpow_half_pow hb0 n]
  exact Real.rpow_lt_rpow (sq_nonneg _) (by linarith) (by positivity)

/-- `golombUpperSeq` is strictly decreasing. -/
theorem strictAnti_golombUpperSeq : StrictAnti golombUpperSeq := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  let x := (twoGuessSylvesterSeq (n + 1) : ℝ) - 1 / 2
  let y := (twoGuessSylvesterSeq (n + 2) : ℝ) - 1 / 2
  have hx : (5 / 2 : ℝ) ≤ x := golombBase_ge_five_halves n
  have hy_eq : y = x ^ 2 + 1 / 4 := golombBase_succ n
  have hx_pos : 0 < x := by linarith
  have hy_ge : (13 / 2 : ℝ) ≤ y := by nlinarith
  have hy_pos : 0 < y := by linarith
  have h4y : (1 : ℝ) / (4 * y) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h16x : 0 < (1 : ℝ) / (16 * x ^ 2) := by positivity
  have hsq_eq : (x + 1 / (4 * x)) ^ 2 = y + 1 / 4 + 1 / (16 * x ^ 2) := by
    rw [hy_eq]; field_simp; ring
  change (y + 1 / (4 * y)) ^ ((1 / 2 : ℝ) ^ (n + 1)) < (x + 1 / (4 * x)) ^ ((1 / 2 : ℝ) ^ n)
  rw [← sq_rpow_half_pow (by positivity) n]
  exact Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity)

private lemma golombLowerSeq_lt_golombUpperSeq (m k : ℕ) :
    golombLowerSeq m < golombUpperSeq k := by
  let N := max m k
  have hm := strictMono_golombLowerSeq.monotone (le_max_left m k)
  have hk := strictAnti_golombUpperSeq.antitone (le_max_right m k)
  have hN : golombLowerSeq N < golombUpperSeq N := by
    rw [golombLowerSeq_def, golombUpperSeq_def]
    have hb_pos : 0 < (twoGuessSylvesterSeq (N + 1) : ℝ) - 1 / 2 := by
      linarith [golombBase_ge_five_halves N]
    have hpos_inv : 0 < 1 / (4 * ((twoGuessSylvesterSeq (N + 1) : ℝ) - 1 / 2)) := by positivity
    exact Real.rpow_lt_rpow hb_pos.le (by linarith) (by positivity)
  exact (hm.trans_lt hN).trans_le hk

private lemma bddAbove_range_golombLowerSeq : BddAbove (Set.range golombLowerSeq) :=
  ⟨golombUpperSeq 0, by rintro _ ⟨m, rfl⟩; exact (golombLowerSeq_lt_golombUpperSeq m 0).le⟩

/-- `golombLowerSeq` converges to `golombTheta` along `Filter.atTop`. -/
theorem tendsto_golombLowerSeq :
    Filter.Tendsto golombLowerSeq Filter.atTop (nhds golombTheta) :=
  tendsto_atTop_isLUB strictMono_golombLowerSeq.monotone
    (isLUB_csSup ⟨golombLowerSeq 0, ⟨0, rfl⟩⟩ bddAbove_range_golombLowerSeq)

/-- Sharp rational enclosure $2.5533 < \theta < 2.5534$ for Golomb's constant `golombTheta`. -/
theorem golombTheta_bounds :
    (25533 / 10000 : ℝ) < golombTheta ∧ golombTheta < 25534 / 10000 := by
  have hle_theta : golombLowerSeq 3 ≤ golombTheta :=
    le_csSup bddAbove_range_golombLowerSeq ⟨3, rfl⟩
  have htheta_le : golombTheta ≤ golombUpperSeq 3 :=
    csSup_le ⟨golombLowerSeq 0, ⟨0, rfl⟩⟩
      (by rintro _ ⟨m, rfl⟩; exact (golombLowerSeq_lt_golombUpperSeq m 3).le)
  have hb3 : (twoGuessSylvesterSeq 4 : ℝ) - 1 / 2 = 3613 / 2 := by
    rw [twoGuessSylvesterSeq_four]; norm_num
  have hexp : ((1 / 2 : ℝ) ^ 3) = (8 : ℝ)⁻¹ := by norm_num
  have h8 : (((8 : ℕ) : ℝ) * (8 : ℝ)⁻¹) = 1 := by norm_num
  have hlow : (25533 / 10000 : ℝ) < golombLowerSeq 3 := by
    rw [golombLowerSeq_def, hb3, hexp]
    have hpow : (25533 / 10000 : ℝ) ^ (8 : ℕ) < 3613 / 2 := by norm_num
    have h1 := Real.rpow_lt_rpow (by positivity) hpow (by positivity : (0 : ℝ) < (8 : ℝ)⁻¹)
    rwa [← Real.rpow_natCast (25533 / 10000 : ℝ) 8,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 25533 / 10000), h8, Real.rpow_one] at h1
  have hhigh : golombUpperSeq 3 < 25534 / 10000 := by
    rw [golombUpperSeq_def, hb3, hexp]
    have hpow : (3613 / 2 : ℝ) + 1 / (4 * (3613 / 2)) < (25534 / 10000 : ℝ) ^ (8 : ℕ) := by
      norm_num
    have h1 := Real.rpow_lt_rpow (by positivity) hpow (by positivity : (0 : ℝ) < (8 : ℝ)⁻¹)
    rwa [← Real.rpow_natCast (25534 / 10000 : ℝ) 8,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 25534 / 10000), h8, Real.rpow_one] at h1
  exact ⟨hlow.trans_le hle_theta, htheta_le.trans_lt hhigh⟩

/-- Golomb's constant satisfies $\theta < \frac{64}{25} = 2.56$. -/
theorem golombTheta_lt_sixty_four_div_twenty_five : golombTheta < 64 / 25 := by
  linarith [golombTheta_bounds.2]

/-- Doubly exponential Golomb bound $a_n \le \theta^{2^{n-1}} + \frac{1}{2}$ for all `1 ≤ n`. -/
theorem twoGuessSylvesterSeq_le_golombTheta {n : ℕ} (hn : 1 ≤ n) :
    (twoGuessSylvesterSeq n : ℝ) ≤ golombTheta ^ (2 ^ (n - 1)) + 1 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hle : golombLowerSeq k ≤ golombTheta :=
    le_csSup bddAbove_range_golombLowerSeq ⟨k, rfl⟩
  have hb_nn : 0 ≤ (twoGuessSylvesterSeq (k + 1) : ℝ) - 1 / 2 := by
    linarith [golombBase_ge_five_halves k]
  have hu_nn : 0 ≤ golombLowerSeq k := by rw [golombLowerSeq_def]; positivity
  have hpow : (golombLowerSeq k) ^ (2 ^ k) ≤ golombTheta ^ (2 ^ k) :=
    pow_le_pow_left₀ hu_nn hle (2 ^ k)
  have hlhs : (golombLowerSeq k) ^ (2 ^ k) = (twoGuessSylvesterSeq (k + 1) : ℝ) - 1 / 2 := by
    rw [golombLowerSeq_def, ← Real.rpow_natCast _ (2 ^ k), ← Real.rpow_mul hb_nn]
    have hexp : (1 / 2 : ℝ) ^ k * ((2 ^ k : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    rw [hexp, Real.rpow_one]
  linarith

/-- Strict rational-base doubly exponential bound $a_n < (\frac{64}{25})^{2^{n-1}} + \frac{1}{2}$
for all `1 ≤ n`. -/
theorem twoGuessSylvesterSeq_lt_sixty_four_div_twenty_five {n : ℕ} (hn : 1 ≤ n) :
    (twoGuessSylvesterSeq n : ℝ) < (64 / 25 : ℝ) ^ (2 ^ (n - 1)) + 1 / 2 := by
  have hle := twoGuessSylvesterSeq_le_golombTheta hn
  have htheta_nn : 0 ≤ golombTheta := by linarith [golombTheta_bounds.1]
  have hlt : golombTheta ^ (2 ^ (n - 1)) < (64 / 25 : ℝ) ^ (2 ^ (n - 1)) :=
    pow_lt_pow_left₀ golombTheta_lt_sixty_four_div_twenty_five htheta_nn (by positivity)
  linarith

/-! ### 5. Concrete Non-Degenerate Witness ($K_{2,3}$) -/

private lemma k23_adj_inl_inr (i : Fin 2) (j : Fin 3) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) :=
  Or.inl ⟨Sum.isLeft_inl, Sum.isRight_inr⟩

private lemma k23_adj_inr_inl (j : Fin 3) (i : Fin 2) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr j) (Sum.inl i) :=
  Or.inr ⟨Sum.isRight_inr, Sum.isLeft_inl⟩

/-- The complete bipartite graph $K_{2,3}$ on `Fin 2 ⊕ Fin 3` is `2`-vertex-connected. -/
theorem isVertexConnected_two_k23 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsVertexConnected 2 :=
  SimpleGraph.isVertexConnected_two_completeBipartiteGraph_fin2 (by decide)

/-- The complete bipartite graph $K_{2,3}$ has circumference `4`. -/
theorem circumference_k23 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).circumference = 4 := by
  apply le_antisymm (SimpleGraph.circumference_completeBipartiteGraph_fin2_le_four 3)
  refine SimpleGraph.HasCycleOfLength.le_circumference ⟨Sum.inl 0,
    SimpleGraph.Walk.cons (k23_adj_inl_inr 0 0)
      (SimpleGraph.Walk.cons (k23_adj_inr_inl 0 1)
        (SimpleGraph.Walk.cons (k23_adj_inl_inr 1 1)
          (SimpleGraph.Walk.cons (k23_adj_inr_inl 1 0) .nil))), ?_, rfl⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    decide
  · decide

/-- Instantiation of Dirac's path-cycle bound on $K_{2,3}$ along a Hamiltonian path of length `4`,
producing a cycle of length strictly greater than $\sqrt{8}$. -/
theorem exists_isCycle_sqrt_eight_lt_k23 :
    ∃ (w : Fin 2 ⊕ Fin 3) (c : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk w w),
      c.IsCycle ∧ Real.sqrt 8 < c.length := by
  let p : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (Sum.inr 0) (Sum.inr 2) :=
    SimpleGraph.Walk.cons (k23_adj_inr_inl 0 0)
      (SimpleGraph.Walk.cons (k23_adj_inl_inr 0 1)
        (SimpleGraph.Walk.cons (k23_adj_inr_inl 1 1)
          (SimpleGraph.Walk.cons (k23_adj_inl_inr 1 2) .nil)))
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    decide
  have hplen : p.length = 4 := rfl
  obtain ⟨w, c, hc, hlt⟩ := exists_isCycle_sqrt_two_mul_lt_length isVertexConnected_two_k23 p hp
  rw [hplen, show (2 : ℝ) * ((4 : ℕ) : ℝ) = 8 by norm_num] at hlt
  exact ⟨w, c, hc, hlt⟩

/-- Instantiation of the circumference-treedepth bound on $K_{2,3}$, yielding
$\mathrm{treedepth}(K_{2,3}) \le 8$. -/
theorem treedepth_k23_le_eight :
    treedepth (completeBipartiteGraph (Fin 2) (Fin 3)) ≤ 8 := by
  have h := treedepth_le_circumference_sq_div_two isVertexConnected_two_k23
  rw [circumference_k23] at h
  exact h

end Papers.arxiv_2109_13422
