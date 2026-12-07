module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Ray Zhang, "When Janson meets
   McDiarmid: Bounded difference inequalities under graph-dependence", arXiv:2110.05374,
   https://arxiv.org/abs/2110.05374, DOI: https://doi.org/10.1016/j.spl.2021.109272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2110_05374.ForestOrdering

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Fringe Subtrees, Non-Adjacent Prefix/Suffix Partitions, and Forest Combinatorics

Develops fringe subtrees (`fringeSubtreeIdx`), prefix/suffix vertex-index partitions, Observations 1
and 2 separating fringe subtrees from non-fringe prefixes and non-parent suffixes, the bijection
between non-root vertices and edges in finite forests, and the fractional chromatic number of
nontrivial acyclic graphs, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_05374.fringeSubtreeIdx`, `mem_fringeSubtreeIdx_iff_dist`,
  `mem_fringeSubtreeIdx_self`, `fringeSubtreeIdx_subset_le`,
  `mem_fringeSubtreeIdx_symm_of_adj`.
- `Papers.arxiv_2110_05374.prefixFinset`, `strictPrefixFinset`, `suffixFinset`,
  `nonFringePrefixFinset`, `nonParentSuffixFinset`,
  `not_adj_of_mem_fringeSubtreeIdx_of_mem_nonFringePrefixFinset`,
  `not_adj_of_mem_fringeSubtreeIdx_of_mem_nonParentSuffixFinset`,
  `not_adj_of_mem_image_fringeSubtreeIdx`.
- `Papers.arxiv_2110_05374.sum_nonroot_eq_sum_edgeFinset`,
  `sum_nonroot_add_sq_eq_sum_edgeFinset`, `sum_root_sq_eq_sum_compMin_sq`,
  `sum_root_sq_eq_min_sq_of_isTree`,
  `card_edgeFinset_add_card_connectedComponent_of_isAcyclic`,
  `fractionalChromaticNumber_eq_two_of_isAcyclic`,
  `fractionalChromaticNumber_eq_two_of_isTree`.

## Source correspondence

Corresponds to `main1.tex` (`arXiv:2110.05374v2`):
- Remark `\label{re}` (lines 396--404):
  `card_edgeFinset_add_card_connectedComponent_of_isAcyclic`,
  `fractionalChromaticNumber_eq_two_of_isAcyclic`, `fractionalChromaticNumber_eq_two_of_isTree`.
- Lemma `\label{lm:indepofxi}` and Observations 1--2 (lines 941--964):
  `fringeSubtreeIdx`, `nonFringePrefixFinset`, `nonParentSuffixFinset`,
  `not_adj_of_mem_fringeSubtreeIdx_of_mem_nonFringePrefixFinset`,
  `not_adj_of_mem_fringeSubtreeIdx_of_mem_nonParentSuffixFinset`,
  `not_adj_of_mem_image_fringeSubtreeIdx`.
- Denominator identities in Proofs of Theorems `\label{tree}` and `\label{forest}`
  (lines 1095--1108): `sum_nonroot_add_sq_eq_sum_edgeFinset`, `sum_root_sq_eq_sum_compMin_sq`,
  `sum_root_sq_eq_min_sq_of_isTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_05374

open SimpleGraph

/-! ### 1. Fringe Subtrees, Partitions, and Observations 1 and 2 -/

section FringeAndPartitions

variable {V : Type*} [Fintype V]

/-- The finset of indices `j` in the fringe subtree rooted at `i`, i.e., vertices in the same
connected component whose image under `forestOrder G c` is a descendant of `forestOrder G c i` in
`C.toSimpleGraph` rooted at `forestCompRoot G c C`. -/
noncomputable def fringeSubtreeIdx (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : Finset (Fin (Fintype.card V)) := by
  classical
  let u := forestOrder G c i
  let C := G.connectedComponentMk u
  let r := forestCompRoot G c C
  let hC := hG.isTree_connectedComponent C
  exact Finset.univ.filter fun j ↦
    ∃ hj : forestOrder G c j ∈ C.supp,
      hC.IsAncestor ⟨r, forestCompRoot_mem_supp G c C⟩ ⟨u, rfl⟩ ⟨forestOrder G c j, hj⟩

/-- Geodesic characterization of `fringeSubtreeIdx`: `j` lies in the fringe subtree of `i` iff
`forestOrder G c j` lies in the same component as `forestOrder G c i` and `forestOrder G c i`
lies on a shortest path from the component root to `forestOrder G c j`. -/
theorem mem_fringeSubtreeIdx_iff_dist {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i j : Fin (Fintype.card V)} :
    j ∈ fringeSubtreeIdx G hG c i ↔
      G.connectedComponentMk (forestOrder G c j) =
          G.connectedComponentMk (forestOrder G c i) ∧
        G.dist (forestCompRoot G c (G.connectedComponentMk (forestOrder G c i)))
            (forestOrder G c i) +
          G.dist (forestOrder G c i) (forestOrder G c j) =
          G.dist (forestCompRoot G c (G.connectedComponentMk (forestOrder G c i)))
            (forestOrder G c j) := by
  classical
  let u := forestOrder G c i
  let C := G.connectedComponentMk u
  let r := forestCompRoot G c C
  let hr := forestCompRoot_mem_supp G c C
  let hC := hG.isTree_connectedComponent C
  dsimp only [fringeSubtreeIdx]
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hj, hanc⟩
    refine ⟨(C.mem_supp_iff _).mp hj, ?_⟩
    rwa [hC.isAncestor_iff_dist_add_dist_eq, dist_connectedComponent_toSimpleGraph C hr rfl,
      dist_connectedComponent_toSimpleGraph C rfl hj,
      dist_connectedComponent_toSimpleGraph C hr hj] at hanc
  · rintro ⟨hcomp, hdist⟩
    have hj : forestOrder G c j ∈ C.supp := (C.mem_supp_iff _).mpr hcomp
    refine ⟨Finset.mem_univ j, hj, ?_⟩
    rw [hC.isAncestor_iff_dist_add_dist_eq, dist_connectedComponent_toSimpleGraph C hr rfl,
      dist_connectedComponent_toSimpleGraph C rfl hj,
      dist_connectedComponent_toSimpleGraph C hr hj]
    exact hdist

@[simp]
theorem mem_fringeSubtreeIdx_self {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : i ∈ fringeSubtreeIdx G hG c i := by
  rw [mem_fringeSubtreeIdx_iff_dist]
  exact ⟨rfl, by simp⟩

/-- Every vertex in `fringeSubtreeIdx G hG c i` belongs to the connected component of `i`. -/
theorem fringeSubtreeIdx_subset_comp {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i j : Fin (Fintype.card V)} (hj : j ∈ fringeSubtreeIdx G hG c i) :
    G.connectedComponentMk (forestOrder G c j) = G.connectedComponentMk (forestOrder G c i) :=
  ((mem_fringeSubtreeIdx_iff_dist hG c).mp hj).1

/-- Every proper descendant in `fringeSubtreeIdx G hG c i` has index strictly less than `i`. -/
theorem lt_of_mem_fringeSubtreeIdx_ne {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i j : Fin (Fintype.card V)} (hj : j ∈ fringeSubtreeIdx G hG c i) (hne : j ≠ i) : j < i := by
  obtain ⟨hcomp, hdist⟩ := (mem_fringeSubtreeIdx_iff_dist hG c).mp hj
  let C := G.connectedComponentMk (forestOrder G c i)
  have hi_supp : forestOrder G c i ∈ C.supp := rfl
  have hj_supp : forestOrder G c j ∈ C.supp := (C.mem_supp_iff _).mpr hcomp
  have hne_v : forestOrder G c i ≠ forestOrder G c j :=
    fun h ↦ hne ((forestOrder G c).injective h).symm
  have hpos : 0 < G.dist (forestOrder G c i) (forestOrder G c j) :=
    (C.reachable_of_mem_supp hi_supp hj_supp).pos_dist_of_ne hne_v
  change G.dist (forestCompRoot G c C) (forestOrder G c i) +
      G.dist (forestOrder G c i) (forestOrder G c j) =
    G.dist (forestCompRoot G c C) (forestOrder G c j) at hdist
  simpa only [Equiv.symm_apply_apply] using
    lt_of_same_comp_of_dist_lt G c hj_supp hi_supp (by omega)

/-- Every vertex in the fringe subtree of `i` has index at most `i`. -/
theorem fringeSubtreeIdx_subset_le {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i j : Fin (Fintype.card V)} (hj : j ∈ fringeSubtreeIdx G hG c i) : j ≤ i :=
  if hji : j = i then hji.le else (lt_of_mem_fringeSubtreeIdx_ne hG c hj hji).le

/-- Boundary characterization of `fringeSubtreeIdx G hG c i`: any neighbor `u` of a vertex in the
fringe subtree either also lies in the fringe subtree or is the parent of `forestOrder G c i`. -/
theorem mem_fringeSubtreeIdx_symm_of_adj {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i j : Fin (Fintype.card V)} (hj : j ∈ fringeSubtreeIdx G hG c i) {u : V}
    (hadj : G.Adj (forestOrder G c j) u) :
    (forestOrder G c).symm u ∈ fringeSubtreeIdx G hG c i ∨
      forestParentIdx G hG c i = some ((forestOrder G c).symm u) := by
  classical
  let C := G.connectedComponentMk (forestOrder G c i)
  let r := forestCompRoot G c C
  let hr := forestCompRoot_mem_supp G c C
  let hC := hG.isTree_connectedComponent C
  have hj_supp : forestOrder G c j ∈ C.supp :=
    (C.mem_supp_iff _).mpr (fringeSubtreeIdx_subset_comp hG c hj)
  have hu_supp : u ∈ C.supp := C.mem_supp_of_adj_mem_supp hj_supp hadj
  have hj_anc : hC.IsAncestor ⟨r, hr⟩ ⟨forestOrder G c i, rfl⟩ ⟨forestOrder G c j, hj_supp⟩ := by
    dsimp only [fringeSubtreeIdx] at hj
    exact (Finset.mem_filter.mp hj).2.choose_spec
  have hadj_sub : C.toSimpleGraph.Adj ⟨forestOrder G c j, hj_supp⟩ ⟨u, hu_supp⟩ :=
    (C.toSimpleGraph_adj hj_supp hu_supp).mpr hadj
  have mk_mem : ∀ hanc : hC.IsAncestor ⟨r, hr⟩ ⟨forestOrder G c i, rfl⟩ ⟨u, hu_supp⟩,
      (forestOrder G c).symm u ∈ fringeSubtreeIdx G hG c i := fun hanc ↦ by
    dsimp only [fringeSubtreeIdx]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcomp_u : forestOrder G c ((forestOrder G c).symm u) ∈ C.supp := by
      simpa only [Equiv.apply_symm_apply] using hu_supp
    exact ⟨hcomp_u, by simpa only [Equiv.apply_symm_apply] using hanc⟩
  rcases (hC.adj_iff_isChild_or_isChild (o := ⟨r, hr⟩)).mp hadj_sub with hchild | hpar
  · exact Or.inl (mk_mem (hC.isAncestor_trans hj_anc hchild.isAncestor))
  · by_cases hji : j = i
    · right
      subst hji
      have hlen := hpar.vertexLength_eq
      rw [vertexLength_def, vertexLength_def,
        dist_connectedComponent_toSimpleGraph C hr hu_supp,
        dist_connectedComponent_toSimpleGraph C hr rfl] at hlen
      rw [forestParentIdx_eq_some_iff, Equiv.apply_symm_apply]
      exact ⟨hadj, hlen.symm⟩
    · left
      have hanc_par := (hC.isAncestor_iff_eq_or_isAncestor_treeParent hpar.ne_root).mp hj_anc
      have hne_v : forestOrder G c i ≠ forestOrder G c j :=
        fun h ↦ hji ((forestOrder G c).injective h).symm
      have hne_sub : (⟨forestOrder G c i, rfl⟩ : C) ≠ ⟨forestOrder G c j, hj_supp⟩ :=
        fun h ↦ hne_v (congrArg Subtype.val h)
      have hanc' := hanc_par.resolve_left hne_sub
      rw [hC.isAncestor_treeParent_of_isChild hpar] at hanc'
      exact mk_mem hanc'

/-- Index-level form of `mem_fringeSubtreeIdx_symm_of_adj`. -/
theorem mem_fringeSubtreeIdx_of_adj {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i j k : Fin (Fintype.card V)} (hj : j ∈ fringeSubtreeIdx G hG c i)
    (hadj : G.Adj (forestOrder G c j) (forestOrder G c k)) :
    k ∈ fringeSubtreeIdx G hG c i ∨ forestParentIdx G hG c i = some k := by
  simpa only [Equiv.symm_apply_apply] using mem_fringeSubtreeIdx_symm_of_adj hG c hj hadj

/-- The closed prefix finset `{j | j ≤ i}` in `Fin n`. -/
def prefixFinset {n : ℕ} (i : Fin n) : Finset (Fin n) := Finset.Iic i

theorem prefixFinset_def {n : ℕ} (i : Fin n) : prefixFinset i = Finset.Iic i := by rfl

@[simp, grind =]
theorem mem_prefixFinset_iff {n : ℕ} {i j : Fin n} : j ∈ prefixFinset i ↔ j ≤ i := by
  rw [prefixFinset_def, Finset.mem_Iic]

/-- The strict prefix finset `{j | j < i}` in `Fin n`. -/
def strictPrefixFinset {n : ℕ} (i : Fin n) : Finset (Fin n) := Finset.Iio i

theorem strictPrefixFinset_def {n : ℕ} (i : Fin n) : strictPrefixFinset i = Finset.Iio i := by rfl

@[simp, grind =]
theorem mem_strictPrefixFinset_iff {n : ℕ} {i j : Fin n} :
    j ∈ strictPrefixFinset i ↔ j < i := by
  rw [strictPrefixFinset_def, Finset.mem_Iio]

/-- The strict suffix finset `{j | i < j}` in `Fin n`. -/
def suffixFinset {n : ℕ} (i : Fin n) : Finset (Fin n) := Finset.Ioi i

theorem suffixFinset_def {n : ℕ} (i : Fin n) : suffixFinset i = Finset.Ioi i := by rfl

@[simp, grind =]
theorem mem_suffixFinset_iff {n : ℕ} {i j : Fin n} : j ∈ suffixFinset i ↔ i < j := by
  rw [suffixFinset_def, Finset.mem_Ioi]

/-- The non-fringe strict prefix `W_i = {j < i} \ fringeSubtreeIdx G hG c i`. -/
noncomputable def nonFringePrefixFinset (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : Finset (Fin (Fintype.card V)) :=
  strictPrefixFinset i \ fringeSubtreeIdx G hG c i

theorem nonFringePrefixFinset_def (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) :
    nonFringePrefixFinset G hG c i = strictPrefixFinset i \ fringeSubtreeIdx G hG c i := by rfl

@[simp, grind =]
theorem mem_nonFringePrefixFinset_iff (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    {i j : Fin (Fintype.card V)} :
    j ∈ nonFringePrefixFinset G hG c i ↔ j < i ∧ j ∉ fringeSubtreeIdx G hG c i := by
  simp [nonFringePrefixFinset_def]

/-- The non-parent suffix `S_i = {j > i} \ {p_i}` (equal to `suffixFinset i` when `i` is a
component root, and `(suffixFinset i).erase p` when `forestParentIdx G hG c i = some p`). -/
noncomputable def nonParentSuffixFinset (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : Finset (Fin (Fintype.card V)) :=
  match forestParentIdx G hG c i with
  | none => suffixFinset i
  | some p => (suffixFinset i).erase p

theorem nonParentSuffixFinset_def (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) :
    nonParentSuffixFinset G hG c i = match forestParentIdx G hG c i with
      | none => suffixFinset i
      | some p => (suffixFinset i).erase p := by rfl

@[simp, grind =]
theorem mem_nonParentSuffixFinset_iff (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    {i j : Fin (Fintype.card V)} :
    j ∈ nonParentSuffixFinset G hG c i ↔ i < j ∧ forestParentIdx G hG c i ≠ some j := by
  rw [nonParentSuffixFinset_def]
  cases hpar : forestParentIdx G hG c i with
  | none => simp
  | some p => simp only [Finset.mem_erase, mem_suffixFinset_iff, ne_eq, Option.some.injEq]; tauto

theorem disjoint_fringeSubtreeIdx_nonFringePrefixFinset {G : SimpleGraph V} (hG : G.IsAcyclic)
    (c : V → ℝ) (i : Fin (Fintype.card V)) :
    Disjoint (fringeSubtreeIdx G hG c i) (nonFringePrefixFinset G hG c i) :=
  Finset.disjoint_left.mpr fun _ hj hW ↦ ((mem_nonFringePrefixFinset_iff G hG c).mp hW).2 hj

theorem disjoint_fringeSubtreeIdx_nonParentSuffixFinset {G : SimpleGraph V} (hG : G.IsAcyclic)
    (c : V → ℝ) (i : Fin (Fintype.card V)) :
    Disjoint (fringeSubtreeIdx G hG c i) (nonParentSuffixFinset G hG c i) :=
  Finset.disjoint_left.mpr fun _ hj hS ↦
    not_lt_of_ge (fringeSubtreeIdx_subset_le hG c hj)
      ((mem_nonParentSuffixFinset_iff G hG c).mp hS).1

theorem disjoint_nonFringePrefixFinset_nonParentSuffixFinset {G : SimpleGraph V} (hG : G.IsAcyclic)
    (c : V → ℝ) (i : Fin (Fintype.card V)) :
    Disjoint (nonFringePrefixFinset G hG c i) (nonParentSuffixFinset G hG c i) :=
  Finset.disjoint_left.mpr fun _ hW hS ↦
    lt_asymm ((mem_nonFringePrefixFinset_iff G hG c).mp hW).1
      ((mem_nonParentSuffixFinset_iff G hG c).mp hS).1

theorem fringeSubtreeIdx_union_nonFringePrefixFinset {G : SimpleGraph V} (hG : G.IsAcyclic)
    (c : V → ℝ) (i : Fin (Fintype.card V)) :
    fringeSubtreeIdx G hG c i ∪ nonFringePrefixFinset G hG c i = prefixFinset i := by
  ext j
  simp only [Finset.mem_union, mem_nonFringePrefixFinset_iff, mem_prefixFinset_iff]
  refine ⟨fun h ↦ h.elim (fringeSubtreeIdx_subset_le hG c) (fun h' ↦ h'.1.le), fun hle ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact Or.inl (mem_fringeSubtreeIdx_self hG c j)
  · by_cases hj : j ∈ fringeSubtreeIdx G hG c i <;> [exact Or.inl hj; exact Or.inr ⟨hlt, hj⟩]

theorem nonParentSuffixFinset_eq_suffixFinset_of_none {G : SimpleGraph V} (hG : G.IsAcyclic)
    (c : V → ℝ) {i : Fin (Fintype.card V)} (hpar : forestParentIdx G hG c i = none) :
    nonParentSuffixFinset G hG c i = suffixFinset i := by
  rw [nonParentSuffixFinset_def, hpar]

theorem insert_nonParentSuffixFinset_eq_suffixFinset_of_some {G : SimpleGraph V}
    (hG : G.IsAcyclic) (c : V → ℝ) {i p : Fin (Fintype.card V)}
    (hpar : forestParentIdx G hG c i = some p) :
    insert p (nonParentSuffixFinset G hG c i) = suffixFinset i := by
  rw [nonParentSuffixFinset_def, hpar, Finset.insert_erase]
  exact mem_suffixFinset_iff.mpr (lt_of_forestParentIdx_eq_some hG c hpar)

theorem notMem_nonParentSuffixFinset_of_some {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i p : Fin (Fintype.card V)} (hpar : forestParentIdx G hG c i = some p) :
    p ∉ nonParentSuffixFinset G hG c i := by
  simp [hpar]

/-- Observation 1: no edge of `G` connects the fringe subtree `fringeSubtreeIdx G hG c i` to the
non-fringe strict prefix `nonFringePrefixFinset G hG c i`. -/
theorem not_adj_of_mem_fringeSubtreeIdx_of_mem_nonFringePrefixFinset {G : SimpleGraph V}
    (hG : G.IsAcyclic) (c : V → ℝ) {i j k : Fin (Fintype.card V)}
    (hj : j ∈ fringeSubtreeIdx G hG c i) (hk : k ∈ nonFringePrefixFinset G hG c i) :
    ¬ G.Adj (forestOrder G c j) (forestOrder G c k) := by
  intro hadj
  obtain ⟨hk_lt, hk_not⟩ := (mem_nonFringePrefixFinset_iff G hG c).mp hk
  rcases mem_fringeSubtreeIdx_of_adj hG c hj hadj with hk_mem | hpar
  · exact hk_not hk_mem
  · exact lt_asymm hk_lt (lt_of_forestParentIdx_eq_some hG c hpar)

/-- Observation 2: no edge of `G` connects the fringe subtree `fringeSubtreeIdx G hG c i` to the
non-parent suffix `nonParentSuffixFinset G hG c i`. -/
theorem not_adj_of_mem_fringeSubtreeIdx_of_mem_nonParentSuffixFinset {G : SimpleGraph V}
    (hG : G.IsAcyclic) (c : V → ℝ) {i j k : Fin (Fintype.card V)}
    (hj : j ∈ fringeSubtreeIdx G hG c i) (hk : k ∈ nonParentSuffixFinset G hG c i) :
    ¬ G.Adj (forestOrder G c j) (forestOrder G c k) := by
  intro hadj
  obtain ⟨hk_gt, hk_ne⟩ := (mem_nonParentSuffixFinset_iff G hG c).mp hk
  rcases mem_fringeSubtreeIdx_of_adj hG c hj hadj with hk_mem | hpar
  · exact not_lt_of_ge (fringeSubtreeIdx_subset_le hG c hk_mem) hk_gt
  · exact hk_ne hpar

/-- Combined Observations 1 and 2: no edge of `G` connects `fringeSubtreeIdx G hG c i` to
`nonFringePrefixFinset G hG c i ∪ nonParentSuffixFinset G hG c i`. -/
theorem not_adj_of_mem_fringeSubtreeIdx_of_mem_nonFringe_union_nonParent {G : SimpleGraph V}
    (hG : G.IsAcyclic) (c : V → ℝ) {i j k : Fin (Fintype.card V)}
    (hj : j ∈ fringeSubtreeIdx G hG c i)
    (hk : k ∈ nonFringePrefixFinset G hG c i ∪ nonParentSuffixFinset G hG c i) :
    ¬ G.Adj (forestOrder G c j) (forestOrder G c k) := by
  rcases Finset.mem_union.mp hk with hW | hS
  · exact not_adj_of_mem_fringeSubtreeIdx_of_mem_nonFringePrefixFinset hG c hj hW
  · exact not_adj_of_mem_fringeSubtreeIdx_of_mem_nonParentSuffixFinset hG c hj hS

/-- Set-image formulation of Observations 1 and 2: no edge of `G` connects
`forestOrder G c '' fringeSubtreeIdx G hG c i` to
`forestOrder G c '' (nonFringePrefixFinset G hG c i ∪ nonParentSuffixFinset G hG c i)`. -/
theorem not_adj_of_mem_image_fringeSubtreeIdx {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) :
    ∀ u ∈ forestOrder G c '' (fringeSubtreeIdx G hG c i : Set (Fin (Fintype.card V))),
      ∀ v ∈ forestOrder G c '' ((nonFringePrefixFinset G hG c i ∪
        nonParentSuffixFinset G hG c i : Finset (Fin (Fintype.card V))) :
          Set (Fin (Fintype.card V))),
      ¬ G.Adj u v := by
  rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
  exact not_adj_of_mem_fringeSubtreeIdx_of_mem_nonFringe_union_nonParent hG c hj hk

end FringeAndPartitions

/-! ### 2. Edge-Parent Bijection and Forest Combinatorics -/

section EdgeBijectionAndCombinatorics

variable {V : Type*}

/-- Bijection-based edge sum identity: summing any symmetric edge weight over all non-root
vertex-parent pairs equals summing over `G.edgeFinset`. -/
theorem sum_nonroot_eq_sum_edgeFinset [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Type*} [AddCommMonoid M] (hG : G.IsAcyclic) (c : V → ℝ) (f : V → V → M)
    (hsymm : ∀ u v : V, f u v = f v u) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ (forestParentIdx G hG c i).isSome),
        f (forestOrder G c i) (forestOrder G c ((forestParentIdx G hG c i).getD i)) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hsymm⟩ e := by
  refine Finset.sum_bij
    (fun i _ ↦ s(forestOrder G c i, forestOrder G c ((forestParentIdx G hG c i).getD i)))
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hEq ↦ ?_) (fun e he ↦ ?_) (fun i _ ↦ ?_)
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    rw [hp, Option.getD_some, mem_edgeFinset, mem_edgeSet]
    exact adj_of_forestParentIdx_eq_some hG c hp
  · obtain ⟨p₁, hp₁⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi₁).2
    obtain ⟨p₂, hp₂⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi₂).2
    rw [hp₁, hp₂, Option.getD_some, Option.getD_some, Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact (forestOrder G c).injective h1
    · exact False.elim <| lt_asymm (lt_of_forestParentIdx_eq_some hG c hp₁)
        ((forestOrder G c).injective h1 ▸ (forestOrder G c).injective h2 ▸
          lt_of_forestParentIdx_eq_some hG c hp₂)
  · revert he
    refine Sym2.ind (fun u v he ↦ ?_) e
    rw [mem_edgeFinset, mem_edgeSet] at he
    let C := G.connectedComponentMk u
    let r := forestCompRoot G c C
    have hu : u ∈ C.supp := rfl
    have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu he
    have hC := hG.isTree_connectedComponent C
    rcases (hC.adj_iff_isChild_or_isChild (o := ⟨r, forestCompRoot_mem_supp G c C⟩)).mp
        ((C.toSimpleGraph_adj hu hv).mpr he) with hchild | hchild
    · have hlen := hchild.vertexLength_eq
      rw [vertexLength_def, vertexLength_def,
        dist_connectedComponent_toSimpleGraph C (forestCompRoot_mem_supp G c C) hv,
        dist_connectedComponent_toSimpleGraph C (forestCompRoot_mem_supp G c C) hu] at hlen
      have hCv : G.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
      have hpar := forestParentIdx_of_adj_dist hG c he (by simpa [hCv] using hlen)
      exact ⟨(forestOrder G c).symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpar]⟩,
        by simp [hpar, Sym2.eq_swap]⟩
    · have hlen := hchild.vertexLength_eq
      rw [vertexLength_def, vertexLength_def,
        dist_connectedComponent_toSimpleGraph C (forestCompRoot_mem_supp G c C) hu,
        dist_connectedComponent_toSimpleGraph C (forestCompRoot_mem_supp G c C) hv] at hlen
      have hpar := forestParentIdx_of_adj_dist hG c he.symm hlen
      exact ⟨(forestOrder G c).symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpar]⟩,
        by simp [hpar]⟩
  · simp

/-- Sum of `(c i + c p_i)^2` over all non-root vertices equals the sum of `(c u + c v)^2` over
all edges of `G`. -/
theorem sum_nonroot_add_sq_eq_sum_edgeFinset [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.IsAcyclic) (c : V → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ (forestParentIdx G hG c i).isSome),
        (c (forestOrder G c i) + c (forestOrder G c ((forestParentIdx G hG c i).getD i))) ^ 2 =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e :=
  sum_nonroot_eq_sum_edgeFinset hG c (fun u v ↦ (c u + c v) ^ 2) (fun u v ↦ by ring)

/-- `Option.elim` form of `sum_nonroot_add_sq_eq_sum_edgeFinset` summed over all vertex indices. -/
theorem sum_forestParentIdx_elim_add_sq_eq_sum_edgeFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.IsAcyclic) (c : V → ℝ) :
    ∑ i : Fin (Fintype.card V),
        (forestParentIdx G hG c i).elim 0
          (fun p ↦ (c (forestOrder G c i) + c (forestOrder G c p)) ^ 2) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e := by
  rw [← sum_nonroot_add_sq_eq_sum_edgeFinset hG c, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hpar : forestParentIdx G hG c i <;> simp

/-- Sum of `c (forestOrder G c i)^2` over `forestRootFinset G c` equals the sum of squared
component minima `sInf (c '' C.supp)`. -/
theorem sum_root_sq_eq_sum_compMin_sq [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (c : V → ℝ) :
    ∑ i ∈ forestRootFinset G c, c (forestOrder G c i) ^ 2 =
      ∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2 := by
  symm
  refine Finset.sum_bij (fun C _ ↦ (forestOrder G c).symm (forestCompRoot G c C))
    (fun C _ ↦ (mem_forestRootFinset_iff G c).mpr (forestIsRoot_symm_forestCompRoot G c C))
    (fun C₁ _ C₂ _ hEq ↦ by
      simpa only [connectedComponentMk_forestCompRoot] using
        congrArg G.connectedComponentMk ((forestOrder G c).symm.injective hEq))
    (fun i hi ↦ by
      have hroot := (mem_forestRootFinset_iff G c).mp hi
      rw [forestIsRoot_def] at hroot
      exact ⟨G.connectedComponentMk (forestOrder G c i), Finset.mem_univ _,
        by rw [← hroot, Equiv.symm_apply_apply]⟩)
    (fun C _ ↦ by rw [Equiv.apply_symm_apply, c_forestCompRoot_eq_sInf G c C])

/-- Combined step-variance sum identity on an acyclic graph: summing `(c i)^2` on roots and
`(c i + c p_i)^2` on non-root vertices equals `∑_C (sInf (c '' C.supp))^2 + ∑_e (c u + c v)^2`. -/
theorem sum_step_variance_eq_compMin_add_edgeFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) (c : V → ℝ) :
    ∑ i : Fin (Fintype.card V),
        ((forestParentIdx G hG c i).elim (c (forestOrder G c i))
          (fun p ↦ c (forestOrder G c i) + c (forestOrder G c p))) ^ 2 =
      (∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2) +
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e := by
  rw [← sum_root_sq_eq_sum_compMin_sq G c, ← sum_forestParentIdx_elim_add_sq_eq_sum_edgeFinset hG c]
  have hroot : ∑ i ∈ forestRootFinset G c, c (forestOrder G c i) ^ 2 =
      ∑ i : Fin (Fintype.card V),
        (forestParentIdx G hG c i).elim (c (forestOrder G c i) ^ 2) (fun _ ↦ 0) := by
    classical
    rw [show forestRootFinset G c = Finset.univ.filter (forestIsRoot G c) from by
        ext i; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hpar : forestParentIdx G hG c i with
    | none => simp [(forestParentIdx_eq_none_iff hG c i).mp hpar]
    | some p =>
      have hnr : ¬ forestIsRoot G c i := by
        rw [← forestParentIdx_eq_none_iff hG c i, hpar]; simp
      simp [hnr]
  rw [hroot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases forestParentIdx G hG c i <;> simp

/-- On a finite tree, the root squared weight equals `(sInf (Set.range c))^2`. -/
theorem sum_root_sq_eq_min_sq_of_isTree [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (c : V → ℝ) :
    ∑ i ∈ forestRootFinset G c, c (forestOrder G c i) ^ 2 = (sInf (Set.range c)) ^ 2 := by
  have := hG.connected.nonempty
  let lastIdx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hset : forestRootFinset G c = {lastIdx} := by
    ext i; simp [forestIsRoot_iff_of_isTree hG c i, lastIdx]
  have hC : (G.connectedComponentMk (forestOrder G c lastIdx)).supp = Set.univ := by
    ext v; simp [ConnectedComponent.mem_supp_iff, hG.connected v]
  have hlast := forestLast_isRoot G c
  rw [forestIsRoot_def] at hlast
  rw [hset, Finset.sum_singleton, hlast,
    c_forestCompRoot_eq_sInf G c (G.connectedComponentMk (forestOrder G c lastIdx)),
    hC, Set.image_univ]

/-- An acyclic finite graph with `k` connected components satisfies `|E(G)| + k = |V|`. -/
theorem card_edgeFinset_add_card_connectedComponent_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) :
    G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  have h_edge : G.edgeFinset.card =
      ∑ C : G.ConnectedComponent, C.toSimpleGraph.edgeFinset.card := by
    rw [edgeFinset_card, Fintype.card_congr G.edgeSetEquivSigmaConnectedComponent,
      Fintype.card_sigma]
    exact Finset.sum_congr rfl fun C _ ↦ (edgeFinset_card (G := C.toSimpleGraph)).symm
  have h_vert : Fintype.card V = ∑ C : G.ConnectedComponent, Fintype.card C := by
    rw [Fintype.card_congr G.verticesEquivSigmaConnectedComponent, Fintype.card_sigma]
  rw [h_edge, h_vert, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun C _ ↦ (hG.isTree_connectedComponent C).card_edgeFinset

private lemma two_le_totalWeight_of_adj [Fintype V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {γ : Finset V → ℝ} (hγ : G.IsFractionalColoring γ) :
    2 ≤ G.totalWeight γ := by
  classical
  let Su := (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ u ∈ S}).toFinset
  let Sv := (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset
  have hdisj : Disjoint Su Sv := Finset.disjoint_left.mpr fun S hSu hSv ↦ by
    rw [Set.Finite.mem_toFinset] at hSu hSv
    exact hSu.1 hSu.2 hSv.2 hadj.ne hadj
  have hsub : Su ∪ Sv ⊆ G.indepSets := fun S hS ↦ by
    rcases Finset.mem_union.mp hS with hSu | hSv
    · rw [Set.Finite.mem_toFinset] at hSu; exact mem_indepSets_iff.mpr hSu.1
    · rw [Set.Finite.mem_toFinset] at hSv; exact mem_indepSets_iff.mpr hSv.1
  calc (2 : ℝ) = 1 + 1 := by norm_num
    _ ≤ G.vertexWeight γ u + G.vertexWeight γ v :=
      add_le_add (hγ.one_le_vertexWeight u) (hγ.one_le_vertexWeight v)
    _ = ∑ S ∈ Su ∪ Sv, γ S := by rw [vertexWeight_def, vertexWeight_def, Finset.sum_union hdisj]
    _ ≤ G.totalWeight γ := by
      rw [totalWeight_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦ hγ.nonneg hS

/-- Every finite acyclic graph with at least one edge has fractional chromatic number `2`. -/
theorem fractionalChromaticNumber_eq_two_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hne : G ≠ ⊥) : G.fractionalChromaticNumber = 2 := by
  refine le_antisymm (by simpa using hG.coloringTwo.fractionalChromaticNumber_le) ?_
  obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp hne
  exact le_fractionalChromaticNumber_of_forall fun _ hγ ↦ two_le_totalWeight_of_adj hadj hγ

/-- Every finite tree on at least `2` vertices has fractional chromatic number `2`. -/
theorem fractionalChromaticNumber_eq_two_of_isTree [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (hV : 2 ≤ Fintype.card V) : G.fractionalChromaticNumber = 2 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact fractionalChromaticNumber_eq_two_of_isAcyclic hG.isAcyclic
    fun hbot ↦ huv (by simpa [hbot] using hG.connected u v)

end EdgeBijectionAndCombinatorics

end Papers.arxiv_2110_05374
