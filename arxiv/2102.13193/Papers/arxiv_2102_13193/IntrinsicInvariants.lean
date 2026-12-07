module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Dubinsky, César Massri, Gabriel
   Taubin, "Minimum Spanning Tree Cycle Intersection Problem", arXiv:2102.13193 (v2),
   https://arxiv.org/abs/2102.13193, DOI: https://doi.org/10.1016/j.dam.2021.01.031. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13193.CompleteGraphStar
public import Papers.arxiv_2102_13193.StarGeneralFormulas

/-!
# Minimum Spanning Tree Cycle Intersection: Edge Removal and Intrinsic Tree Invariants

Formalization of Section 4.4 (`main.tex`, lines 999–1158) of Manuel Dubinsky, César Massri, and
Gabriel Taubin, *Minimum Spanning Tree Cycle Intersection Problem* (`arXiv:2102.13193v2`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.13193».le_deleteEdges_of_disjoint`,
  `Papers.«arxiv-2102.13193».edgeSet_coTree_deleteEdges`,
  `Papers.«arxiv-2102.13193».cycleIntersectionNumber_le_treeIntersectionNumber`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_deleteEdges_singleton_add`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_deleteEdges_singleton`
* `Papers.«arxiv-2102.13193».IsPositivelyCorrelatedInvariant`,
  `Papers.«arxiv-2102.13193».IsNegativelyCorrelatedInvariant`,
  `Papers.«arxiv-2102.13193».almostDisconnectedGraph`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_almostDisconnectedGraph_eq`,
  `Papers.«arxiv-2102.13193».exists_order_reversal_of_card_gt_four`,
  `Papers.«arxiv-2102.13193».not_exists_pos_corr_intrinsic_tree_invariant`,
  `Papers.«arxiv-2102.13193».not_exists_neg_corr_intrinsic_tree_invariant`
* `Papers.«arxiv-2102.13193».not_strictLocalMin_starGraph_spanningTreeGraph_witness`

## Source correspondence

* Section 4.4 (`\label{lemma:edge_removal}`, `main.tex`, lines 1052–1066): change in
  `treeIntersectionNumber` under single cycle-edge deletion.
* Section 4.4 (`\label{intrinsic}`, `main.tex`, lines 1069–1150): non-existence of positively
  or negatively correlated intrinsic tree invariants via `almostDisconnectedGraph` (`|V| > 4`).
* Section 4.4 (`main.tex`, lines 1156–1158): non-strictness of star local minima in `SP_H`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_13193

open SimpleGraph

/-! ### 1. Edge Removal (`\label{lemma:edge_removal}`) -/

section EdgeRemoval

variable {V : Type*} {G T : SimpleGraph V}

private lemma mem_coTree_edgeSet_iff' {e : Sym2 V} :
    e ∈ (G.coTree T).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ T.edgeSet := by
  rw [edgeSet_coTree]; rfl

private lemma cycleIntersectsIndicator_treeCycleOfEdge_iff {T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (G.coTree T).edgeSet) (he₂ : e₂ ∈ (G.coTree T).edgeSet) :
    cycleIntersectsIndicator G T (treeCycleOfEdge hTG hT he₁) (treeCycleOfEdge hTG hT he₂) = 1 ↔
      e₁ ≠ e₂ ∧ ∃ f, f ∈ (hT.uniquePath e₁.out.1 e₁.out.2).edges ∧
        f ∈ (hT.uniquePath e₂.out.1 e₂.out.2).edges := by
  rw [cycleIntersectsIndicator_eq_one_iff, Ne, treeCycleOfEdge_inj, and_comm]
  have hr {e f} (he : e ∈ (G.coTree T).edgeSet) (h : f ∈ (treeCycleOfEdge hTG hT he).edges)
      (hfT : f ∈ T.edgeSet) := ((mem_edges_treeCycleOfEdge_iff hTG hT he).mp h).resolve_left
    fun h' ↦ (mem_coTree_edgeSet_iff'.mp he).2 (h' ▸ hfT)
  exact and_congr_right fun _ ↦ ⟨fun ⟨f, h1, h2, hfT⟩ ↦ ⟨f, hr he₁ h1 hfT, hr he₂ h2 hfT⟩,
    fun ⟨f, h1, h2⟩ ↦ ⟨f, (mem_edges_treeCycleOfEdge_iff hTG hT he₁).mpr (.inr h1),
      (mem_edges_treeCycleOfEdge_iff hTG hT he₂).mpr (.inr h2),
      (hT.uniquePath _ _).edges_subset_edgeSet h1⟩⟩

private noncomputable def chordPairInd (T : SimpleGraph V) (hT : T.IsTree)
    (e₁ e₂ : Sym2 V) : ℕ := by
  classical
  exact if e₁ ≠ e₂ ∧ ∃ f, f ∈ (hT.uniquePath e₁.out.1 e₁.out.2).edges ∧
      f ∈ (hT.uniquePath e₂.out.1 e₂.out.2).edges then 1 else 0

private lemma chordPairInd_eq_cycleIntersectsIndicator {T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (G.coTree T).edgeSet) (he₂ : e₂ ∈ (G.coTree T).edgeSet) :
    chordPairInd T hT e₁ e₂ =
      cycleIntersectsIndicator G T (treeCycleOfEdge hTG hT he₁)
        (treeCycleOfEdge hTG hT he₂) := by
  classical
  dsimp only [chordPairInd]
  split_ifs with h
  · exact ((cycleIntersectsIndicator_treeCycleOfEdge_iff hTG hT he₁ he₂).mpr h).symm
  · rcases cycleIntersectsIndicator_eq_zero_or_one G T (treeCycleOfEdge hTG hT he₁)
        (treeCycleOfEdge hTG hT he₂) with h0 | h1
    · exact h0.symm
    · exact (h ((cycleIntersectsIndicator_treeCycleOfEdge_iff hTG hT he₁ he₂).mp h1)).elim

private lemma chordPairInd_comm (T : SimpleGraph V) (hT : T.IsTree) (e₁ e₂ : Sym2 V) :
    chordPairInd T hT e₁ e₂ = chordPairInd T hT e₂ e₁ := by
  classical
  dsimp only [chordPairInd]; congr 1
  exact propext ⟨fun ⟨hne, f, h1, h2⟩ ↦ ⟨hne.symm, f, h2, h1⟩,
    fun ⟨hne, f, h1, h2⟩ ↦ ⟨hne.symm, f, h2, h1⟩⟩

private lemma chordPairInd_self (T : SimpleGraph V) (hT : T.IsTree) (e : Sym2 V) :
    chordPairInd T hT e e = 0 := by
  classical dsimp only [chordPairInd]; simp

private lemma cycleIntersectionNumber_eq_sum_coTree [Fintype V] [DecidableRel G.Adj]
    [DecidableRel T.Adj] (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ (G.coTree T).edgeSet) :
    cycleIntersectionNumber G T (treeCycleOfEdge hTG hT he) =
      ∑ x ∈ (G.coTree T).edgeFinset, chordPairInd T hT e x := by
  rw [cycleIntersectionNumber_def, ← Finset.sum_coe_sort (treeCycles G T),
    ← (treeCycleEquivCoTreeEdge hTG hT).sum_comp,
    Finset.sum_subtype _ (fun _ ↦ mem_edgeFinset)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coe_treeCycleEquivCoTreeEdge_apply,
    ← chordPairInd_eq_cycleIntersectsIndicator hTG hT he x.2]

private lemma two_mul_treeIntersectionNumber_eq_sum_coTree [Fintype V] [DecidableRel G.Adj]
    [DecidableRel T.Adj] (hTG : T ≤ G) (hT : T.IsTree) :
    2 * treeIntersectionNumber G T =
      ∑ x ∈ (G.coTree T).edgeFinset, ∑ y ∈ (G.coTree T).edgeFinset, chordPairInd T hT x y := by
  rw [two_mul_treeIntersectionNumber, ← Finset.sum_coe_sort (treeCycles G T),
    ← (treeCycleEquivCoTreeEdge hTG hT).sum_comp,
    Finset.sum_subtype _ (fun _ ↦ mem_edgeFinset)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coe_treeCycleEquivCoTreeEdge_apply, cycleIntersectionNumber_eq_sum_coTree hTG hT x.2]

/-- Deleting a non-tree edge preserves `T ≤ G`. -/
theorem le_deleteEdges_singleton_of_notMem (hTG : T ≤ G) {e : Sym2 V} (heT : e ∉ T.edgeSet) :
    T ≤ G.deleteEdges {e} := fun _ _ hxy ↦
  deleteEdges_adj.mpr ⟨hTG hxy, fun hm ↦ heT (Set.mem_singleton_iff.mp hm ▸ T.mem_edgeSet.mpr hxy)⟩

/-- Deleting a set of edges disjoint from `T.edgeSet` preserves `T ≤ G`. -/
theorem le_deleteEdges_of_disjoint (hTG : T ≤ G) {Δ : Set (Sym2 V)}
    (hdj : Disjoint Δ T.edgeSet) : T ≤ G.deleteEdges Δ := fun _ _ hxy ↦
  deleteEdges_adj.mpr ⟨hTG hxy, fun hm ↦ Set.disjoint_left.mp hdj hm (T.mem_edgeSet.mpr hxy)⟩

/-- Co-tree edge set after deleting a set of edges `Δ` from `G`. -/
theorem edgeSet_coTree_deleteEdges (G T : SimpleGraph V) (Δ : Set (Sym2 V)) :
    ((G.deleteEdges Δ).coTree T).edgeSet = (G.coTree T).edgeSet \ Δ := by
  ext f; simp only [edgeSet_coTree, edgeSet_deleteEdges, Set.mem_sdiff]; tauto

/-- Co-tree edge set after deleting a single edge `e` from `G`. -/
theorem edgeSet_coTree_deleteEdges_singleton (G T : SimpleGraph V) (e : Sym2 V) :
    ((G.deleteEdges {e}).coTree T).edgeSet = (G.coTree T).edgeSet \ {e} :=
  edgeSet_coTree_deleteEdges G T {e}

/-- Every fundamental tree-cycle's cycle intersection number is at most `treeIntersectionNumber`. -/
theorem cycleIntersectionNumber_le_treeIntersectionNumber [Fintype V] (hTG : T ≤ G)
    (hT : T.IsTree) {c : SimpleCycle G} (hc : c ∈ treeCycles G T) :
    cycleIntersectionNumber G T c ≤ treeIntersectionNumber G T := by
  classical
  obtain ⟨e, he, rfl⟩ := (mem_treeCycles_iff_exists_treeCycleOfEdge hTG hT).mp hc
  have he_fin : e ∈ (G.coTree T).edgeFinset := mem_edgeFinset.mpr he
  have hrow := cycleIntersectionNumber_eq_sum_coTree hTG hT he
  have hsum := two_mul_treeIntersectionNumber_eq_sum_coTree hTG hT
  have hle_col : ∑ x ∈ (G.coTree T).edgeFinset.erase e, chordPairInd T hT x e =
      cycleIntersectionNumber G T (treeCycleOfEdge hTG hT he) := by
    rw [hrow, ← Finset.add_sum_erase _ _ he_fin, chordPairInd_self, zero_add]
    exact Finset.sum_congr rfl fun x _ ↦ chordPairInd_comm T hT x e
  have hsplit : ∑ x ∈ (G.coTree T).edgeFinset, ∑ y ∈ (G.coTree T).edgeFinset,
      chordPairInd T hT x y =
      (∑ y ∈ (G.coTree T).edgeFinset, chordPairInd T hT e y) +
        ∑ x ∈ (G.coTree T).edgeFinset.erase e,
          (chordPairInd T hT x e +
            ∑ y ∈ (G.coTree T).edgeFinset.erase e, chordPairInd T hT x y) := by
    rw [← Finset.add_sum_erase _ _ he_fin]; congr 1
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.add_sum_erase _ _ he_fin).symm
  rw [hsplit, Finset.sum_add_distrib, hle_col, ← hrow] at hsum; omega

/-- Additive edge-removal formula (`\label{lemma:edge_removal}`): deleting a cycle-edge `e` from
`G` satisfies `treeIntersectionNumber (G.deleteEdges {e}) T + cycleIntersectionNumber G T c =
treeIntersectionNumber G T`. -/
theorem treeIntersectionNumber_deleteEdges_singleton_add [Fintype V] (hTG : T ≤ G)
    (hT : T.IsTree) {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet) :
    treeIntersectionNumber (G.deleteEdges {e}) T +
        cycleIntersectionNumber G T (treeCycleOfEdge hTG hT he) =
      treeIntersectionNumber G T := by
  classical
  have hTG' : T ≤ G.deleteEdges {e} :=
    le_deleteEdges_singleton_of_notMem hTG (mem_coTree_edgeSet_iff'.mp he).2
  have hco_fin : ((G.deleteEdges {e}).coTree T).edgeFinset = (G.coTree T).edgeFinset.erase e := by
    ext f
    simp only [mem_edgeFinset, edgeSet_coTree_deleteEdges_singleton, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  have he_fin : e ∈ (G.coTree T).edgeFinset := mem_edgeFinset.mpr he
  have hG := two_mul_treeIntersectionNumber_eq_sum_coTree hTG hT
  have hG' := two_mul_treeIntersectionNumber_eq_sum_coTree hTG' hT
  have hc := cycleIntersectionNumber_eq_sum_coTree hTG hT he
  rw [hco_fin] at hG'
  have hsplit : ∑ x ∈ (G.coTree T).edgeFinset, ∑ y ∈ (G.coTree T).edgeFinset,
      chordPairInd T hT x y =
      (∑ y ∈ (G.coTree T).edgeFinset, chordPairInd T hT e y) +
        (∑ x ∈ (G.coTree T).edgeFinset.erase e, chordPairInd T hT x e) +
        ∑ x ∈ (G.coTree T).edgeFinset.erase e,
          ∑ y ∈ (G.coTree T).edgeFinset.erase e, chordPairInd T hT x y := by
    rw [← Finset.add_sum_erase _ _ he_fin, add_assoc]; congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.add_sum_erase _ _ he_fin).symm
  have hcol : ∑ x ∈ (G.coTree T).edgeFinset.erase e, chordPairInd T hT x e =
      ∑ y ∈ (G.coTree T).edgeFinset, chordPairInd T hT e y := by
    rw [← Finset.add_sum_erase _ _ he_fin, chordPairInd_self, zero_add]
    exact Finset.sum_congr rfl fun x _ ↦ chordPairInd_comm T hT x e
  rw [hsplit, hcol, ← hc, ← hG'] at hG; omega

/-- Edge-removal lemma (`\label{lemma:edge_removal}`, `main.tex:1052-1066`):
`treeIntersectionNumber (G.deleteEdges {e}) T =
treeIntersectionNumber G T - cycleIntersectionNumber G T c`. -/
theorem treeIntersectionNumber_deleteEdges_singleton [Fintype V] (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet) :
    treeIntersectionNumber (G.deleteEdges {e}) T =
      treeIntersectionNumber G T - cycleIntersectionNumber G T (treeCycleOfEdge hTG hT he) := by
  have h := treeIntersectionNumber_deleteEdges_singleton_add hTG hT he; omega

end EdgeRemoval

/-! ### 2. Non-Existence of Correlated Intrinsic Tree Invariants (`\label{intrinsic}`) -/

section IntrinsicInvariants

/-- An invariant `f : SimpleGraph V → ℝ` is positively correlated with `treeIntersectionNumber` on
all ambient graphs `G` if `f T₁ ≤ f T₂ ↔ treeIntersectionNumber G T₁ ≤ treeIntersectionNumber G T₂`
for all spanning trees `T₁, T₂ ≤ G`. -/
def IsPositivelyCorrelatedInvariant {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ) : Prop :=
  ∀ (G T₁ T₂ : SimpleGraph V), T₁ ≤ G → T₁.IsTree → T₂ ≤ G → T₂.IsTree →
    (f T₁ ≤ f T₂ ↔ treeIntersectionNumber G T₁ ≤ treeIntersectionNumber G T₂)

/-- Definitional unfolding of `IsPositivelyCorrelatedInvariant`. -/
theorem isPositivelyCorrelatedInvariant_def {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ) :
    IsPositivelyCorrelatedInvariant f =
      (∀ (G T₁ T₂ : SimpleGraph V), T₁ ≤ G → T₁.IsTree → T₂ ≤ G → T₂.IsTree →
        (f T₁ ≤ f T₂ ↔ treeIntersectionNumber G T₁ ≤ treeIntersectionNumber G T₂)) := rfl

/-- Characterization of `IsPositivelyCorrelatedInvariant`. -/
theorem isPositivelyCorrelatedInvariant_iff {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ) :
    IsPositivelyCorrelatedInvariant f ↔
      ∀ (G T₁ T₂ : SimpleGraph V), T₁ ≤ G → T₁.IsTree → T₂ ≤ G → T₂.IsTree →
        (f T₁ ≤ f T₂ ↔ treeIntersectionNumber G T₁ ≤ treeIntersectionNumber G T₂) := Iff.rfl

/-- An invariant `f : SimpleGraph V → ℝ` is negatively correlated with `treeIntersectionNumber` on
all ambient graphs `G` if `f T₁ ≤ f T₂ ↔ treeIntersectionNumber G T₂ ≤ treeIntersectionNumber G T₁`
for all spanning trees `T₁, T₂ ≤ G`. -/
def IsNegativelyCorrelatedInvariant {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ) : Prop :=
  ∀ (G T₁ T₂ : SimpleGraph V), T₁ ≤ G → T₁.IsTree → T₂ ≤ G → T₂.IsTree →
    (f T₁ ≤ f T₂ ↔ treeIntersectionNumber G T₂ ≤ treeIntersectionNumber G T₁)

/-- Definitional unfolding of `IsNegativelyCorrelatedInvariant`. -/
theorem isNegativelyCorrelatedInvariant_def {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ) :
    IsNegativelyCorrelatedInvariant f =
      (∀ (G T₁ T₂ : SimpleGraph V), T₁ ≤ G → T₁.IsTree → T₂ ≤ G → T₂.IsTree →
        (f T₁ ≤ f T₂ ↔ treeIntersectionNumber G T₂ ≤ treeIntersectionNumber G T₁)) := rfl

/-- Characterization of `IsNegativelyCorrelatedInvariant`. -/
theorem isNegativelyCorrelatedInvariant_iff {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ) :
    IsNegativelyCorrelatedInvariant f ↔
      ∀ (G T₁ T₂ : SimpleGraph V), T₁ ≤ G → T₁.IsTree → T₂ ≤ G → T₂.IsTree →
        (f T₁ ≤ f T₂ ↔ treeIntersectionNumber G T₂ ≤ treeIntersectionNumber G T₁) := Iff.rfl

/-- The graph `H = K_n - {e_{2, x} | x ∉ {v₁, v₃}}` from Theorem `\label{intrinsic}`
(`main.tex:1096-1100`), in which `v₂` is adjacent exclusively to `v₁` and `v₃`. -/
def almostDisconnectedGraph {V : Type*} (v₁ v₂ v₃ : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x = v₂ → y = v₁ ∨ y = v₃) ∧ (y = v₂ → x = v₁ ∨ x = v₃)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `almostDisconnectedGraph`. -/
theorem almostDisconnectedGraph_def {V : Type*} (v₁ v₂ v₃ : V) :
    almostDisconnectedGraph v₁ v₂ v₃ =
      { Adj := fun x y ↦ x ≠ y ∧ (x = v₂ → y = v₁ ∨ y = v₃) ∧ (y = v₂ → x = v₁ ∨ x = v₃)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `almostDisconnectedGraph`. -/
@[simp, grind =]
theorem almostDisconnectedGraph_adj {V : Type*} (v₁ v₂ v₃ x y : V) :
    (almostDisconnectedGraph v₁ v₂ v₃).Adj x y ↔
      x ≠ y ∧ (x = v₂ → y = v₁ ∨ y = v₃) ∧ (y = v₂ → x = v₁ ∨ x = v₃) := Iff.rfl

section AlmostDisconnectedProperties

variable {V : Type*}

/-- `starGraph v₁` is a spanning subgraph of `almostDisconnectedGraph v₁ v₂ v₃`. -/
theorem starGraph_le_almostDisconnectedGraph {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) :
    starGraph v₁ ≤ almostDisconnectedGraph v₁ v₂ v₃ := fun _ _ hxy ↦ by
  rcases (starGraph_adj.mp hxy).2 with rfl | rfl
  · exact ⟨(starGraph_adj.mp hxy).1, fun h ↦ absurd h h12, fun _ ↦ .inl rfl⟩
  · exact ⟨(starGraph_adj.mp hxy).1, fun _ ↦ .inl rfl, fun h ↦ absurd h h12⟩

/-- `edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)` is a spanning subgraph of
`almostDisconnectedGraph v₁ v₂ v₃`. -/
theorem edgeReplace_starGraph_le_almostDisconnectedGraph {v₁ v₂ v₃ : V}
    (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃) :
    edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃) ≤ almostDisconnectedGraph v₁ v₂ v₃ := by
  intro x y hxy
  rw [edgeReplace_adj] at hxy
  rcases hxy.2 with ⟨hstar, hne⟩ | hEq
  · exact ⟨hxy.1, fun h ↦ by
      rcases (starGraph_adj.mp hstar).2 with rfl | rfl
      · exact (h12 h).elim
      · exact (hne (h ▸ Sym2.eq_swap)).elim, fun h ↦ by
      rcases (starGraph_adj.mp hstar).2 with rfl | rfl
      · exact .inl rfl
      · exact (h12 h).elim⟩
  · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h23, fun _ ↦ .inr rfl, fun h ↦ (h23 h.symm).elim⟩
    · exact ⟨h23.symm, fun h ↦ (h23 h.symm).elim, fun _ ↦ .inr rfl⟩

/-- When `3 < Fintype.card V`, `edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)` is not a star. -/
theorem not_isStar_edgeReplace_starGraph_of_card_gt_three [Fintype V]
    (hcard : 3 < Fintype.card V) {v₁ v₂ v₃ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    ¬ (edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)).IsStar := by
  classical
  have hv₄_ex : ∃ v₄ : V, v₄ ∉ ({v₁, v₂, v₃} : Finset V) := by
    by_contra! hsub
    have hle := Finset.card_le_card (show Finset.univ ⊆ ({v₁, v₂, v₃} : Finset V) from
      fun x _ ↦ hsub x)
    have h3 : ({v₁, v₂, v₃} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    rw [Finset.card_univ] at hle; omega
  obtain ⟨v₄, hv₄⟩ := hv₄_ex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₄
  obtain ⟨h41, h42, h43⟩ := hv₄
  rintro ⟨r, hr⟩
  have hadj : ∀ x y : V,
      (edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)).Adj x y ↔ (starGraph r).Adj x y :=
    fun x y ↦ by rw [hr]
  by_cases hr1 : r = v₁
  · subst hr1
    have h12_T := (hadj r v₂).mpr (starGraph_adj.mpr ⟨h12, .inl rfl⟩)
    rw [edgeReplace_adj] at h12_T
    rcases h12_T.2 with ⟨_, hne⟩ | hEq
    · exact hne rfl
    · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨h, _⟩ ↦ h12 h) fun ⟨h, _⟩ ↦ h13 h
  · by_cases hr3 : r = v₃
    · subst hr3
      have h34_T := (hadj r v₄).mpr (starGraph_adj.mpr ⟨fun h ↦ h43 h.symm, .inl rfl⟩)
      rw [edgeReplace_adj] at h34_T
      rcases h34_T.2 with ⟨hstar, _⟩ | hEq
      · exact (starGraph_adj.mp hstar).2.elim hr1 h41
      · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨h, _⟩ ↦ h23 h.symm) fun ⟨_, h⟩ ↦ h42 h
    · have hr2 : r = v₂ := by
        by_contra hr2'
        have hr3' := (hadj r v₃).mpr (starGraph_adj.mpr ⟨hr3, .inl rfl⟩)
        rw [edgeReplace_adj] at hr3'
        rcases hr3'.2 with ⟨hstar, _⟩ | hEq
        · exact (starGraph_adj.mp hstar).2.elim hr1 fun h ↦ h13 h.symm
        · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨h, _⟩ ↦ hr2' h) fun ⟨h, _⟩ ↦ hr3 h
      subst hr2
      have h24_T := (hadj r v₄).mpr (starGraph_adj.mpr ⟨fun h ↦ h42 h.symm, .inl rfl⟩)
      rw [edgeReplace_adj] at h24_T
      rcases h24_T.2 with ⟨hstar, _⟩ | hEq
      · exact (starGraph_adj.mp hstar).2.elim (fun h ↦ h12 h.symm) h41
      · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨_, h⟩ ↦ h43 h) fun ⟨_, h⟩ ↦ h42 h

private lemma degree_almostDisconnectedGraph_v2 [Fintype V] {v₁ v₂ v₃ : V}
    [DecidableRel (almostDisconnectedGraph v₁ v₂ v₃).Adj]
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    (almostDisconnectedGraph v₁ v₂ v₃).degree v₂ = 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hflt : (almostDisconnectedGraph v₁ v₂ v₃).neighborFinset v₂ = {v₁, v₃} := by
    ext x
    simp only [mem_neighborFinset, almostDisconnectedGraph_adj, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx True.intro, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨h12.symm, fun _ ↦ .inl rfl, fun h ↦ (h12 h).elim⟩
    · exact ⟨h23, fun _ ↦ .inr rfl, fun h ↦ (h23 h.symm).elim⟩
  rw [hflt, Finset.card_pair h13]

private lemma degree_almostDisconnectedGraph_v3 [Fintype V] {v₁ v₂ v₃ : V}
    [DecidableRel (almostDisconnectedGraph v₁ v₂ v₃).Adj] (h23 : v₂ ≠ v₃) :
    (almostDisconnectedGraph v₁ v₂ v₃).degree v₃ = Fintype.card V - 1 := by
  rw [degree_eq_card_sub_one_iff_isUniversal]
  intro x hx
  exact ⟨hx, fun h ↦ (h23 h.symm).elim, fun _ ↦ .inr rfl⟩

private lemma almostDisconnected_T2_uniquePath_other {v₁ v₂ v₃ a b : V}
    (h12 : v₁ ≠ v₂) (hab : a ≠ b) (ha1 : a ≠ v₁) (ha2 : a ≠ v₂)
    (hb1 : b ≠ v₁) (hb2 : b ≠ v₂)
    (hT₂ : (edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)).IsTree) :
    (hT₂.uniquePath a b).edges = [s(a, v₁), s(v₁, b)] := by
  let T₂ := edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)
  have h1 : T₂.Adj a v₁ := (edgeReplace_adj _ _ _ _ _).mpr ⟨ha1, .inl
    ⟨starGraph_adj.mpr ⟨ha1, .inr rfl⟩, fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
      (fun ⟨_, h⟩ ↦ h12 h) fun ⟨h, _⟩ ↦ ha2 h⟩⟩
  have h2 : T₂.Adj v₁ b := (edgeReplace_adj _ _ _ _ _).mpr ⟨hb1.symm, .inl
    ⟨starGraph_adj.mpr ⟨hb1.symm, .inl rfl⟩, fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
      (fun ⟨_, h⟩ ↦ hb2 h) fun ⟨h, _⟩ ↦ h12 h⟩⟩
  let p : T₂.Walk a b := Walk.cons h1 (Walk.cons h2 Walk.nil)
  have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p, ha1, hab, hb1.symm]
  rw [← hT₂.uniquePath_eq_of_isPath hp]; rfl

private lemma cycleIntersectionNumber_almostDisconnected_T2 [Fintype V]
    {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    let H := almostDisconnectedGraph v₁ v₂ v₃
    let T₂ := edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)
    have hT₂G : T₂ ≤ H := edgeReplace_starGraph_le_almostDisconnectedGraph h12 h23
    have hT₂ : T₂.IsTree := by
      simpa [Sym2.eq_swap] using isTree_edgeReplace_starGraph h13.symm h12.symm h23.symm
    have he₁₂ : s(v₁, v₂) ∈ (H.coTree T₂).edgeSet :=
      mem_coTree_edgeSet_iff'.mpr ⟨H.mem_edgeSet.mpr
          ⟨h12, fun h ↦ (h12 h).elim, fun _ ↦ .inl rfl⟩,
        fun hm ↦ by
          have hadj := T₂.mem_edgeSet.mp hm
          rw [edgeReplace_adj] at hadj
          rcases hadj.2 with ⟨_, hne⟩ | hEq
          · exact hne rfl
          · rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h12 h; exact h13 h]⟩
    cycleIntersectionNumber H T₂ (treeCycleOfEdge hT₂G hT₂ he₁₂) = Fintype.card V - 3 := by
  classical
  intro H T₂ hT₂G hT₂ he₁₂
  have hT₁₃ : T₂.Adj v₁ v₃ := (edgeReplace_adj _ _ _ _ _).mpr ⟨h13, .inl
    ⟨starGraph_adj.mpr ⟨h13, .inl rfl⟩, fun hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h23.symm h; exact h12 h]⟩⟩
  have hT₃₂ : T₂.Adj v₃ v₂ := (edgeReplace_adj _ _ _ _ _).mpr ⟨h23.symm, .inr Sym2.eq_swap⟩
  have hp₁₂ : hT₂.uniquePath v₁ v₂ = Walk.cons hT₁₃ (Walk.cons hT₃₂ Walk.nil) := by
    let p : T₂.Walk v₁ v₂ := Walk.cons hT₁₃ (Walk.cons hT₃₂ Walk.nil)
    have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p, h13, h12, h23.symm]
    exact (hT₂.uniquePath_eq_of_isPath hp).symm
  have hchord_mem : ∀ e' ∈ (H.coTree T₂).edgeSet, e' ≠ s(v₁, v₂) →
      v₁ ∉ e' ∧ v₂ ∉ e' ∧ ∃ a b, a ≠ b ∧ a ≠ v₁ ∧ a ≠ v₂ ∧ b ≠ v₁ ∧ b ≠ v₂ ∧ e' = s(a, b) := by
    intro e' he' hne
    induction e' using Sym2.ind with | _ a b =>
      have ⟨hHab, hnTab⟩ := mem_coTree_edgeSet_iff'.mp he'
      have hHab' := (almostDisconnectedGraph_adj v₁ v₂ v₃ a b).mp (H.mem_edgeSet.mp hHab)
      have ha2 : a ≠ v₂ := by
        rintro rfl
        rcases hHab'.2.1 rfl with rfl | rfl
        · exact hne Sym2.eq_swap
        · exact hnTab (T₂.mem_edgeSet.mpr ((edgeReplace_adj _ _ _ _ _).mpr ⟨h23, .inr rfl⟩))
      have hb2 : b ≠ v₂ := by
        rintro rfl
        rcases hHab'.2.2 rfl with rfl | rfl
        · exact hne rfl
        · exact hnTab (T₂.mem_edgeSet.mpr hT₃₂)
      have ha1 : a ≠ v₁ := by
        rintro rfl
        apply hnTab; refine T₂.mem_edgeSet.mpr ((edgeReplace_adj _ _ _ _ _).mpr ⟨hHab'.1, .inl ?_⟩)
        refine ⟨starGraph_adj.mpr ⟨hHab'.1, .inl rfl⟩, fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
          (fun ⟨_, h⟩ ↦ hb2 h) fun ⟨h, _⟩ ↦ h12 h⟩
      have hb1 : b ≠ v₁ := by
        rintro rfl
        apply hnTab; refine T₂.mem_edgeSet.mpr ((edgeReplace_adj _ _ _ _ _).mpr ⟨hHab'.1, .inl ?_⟩)
        refine ⟨starGraph_adj.mpr ⟨hHab'.1, .inr rfl⟩, fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
          (fun ⟨_, h⟩ ↦ h12 h) fun ⟨h, _⟩ ↦ ha2 h⟩
      exact ⟨fun h ↦ (Sym2.mem_iff.mp h).elim (fun h ↦ ha1 h.symm) (fun h ↦ hb1 h.symm),
        fun h ↦ (Sym2.mem_iff.mp h).elim (fun h ↦ ha2 h.symm) (fun h ↦ hb2 h.symm),
        a, b, hHab'.1, ha1, ha2, hb1, hb2, rfl⟩
  rw [cycleIntersectionNumber_eq_sum_coTree hT₂G hT₂ he₁₂]
  have hterm : ∀ x ∈ (H.coTree T₂).edgeFinset,
      chordPairInd T₂ hT₂ s(v₁, v₂) x = if x ≠ s(v₁, v₂) ∧ v₃ ∈ x then 1 else 0 := fun x hx ↦ by
    have hx_co : x ∈ (H.coTree T₂).edgeSet := mem_edgeFinset.mp hx
    by_cases hne : x = s(v₁, v₂)
    · subst hne; simp [chordPairInd_self]
    · obtain ⟨_, hx2, a, b, hab, ha1, ha2, hb1, hb2, rfl⟩ := hchord_mem x hx_co hne
      have hswap : ∀ f, f ∈ (hT₂.uniquePath s(v₁, v₂).out.1 s(v₁, v₂).out.2).edges ↔
          f = s(v₁, v₃) ∨ f = s(v₃, v₂) := fun f ↦ by
        rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(v₁, v₂)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hp₁₂]; simp
        · rw [h1, h2, ← hT₂.uniquePath_reverse v₁ v₂, hp₁₂]; simp [Sym2.eq_swap]; tauto
      have hpath_x : ∀ f, f ∈ (hT₂.uniquePath s(a, b).out.1 s(a, b).out.2).edges ↔
          f = s(a, v₁) ∨ f = s(b, v₁) := fun f ↦ by
        rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(a, b)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, almostDisconnected_T2_uniquePath_other h12 hab ha1 ha2 hb1 hb2 hT₂]
          simp [Sym2.eq_swap]
        · rw [h1, h2, almostDisconnected_T2_uniquePath_other h12 hab.symm hb1 hb2 ha1 ha2 hT₂]
          simp [Sym2.eq_swap, or_comm]
      have hshare : (∃ f, f ∈ (hT₂.uniquePath s(v₁, v₂).out.1 s(v₁, v₂).out.2).edges ∧
          f ∈ (hT₂.uniquePath s(a, b).out.1 s(a, b).out.2).edges) ↔ v₃ ∈ s(a, b) := by
        simp_rw [hswap, hpath_x]
        refine ⟨fun ⟨f, hf1, hf2⟩ ↦ ?_, fun hv3 ↦ ⟨s(v₁, v₃), .inl rfl, ?_⟩⟩
        · rcases hf1 with rfl | rfl
          · rcases hf2 with h | h
            · exact (Sym2.eq_iff.mp h).elim (fun ⟨_, h'⟩ ↦ (h13 h'.symm).elim)
                fun ⟨_, h'⟩ ↦ h' ▸ Sym2.mem_mk_left a b
            · exact (Sym2.eq_iff.mp h).elim (fun ⟨_, h'⟩ ↦ (h13 h'.symm).elim)
                fun ⟨_, h'⟩ ↦ h' ▸ Sym2.mem_mk_right a b
          · have hv2 : v₂ ∈ s(v₃, v₂) := Sym2.mem_mk_right v₃ v₂
            rcases hf2 with h | h <;> rw [h] at hv2
            · exact (Sym2.mem_iff.mp hv2).elim
                (fun h' ↦ (ha2 h'.symm).elim) fun h' ↦ (h12 h'.symm).elim
            · exact (Sym2.mem_iff.mp hv2).elim
                (fun h' ↦ (hb2 h'.symm).elim) fun h' ↦ (h12 h'.symm).elim
        · rcases Sym2.mem_iff.mp hv3 with rfl | rfl
          · exact .inl Sym2.eq_swap
          · exact .inr Sym2.eq_swap
      dsimp only [chordPairInd]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 ⟨hne, hshare.mp h1.2⟩).elim
      · exact (h1 ⟨fun h ↦ hne h.symm, hshare.mpr h2.2⟩).elim
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
  have him : ((H.coTree T₂).edgeFinset.filter fun x ↦ x ≠ s(v₁, v₂) ∧ v₃ ∈ x) =
      (Finset.univ \ {v₁, v₂, v₃}).image fun u ↦ s(v₃, u) := by
    ext e'
    simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨he', hne, hv3⟩
      obtain ⟨_, _, a, b, hab, ha1, ha2, hb1, hb2, rfl⟩ := hchord_mem e' he' hne
      rcases Sym2.mem_iff.mp hv3 with rfl | rfl
      · exact ⟨b, ⟨hb1, hb2, hab.symm⟩, rfl⟩
      · exact ⟨a, ⟨ha1, ha2, hab⟩, Sym2.eq_swap⟩
    · rintro ⟨u, ⟨hu1, hu2, hu3⟩, rfl⟩
      have hmem : s(v₃, u) ∈ (H.coTree T₂).edgeSet := mem_coTree_edgeSet_iff'.mpr
        ⟨H.mem_edgeSet.mpr ⟨Ne.symm hu3, fun h ↦ (h23 h.symm).elim, fun h ↦ (hu2 h).elim⟩,
         fun hm ↦ by
           have hadj := T₂.mem_edgeSet.mp hm
           rw [edgeReplace_adj] at hadj
           rcases hadj.2 with ⟨hstar, _⟩ | hEq
           · exact (starGraph_adj.mp hstar).2.elim (fun h ↦ h13 h.symm) hu1
           · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨h, _⟩ ↦ h23 h.symm) fun ⟨_, h⟩ ↦ hu2 h⟩
      refine ⟨hmem, fun hEq ↦ ?_, Sym2.mem_mk_left v₃ u⟩
      exact (Sym2.eq_iff.mp hEq).elim (fun ⟨h, _⟩ ↦ h13 h.symm) fun ⟨_, h⟩ ↦ hu1 h
  rw [him, Finset.card_image_of_injOn fun x _ y _ hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨rfl, h⟩ <;> exact h]
  have h3 : ({v₁, v₂, v₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3]

/-- On `H = almostDisconnectedGraph v₁ v₂ v₃`, `starGraph v₁` and
`T₂ = edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)` have the exact same
`treeIntersectionNumber` (`main.tex:1123-1144`). -/
theorem treeIntersectionNumber_almostDisconnectedGraph_eq [Fintype V]
    {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    treeIntersectionNumber (almostDisconnectedGraph v₁ v₂ v₃) (starGraph v₁) =
      treeIntersectionNumber (almostDisconnectedGraph v₁ v₂ v₃)
        (edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)) := by
  classical
  let H := almostDisconnectedGraph v₁ v₂ v₃
  let T₁ := starGraph v₁
  let T₂ := edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)
  have hT₁G : T₁ ≤ H := starGraph_le_almostDisconnectedGraph h12
  have hT₂G : T₂ ≤ H := edgeReplace_starGraph_le_almostDisconnectedGraph h12 h23
  have hT₁ : T₁.IsTree := isTree_starGraph v₁
  have hT₂ : T₂.IsTree := by
    simpa [T₂, Sym2.eq_swap] using isTree_edgeReplace_starGraph h13.symm h12.symm h23.symm
  have he₂₃ : s(v₂, v₃) ∈ (H.coTree T₁).edgeSet := mem_coTree_edgeSet_iff'.mpr
    ⟨H.mem_edgeSet.mpr ⟨h23, fun _ ↦ .inr rfl, fun h ↦ (h23 h.symm).elim⟩,
     fun hm ↦ (starGraph_adj.mp (T₁.mem_edgeSet.mp hm)).2.elim h12.symm h13.symm⟩
  have he₁₂ : s(v₁, v₂) ∈ (H.coTree T₂).edgeSet := mem_coTree_edgeSet_iff'.mpr
    ⟨H.mem_edgeSet.mpr ⟨h12, fun h ↦ (h12 h).elim, fun _ ↦ .inl rfl⟩,
     fun hm ↦ by
       have hadj := T₂.mem_edgeSet.mp hm
       rw [edgeReplace_adj] at hadj
       rcases hadj.2 with ⟨_, hne⟩ | hEq
       · exact hne rfl
       · rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h12 h; exact h13 h]⟩
  have hc₁ : cycleIntersectionNumber H T₁ (treeCycleOfEdge hT₁G hT₁ he₂₃) =
      Fintype.card V - 3 := by
    rw [cycleIntersectionNumber_starGraph_treeCycleOfEdge hT₁G he₂₃]
    have hdeg2 := degree_almostDisconnectedGraph_v2 h12 h13 h23
    have hdeg3 := degree_almostDisconnectedGraph_v3 (v₁ := v₁) h23
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(v₂, v₃)) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      · rw [ha, hb, hdeg2, hdeg3]; omega
  have hc₂ := cycleIntersectionNumber_almostDisconnected_T2 h12 h13 h23
  have hr₁ := treeIntersectionNumber_deleteEdges_singleton_add hT₁G hT₁ he₂₃
  have hr₂ := treeIntersectionNumber_deleteEdges_singleton_add hT₂G hT₂ he₁₂
  rw [hc₁] at hr₁; rw [hc₂] at hr₂
  let H₁ := H.deleteEdges {s(v₂, v₃)}
  let H₂ := H.deleteEdges {s(v₁, v₂)}
  have hT₁G₁ : T₁ ≤ H₁ :=
    le_deleteEdges_singleton_of_notMem hT₁G (mem_coTree_edgeSet_iff'.mp he₂₃).2
  have hT₂G₂ : T₂ ≤ H₂ :=
    le_deleteEdges_singleton_of_notMem hT₂G (mem_coTree_edgeSet_iff'.mp he₁₂).2
  have h12_same : treeIntersectionNumber H₁ T₁ = treeIntersectionNumber H₂ T₂ := by
    have hco_eq : (H₁.coTree T₁).edgeFinset = (H₂.coTree T₂).edgeFinset := by
      ext e
      simp only [H₁, H₂, mem_edgeFinset, edgeSet_coTree_deleteEdges_singleton, Set.mem_sdiff,
        Set.mem_singleton_iff, mem_coTree_edgeSet_iff']
      induction e using Sym2.ind with | _ a b =>
        have hcommon : ∀ x y : V, x ≠ y →
            ((H.Adj x y ∧ ¬ T₁.Adj x y ∧ s(x, y) ≠ s(v₂, v₃)) ↔
            (H.Adj x y ∧ ¬ T₂.Adj x y ∧ s(x, y) ≠ s(v₁, v₂))) := by
          intro x y hxy
          refine ⟨fun ⟨hH, hnt, hne⟩ ↦ ⟨hH, fun hT2 ↦ ?_, fun hEq ↦ hnt ?_⟩,
            fun ⟨hH, hnt, hne⟩ ↦ ⟨hH, fun hT1 ↦ ?_, fun hEq ↦ hnt ?_⟩⟩
          · rw [edgeReplace_adj] at hT2
            exact hT2.2.elim (fun ⟨hs, _⟩ ↦ hnt hs) hne
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact starGraph_adj.mpr ⟨h12, .inl rfl⟩
            · exact starGraph_adj.mpr ⟨h12.symm, .inr rfl⟩
          · rw [edgeReplace_adj] at hnt
            rcases (starGraph_adj.mp hT1).2 with rfl | rfl
            · by_cases hy : y = v₂
              · exact hne (hy ▸ rfl)
              · exact hnt ⟨hxy, .inl ⟨hT1, fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
                  (fun ⟨_, h⟩ ↦ hy h) fun ⟨h, _⟩ ↦ h12 h⟩⟩
            · by_cases hx : x = v₂
              · exact hne (hx ▸ Sym2.eq_swap)
              · exact hnt ⟨hxy, .inl ⟨hT1, fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
                  (fun ⟨_, h⟩ ↦ h12 h) fun ⟨h, _⟩ ↦ hx h⟩⟩
          · exact (edgeReplace_adj _ _ _ _ _).mpr ⟨hxy, .inr hEq⟩
        constructor
        · rintro ⟨⟨hH, hnt⟩, hne⟩
          have h := (hcommon a b (H.mem_edgeSet.mp hH).ne).mp
            ⟨H.mem_edgeSet.mp hH, mt T₁.mem_edgeSet.mpr hnt, hne⟩
          exact ⟨⟨H.mem_edgeSet.mpr h.1, mt T₂.mem_edgeSet.mp h.2.1⟩, h.2.2⟩
        · rintro ⟨⟨hH, hnt⟩, hne⟩
          have h := (hcommon a b (H.mem_edgeSet.mp hH).ne).mpr
            ⟨H.mem_edgeSet.mp hH, mt T₂.mem_edgeSet.mp hnt, hne⟩
          exact ⟨⟨H.mem_edgeSet.mpr h.1, mt T₁.mem_edgeSet.mp h.2.1⟩, h.2.2⟩
    have hno12 : ∀ e ∈ (H₁.coTree T₁).edgeFinset, v₁ ∉ e ∧ v₂ ∉ e := fun e he ↦ by
      rw [mem_edgeFinset, edgeSet_coTree_deleteEdges_singleton, Set.mem_sdiff,
        Set.mem_singleton_iff, mem_coTree_edgeSet_iff'] at he
      induction e using Sym2.ind with | _ a b =>
        have hH := (almostDisconnectedGraph_adj v₁ v₂ v₃ a b).mp (H.mem_edgeSet.mp he.1.1)
        have ha1 : a ≠ v₁ := fun h ↦ he.1.2 (T₁.mem_edgeSet.mpr (starGraph_adj.mpr ⟨hH.1, .inl h⟩))
        have hb1 : b ≠ v₁ := fun h ↦ he.1.2 (T₁.mem_edgeSet.mpr (starGraph_adj.mpr ⟨hH.1, .inr h⟩))
        have ha2 : a ≠ v₂ := fun h ↦ by
          rcases hH.2.1 h with rfl | rfl; exacts [hb1 rfl, he.2 (by rw [h])]
        have hb2 : b ≠ v₂ := fun h ↦ by
          rcases hH.2.2 h with rfl | rfl; exacts [ha1 rfl, he.2 (by rw [h, Sym2.eq_swap])]
        exact ⟨fun hm ↦ (Sym2.mem_iff.mp hm).elim (fun h ↦ ha1 h.symm) (fun h ↦ hb1 h.symm),
          fun hm ↦ (Sym2.mem_iff.mp hm).elim (fun h ↦ ha2 h.symm) (fun h ↦ hb2 h.symm)⟩
    have hpaths : ∀ e ∈ (H₁.coTree T₁).edgeFinset,
        (hT₁.uniquePath e.out.1 e.out.2).edges = (hT₂.uniquePath e.out.1 e.out.2).edges :=
      fun e he ↦ by
        obtain ⟨hn1, hn2⟩ := hno12 e he
        have ha1 : e.out.1 ≠ v₁ := fun h ↦ hn1 (h ▸ e.out_fst_mem)
        have hb1 : e.out.2 ≠ v₁ := fun h ↦ hn1 (h ▸ e.out_snd_mem)
        have ha2 : e.out.1 ≠ v₂ := fun h ↦ hn2 (h ▸ e.out_fst_mem)
        have hb2 : e.out.2 ≠ v₂ := fun h ↦ hn2 (h ▸ e.out_snd_mem)
        have hab : e.out.1 ≠ e.out.2 := fun hEq ↦
          (H₁.not_isDiag_of_mem_edgeSet
            (mem_coTree_edgeSet_iff'.mp (mem_edgeFinset.mp he)).1)
            (by rw [← e.mk_fst_out_snd_out, hEq]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hp1 : (hT₁.uniquePath e.out.1 e.out.2).edges =
            [s(e.out.1, v₁), s(v₁, e.out.2)] := by
          let p : T₁.Walk e.out.1 e.out.2 := Walk.cons (starGraph_adj.mpr ⟨ha1, .inr rfl⟩)
            (Walk.cons (starGraph_adj.mpr ⟨hb1.symm, .inl rfl⟩) Walk.nil)
          have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p, ha1, hab, hb1.symm]
          rw [← hT₁.uniquePath_eq_of_isPath hp]; rfl
        have hp2 := almostDisconnected_T2_uniquePath_other h12 hab ha1 ha2 hb1 hb2 hT₂
        exact hp1.trans hp2.symm
    have h2_1 := two_mul_treeIntersectionNumber_eq_sum_coTree hT₁G₁ hT₁
    have h2_2 := two_mul_treeIntersectionNumber_eq_sum_coTree hT₂G₂ hT₂
    have heq_sum : ∑ x ∈ (H₁.coTree T₁).edgeFinset, ∑ y ∈ (H₁.coTree T₁).edgeFinset,
          chordPairInd T₁ hT₁ x y =
        ∑ x ∈ (H₂.coTree T₂).edgeFinset, ∑ y ∈ (H₂.coTree T₂).edgeFinset,
          chordPairInd T₂ hT₂ x y := by
      rw [← hco_eq]
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      dsimp only [chordPairInd]; rw [hpaths x hx, hpaths y hy]
    omega
  dsimp only [H, H₁, H₂, T₁, T₂] at hr₁ hr₂ h12_same
  omega

end AlmostDisconnectedProperties

private lemma exists_three_distinct_of_two_lt_card {V : Type*} [Fintype V]
    (h : 2 < Fintype.card V) : ∃ v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
  classical
  obtain ⟨v₁, v₂, h12⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hne : (Finset.univ \ {v₁, v₂} : Finset V).Nonempty := Finset.card_pos.mp <| by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair h12]; omega
  obtain ⟨v₃, hv₃⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hv₃
  exact ⟨v₁, v₂, v₃, h12, Ne.symm hv₃.1, Ne.symm hv₃.2⟩

/-- For any finite vertex type `V` with `|V| > 4`, there exist graphs `G, H` and common spanning
trees `T₁, T₂` whose `treeIntersectionNumber` order strictly reverses (`<` in `G`, `=` in `H`),
with `T₁` and `T₂` adjacent in `spanningTreeGraph H`. -/
theorem exists_order_reversal_of_card_gt_four {V : Type*} [Fintype V] (hn : 4 < Fintype.card V) :
    ∃ (G H T₁ T₂ : SimpleGraph V) (h1H : T₁ ≤ H) (h2H : T₂ ≤ H)
      (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree),
      T₁ ≤ G ∧ T₂ ≤ G ∧ T₁.IsStar ∧ ¬ T₂.IsStar ∧
      (spanningTreeGraph H).Adj ⟨T₁, h1H, hT₁⟩ ⟨T₂, h2H, hT₂⟩ ∧
      treeIntersectionNumber G T₁ < treeIntersectionNumber G T₂ ∧
      treeIntersectionNumber H T₁ = treeIntersectionNumber H T₂ := by
  obtain ⟨v₁, v₂, v₃, h12, h13, h23⟩ :=
    exists_three_distinct_of_two_lt_card (V := V) (by omega)
  let H := almostDisconnectedGraph v₁ v₂ v₃
  let T₁ := starGraph v₁
  let T₂ := edgeReplace (starGraph v₁) s(v₁, v₂) s(v₂, v₃)
  have h1H : T₁ ≤ H := starGraph_le_almostDisconnectedGraph h12
  have h2H : T₂ ≤ H := edgeReplace_starGraph_le_almostDisconnectedGraph h12 h23
  have hT₁ : T₁.IsTree := isTree_starGraph v₁
  have hT₂ : T₂.IsTree := by
    simpa [T₂, Sym2.eq_swap] using isTree_edgeReplace_starGraph h13.symm h12.symm h23.symm
  have hnstar : ¬ T₂.IsStar :=
    not_isStar_edgeReplace_starGraph_of_card_gt_three (by omega) h12 h13 h23
  have hHv₂v₃ : H.Adj v₂ v₃ := ⟨h23, fun _ ↦ .inr rfl, fun h ↦ (h23 h.symm).elim⟩
  have hadj_sp : (spanningTreeGraph H).Adj ⟨T₁, h1H, hT₁⟩ ⟨T₂, h2H, hT₂⟩ :=
    (adj_spanningTreeGraph_starGraph_iff h1H ⟨T₂, h2H, hT₂⟩).mpr
      ⟨v₃, v₂, h13.symm, h12.symm, h23.symm, hHv₂v₃.symm, by simp [T₂, Sym2.eq_swap]⟩
  exact ⟨(⊤ : SimpleGraph V), H, T₁, T₂, h1H, h2H, hT₁, hT₂, le_top, le_top,
    isStar_starGraph v₁, hnstar, hadj_sp,
    treeIntersectionNumber_top_isStar_lt_of_not_isStar hn (isStar_starGraph v₁) hT₂ hnstar,
    treeIntersectionNumber_almostDisconnectedGraph_eq h12 h13 h23⟩

/-- **Main Theorem (`\label{intrinsic}`, `main.tex:1069-1148`)**: for any finite vertex type `V`
with `4 < Fintype.card V`, no function `f : SimpleGraph V → ℝ` is positively correlated with
`treeIntersectionNumber` across all ambient graphs `G`. -/
theorem not_exists_pos_corr_intrinsic_tree_invariant {V : Type*} [Fintype V]
    (hn : 4 < Fintype.card V) :
    ¬ ∃ f : SimpleGraph V → ℝ, IsPositivelyCorrelatedInvariant f := by
  rintro ⟨f, hf⟩
  obtain ⟨G, H, T₁, T₂, h1H, h2H, hT₁, hT₂, h1G, h2G, _, _, _, hlt, heq⟩ :=
    exists_order_reversal_of_card_gt_four hn
  have hf_le : f T₂ ≤ f T₁ := (hf H T₂ T₁ h2H hT₂ h1H hT₁).mpr heq.ge
  have hle_G : treeIntersectionNumber G T₂ ≤ treeIntersectionNumber G T₁ :=
    (hf G T₂ T₁ h2G hT₂ h1G hT₁).mp hf_le
  omega

/-- Negative-correlation analogue of `not_exists_pos_corr_intrinsic_tree_invariant`
(`main.tex:1024-1025`). -/
theorem not_exists_neg_corr_intrinsic_tree_invariant {V : Type*} [Fintype V]
    (hn : 4 < Fintype.card V) :
    ¬ ∃ f : SimpleGraph V → ℝ, IsNegativelyCorrelatedInvariant f := by
  rintro ⟨f, hf⟩
  obtain ⟨G, H, T₁, T₂, h1H, h2H, hT₁, hT₂, h1G, h2G, _, _, _, hlt, heq⟩ :=
    exists_order_reversal_of_card_gt_four hn
  have hf_le : f T₁ ≤ f T₂ := (hf H T₁ T₂ h1H hT₁ h2H hT₂).mpr heq.ge
  have hle_G : treeIntersectionNumber G T₂ ≤ treeIntersectionNumber G T₁ :=
    (hf G T₁ T₂ h1G hT₁ h2G hT₂).mp hf_le
  omega

/-- Non-strict local minimum remark (`main.tex:1156-1158`): on `Fin 5`,
`H = almostDisconnectedGraph 0 1 2` is a genuine non-complete graph whose star spanning tree
`starGraph 0` has an adjacent spanning tree `T₂` in `spanningTreeGraph H` with equal
`treeIntersectionNumber`. -/
theorem not_strictLocalMin_starGraph_spanningTreeGraph_witness :
    let H : SimpleGraph (Fin 5) := almostDisconnectedGraph 0 1 2
    ∃ (h0 : starGraph (0 : Fin 5) ≤ H) (T₂ : H.SpanningTree),
      H ≠ ⊤ ∧
      T₂.toSimpleGraph ≠ starGraph 0 ∧
      (spanningTreeGraph H).Adj ⟨starGraph 0, h0, isTree_starGraph 0⟩ T₂ ∧
      treeIntersectionNumber H (starGraph 0) = treeIntersectionNumber H T₂.toSimpleGraph := by
  dsimp only
  let H : SimpleGraph (Fin 5) := almostDisconnectedGraph 0 1 2
  let T₂_g := edgeReplace (starGraph (0 : Fin 5)) s(0, 1) s(1, 2)
  have h12 : (0 : Fin 5) ≠ 1 := by decide
  have h13 : (0 : Fin 5) ≠ 2 := by decide
  have h23 : (1 : Fin 5) ≠ 2 := by decide
  have h0 : starGraph (0 : Fin 5) ≤ H := starGraph_le_almostDisconnectedGraph h12
  have h2H : T₂_g ≤ H := edgeReplace_starGraph_le_almostDisconnectedGraph h12 h23
  have hT₂ : T₂_g.IsTree := by
    simpa [T₂_g, Sym2.eq_swap] using isTree_edgeReplace_starGraph h13.symm h12.symm h23.symm
  let T₂ : H.SpanningTree := ⟨T₂_g, h2H, hT₂⟩
  have hH_21 : H.Adj 2 1 := ⟨h23.symm, fun h ↦ absurd h h23.symm, fun _ ↦ .inr rfl⟩
  have hadj_sp : (spanningTreeGraph H).Adj ⟨starGraph 0, h0, isTree_starGraph 0⟩ T₂ :=
    (adj_spanningTreeGraph_starGraph_iff h0 T₂).mpr
      ⟨2, 1, h13.symm, h12.symm, h23.symm, hH_21, by simp [T₂, T₂_g, Sym2.eq_swap]⟩
  have hne_top : H ≠ ⊤ := fun hEq ↦ by
    have hadj13 : H.Adj 1 3 := by rw [hEq]; decide
    rcases hadj13.2.1 rfl with h | h <;> revert h <;> decide
  have hne_star : T₂.toSimpleGraph ≠ starGraph 0 := by
    have hns := not_isStar_edgeReplace_starGraph_of_card_gt_three (by decide) h12 h13 h23
    intro hEq
    exact hns (by rw [show edgeReplace (starGraph (0 : Fin 5)) s(0, 1) s(1, 2) = T₂.toSimpleGraph
      from rfl, hEq]; exact isStar_starGraph 0)
  exact ⟨h0, T₂, hne_top, hne_star, hadj_sp,
    treeIntersectionNumber_almostDisconnectedGraph_eq h12 h13 h23⟩

end IntrinsicInvariants

end Papers.arxiv_2102_13193

end
