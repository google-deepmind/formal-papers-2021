module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Raveaux, "On the unification of the
   graph edit distance and graph matching problems", arXiv:2104.06186 (v2),
   https://arxiv.org/abs/2104.06186, DOI: https://doi.org/10.1016/j.patrec.2021.02.014. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06186.GraphEditDistance

/-!
# Graph Edit Distance Optimization and Edge-Matching Properties

Formalization of Section 2.2 (`arXiv:2104.06186v2`) covering the Graph Edit Distance (GED)
minimization problem (Problem 1, Eq. `(3)`) and the edge-matching properties driven by vertex
correspondences (Property 1, including the Case 1 edge-subadditivity refinement).

## Main declarations

All declarations live under `Papers.arxiv_2104_06186.AttributedGraph`:

- **Trivial edit path and GED minimization**:
  `Papers.arxiv_2104_06186.AttributedGraph.trivialEditPath`,
  `Papers.arxiv_2104_06186.AttributedGraph.trivialEditPath_def`,
  `Papers.arxiv_2104_06186.AttributedGraph.mem_trivialEditPath`,
  `Papers.arxiv_2104_06186.AttributedGraph.trivialEditPath_isEditPath`,
  `Papers.arxiv_2104_06186.AttributedGraph.editPathCost`,
  `Papers.arxiv_2104_06186.AttributedGraph.editPathCost_def`,
  `Papers.arxiv_2104_06186.AttributedGraph.editPathCost_nonneg`,
  `Papers.arxiv_2104_06186.AttributedGraph.editPathCost_trivialEditPath`,
  `Papers.arxiv_2104_06186.AttributedGraph.finite_isEditPath`,
  `Papers.arxiv_2104_06186.AttributedGraph.graphEditDistance`,
  `Papers.arxiv_2104_06186.AttributedGraph.graphEditDistance_def`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsOptimalEditPath`,
  `Papers.arxiv_2104_06186.AttributedGraph.isOptimalEditPath_def`,
  `Papers.arxiv_2104_06186.AttributedGraph.isOptimalEditPath_iff`,
  `Papers.arxiv_2104_06186.AttributedGraph.editPathCost_image_nonempty`,
  `Papers.arxiv_2104_06186.AttributedGraph.editPathCost_image_bddBelow`,
  `Papers.arxiv_2104_06186.AttributedGraph.exists_isOptimalEditPath`,
  `Papers.arxiv_2104_06186.AttributedGraph.graphEditDistance_le`,
  `Papers.arxiv_2104_06186.AttributedGraph.le_graphEditDistance`,
  `Papers.arxiv_2104_06186.AttributedGraph.graphEditDistance_nonneg`,
  `Papers.arxiv_2104_06186.AttributedGraph.isOptimalEditPath_iff_cost_eq_ged`,
  `Papers.arxiv_2104_06186.AttributedGraph.exists_editPathCost_eq_graphEditDistance`.
- **Edge-matching properties**:
  `Papers.arxiv_2104_06186.AttributedGraph.isEditPath_delEdge_of_not_adj`,
  `Papers.arxiv_2104_06186.AttributedGraph.isEditPath_insEdge_of_not_adj`,
  `Papers.arxiv_2104_06186.AttributedGraph.isOptimalEditPath_substEdge_of_strict_subadditive`,
  `Papers.arxiv_2104_06186.AttributedGraph.exists_isOptimalEditPath_case1_of_subadditive`.

## Source correspondence

- `elsarticle-template-1-num.tex` (Section 2.2):
  - Problem 1 (Eq. `(3)`): `trivialEditPath`, `trivialEditPath_isEditPath`, `editPathCost`,
    `finite_isEditPath`, `graphEditDistance`, `IsOptimalEditPath`, `exists_isOptimalEditPath`,
    `isOptimalEditPath_iff_cost_eq_ged`, `exists_editPathCost_eq_graphEditDistance`.
  - Property 1: `isEditPath_delEdge_of_not_adj` (Case 2),
    `isEditPath_insEdge_of_not_adj` (Case 3),
    `isOptimalEditPath_substEdge_of_strict_subadditive` and
    `exists_isOptimalEditPath_case1_of_subadditive` (Case 1).

## Formalization notes

- In `elsarticle-template-1-num.tex` (Section 2.2,
  Property 1, Case 1), the source claims that whenever endpoints `(u_i, u_j)` and
  `(v_k, v_l)` are matched and both directed arcs `(u_i, u_j) ∈ E_1` and `(v_k, v_l) ∈ E_2`
  exist, edge substitution `((u_i, u_j) → (v_k, v_l))` is performed solely from the topological
  constraint (Definition 4). In fact, deleting `(u_i, u_j)` and inserting
  `(v_k, v_l)` also satisfies all edit path and topological constraints, and is strictly cheaper
  when `edgeDel e₁ + edgeIns e₂ < edgeSubst e₁ e₂`. Under strict edge subadditivity
  (`EditCost.IsStrictEdgeSubadditive`), every optimal edit path performs `substEdge e₁ e₂`
  (`isOptimalEditPath_substEdge_of_strict_subadditive`); under weak edge subadditivity
  (`EditCost.IsEdgeSubadditive`), there exists an optimal edit path performing `substEdge e₁ e₂`
  for all matched endpoint pairs (`exists_isOptimalEditPath_case1_of_subadditive`).
-/

public section

namespace Papers.arxiv_2104_06186

open Finset

namespace AttributedGraph

section EditDistance

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Trivial edit path transforming `G₁` into `G₂` by deleting every vertex and arc of `G₁` and
inserting every vertex and arc of `G₂`. -/
@[expose] noncomputable def trivialEditPath [Fintype V₁] [Fintype V₂]
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) :
    Finset (EditOp G₁ G₂) :=
  (((Finset.univ.map ⟨EditOp.delVertex, by intro _ _ h; cases h; rfl⟩).disjUnion
      (Finset.univ.map ⟨EditOp.insVertex, by intro _ _ h; cases h; rfl⟩)
      (Finset.disjoint_left.mpr fun o h1 h2 ↦ by
        simp only [mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, h⟩
        cases h)).disjUnion
    (G₁.arcFinset.map ⟨EditOp.delEdge, by intro _ _ h; cases h; rfl⟩)
    (Finset.disjoint_left.mpr fun o h1 h2 ↦ by
      simp only [mem_disjUnion, mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        rcases h2 with ⟨_, _, h⟩ <;> cases h)).disjUnion
  (G₂.arcFinset.map ⟨EditOp.insEdge, by intro _ _ h; cases h; rfl⟩)
  (Finset.disjoint_left.mpr fun o h1 h2 ↦ by
    simp only [mem_disjUnion, mem_map] at h1 h2
    rcases h1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
      rcases h2 with ⟨_, _, h⟩ <;> cases h)

/-- Definitional unfolding of `trivialEditPath`. -/
lemma trivialEditPath_def [Fintype V₁] [Fintype V₂]
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) :
    trivialEditPath G₁ G₂ =
      (((Finset.univ.map ⟨EditOp.delVertex, by intro _ _ h; cases h; rfl⟩).disjUnion
          (Finset.univ.map ⟨EditOp.insVertex, by intro _ _ h; cases h; rfl⟩)
          (Finset.disjoint_left.mpr fun o h1 h2 ↦ by
            simp only [mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩
            rcases h2 with ⟨_, _, h⟩
            cases h)).disjUnion
        (G₁.arcFinset.map ⟨EditOp.delEdge, by intro _ _ h; cases h; rfl⟩)
        (Finset.disjoint_left.mpr fun o h1 h2 ↦ by
          simp only [mem_disjUnion, mem_map] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            rcases h2 with ⟨_, _, h⟩ <;> cases h)).disjUnion
      (G₂.arcFinset.map ⟨EditOp.insEdge, by intro _ _ h; cases h; rfl⟩)
      (Finset.disjoint_left.mpr fun o h1 h2 ↦ by
        simp only [mem_disjUnion, mem_map] at h1 h2
        rcases h1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
          rcases h2 with ⟨_, _, h⟩ <;> cases h) :=
  rfl

/-- Membership characterization for `trivialEditPath G₁ G₂`. -/
@[simp]
theorem mem_trivialEditPath [Fintype V₁] [Fintype V₂]
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (o : EditOp G₁ G₂) :
    o ∈ trivialEditPath G₁ G₂ ↔
      (∃ u, o = .delVertex u) ∨ (∃ v, o = .insVertex v) ∨
      (∃ e₁, o = .delEdge e₁) ∨ (∃ e₂, o = .insEdge e₂) := by
  simp only [trivialEditPath_def, mem_disjUnion, mem_map, mem_univ, true_and, mem_arcFinset,
    Function.Embedding.coeFn_mk]
  tauto

/-- The trivial delete-all / insert-all edit path satisfies `IsEditPath`. -/
theorem trivialEditPath_isEditPath [Fintype V₁] [Fintype V₂]
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) :
    IsEditPath G₁ G₂ (trivialEditPath G₁ G₂) := by
  refine ⟨fun u ↦ Or.inl ⟨?_, fun v h ↦ ?_⟩, fun v ↦ Or.inl ⟨?_, fun u h ↦ ?_⟩,
    fun e₁ ↦ Or.inl ⟨?_, fun e₂ h ↦ ?_⟩, fun e₂ ↦ Or.inl ⟨?_, fun e₁ h ↦ ?_⟩,
    fun e₁ e₂ h ↦ ?_⟩ <;> simp at *

/-- Total cost of an edit operation set `lam` under edit cost function `c`. -/
@[expose] def editPathCost (c : EditCost G₁ G₂) (lam : Finset (EditOp G₁ G₂)) : ℝ :=
  ∑ o ∈ lam, c.eval o

/-- Definitional unfolding of `editPathCost`. -/
lemma editPathCost_def (c : EditCost G₁ G₂) (lam : Finset (EditOp G₁ G₂)) :
    editPathCost c lam = ∑ o ∈ lam, c.eval o := rfl

/-- Every edit operation set has nonnegative cost under a nonnegative edit cost function. -/
theorem editPathCost_nonneg {c : EditCost G₁ G₂} (hc : c.IsNonneg)
    (lam : Finset (EditOp G₁ G₂)) : 0 ≤ editPathCost c lam := by
  rw [editPathCost_def]
  exact Finset.sum_nonneg fun o _ ↦ hc.eval_nonneg o

/-- Total cost of the trivial edit path `trivialEditPath G₁ G₂` equals the sum of all vertex and
edge deletion/insertion costs. -/
theorem editPathCost_trivialEditPath [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    editPathCost c (trivialEditPath G₁ G₂) =
      ∑ u : V₁, c.vertexDel u + ∑ v : V₂, c.vertexIns v +
      ∑ e₁ ∈ G₁.arcFinset, c.edgeDel e₁ + ∑ e₂ ∈ G₂.arcFinset, c.edgeIns e₂ := by
  rw [editPathCost_def c, trivialEditPath_def]
  simp only [sum_disjUnion, sum_map, Function.Embedding.coeFn_mk,
    EditCost.eval_delVertex, EditCost.eval_insVertex,
    EditCost.eval_delEdge, EditCost.eval_insEdge]

/-- On finite vertex types, the set of valid complete edit paths is finite. -/
theorem finite_isEditPath [Finite V₁] [Finite V₂]
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) :
    {lam : Finset (EditOp G₁ G₂) | IsEditPath G₁ G₂ lam}.Finite :=
  Set.toFinite _

/-- The Graph Edit Distance `d_min(G₁, G₂)` between attributed graphs `G₁` and `G₂` under edit
cost `c`, defined as the infimum of `editPathCost c lam` over all `IsEditPath G₁ G₂ lam`. -/
@[expose] noncomputable def graphEditDistance (c : EditCost G₁ G₂) : ℝ :=
  sInf (editPathCost c '' {lam | IsEditPath G₁ G₂ lam})

/-- Definitional unfolding of `graphEditDistance`. -/
lemma graphEditDistance_def (c : EditCost G₁ G₂) :
    graphEditDistance c = sInf (editPathCost c '' {lam | IsEditPath G₁ G₂ lam}) := rfl

/-- Predicate expressing that `lam` is a minimum-cost complete edit path between `G₁` and `G₂`
under `c`. -/
@[expose] def IsOptimalEditPath (c : EditCost G₁ G₂) (lam : Finset (EditOp G₁ G₂)) : Prop :=
  IsEditPath G₁ G₂ lam ∧ ∀ lam', IsEditPath G₁ G₂ lam' → editPathCost c lam ≤ editPathCost c lam'

/-- Definitional unfolding of `IsOptimalEditPath`. -/
lemma isOptimalEditPath_def (c : EditCost G₁ G₂) (lam : Finset (EditOp G₁ G₂)) :
    IsOptimalEditPath c lam =
      (IsEditPath G₁ G₂ lam ∧
        ∀ lam', IsEditPath G₁ G₂ lam' → editPathCost c lam ≤ editPathCost c lam') :=
  rfl

@[grind =]
theorem isOptimalEditPath_iff (c : EditCost G₁ G₂) (lam : Finset (EditOp G₁ G₂)) :
    IsOptimalEditPath c lam ↔
      IsEditPath G₁ G₂ lam ∧
        ∀ lam', IsEditPath G₁ G₂ lam' → editPathCost c lam ≤ editPathCost c lam' := by
  rw [isOptimalEditPath_def c lam]

/-- The set of costs of valid complete edit paths between finite graphs is nonempty. -/
theorem editPathCost_image_nonempty [Finite V₁] [Finite V₂] (c : EditCost G₁ G₂) :
    (editPathCost c '' {lam | IsEditPath G₁ G₂ lam}).Nonempty :=
  let h1 : Fintype V₁ := Fintype.ofFinite V₁
  let h2 : Fintype V₂ := Fintype.ofFinite V₂
  ⟨editPathCost c (@trivialEditPath _ _ _ _ h1 h2 G₁ G₂),
    @trivialEditPath _ _ _ _ h1 h2 G₁ G₂,
    @trivialEditPath_isEditPath _ _ _ _ h1 h2 G₁ G₂, rfl⟩

/-- The set of costs of valid complete edit paths between finite graphs is bounded below. -/
theorem editPathCost_image_bddBelow [Finite V₁] [Finite V₂] (c : EditCost G₁ G₂) :
    BddBelow (editPathCost c '' {lam | IsEditPath G₁ G₂ lam}) :=
  ((finite_isEditPath G₁ G₂).image (editPathCost c)).bddBelow

/-- Every pair of finite attributed graphs admits an optimal complete edit path under any
`EditCost`. -/
theorem exists_isOptimalEditPath [Finite V₁] [Finite V₂] (c : EditCost G₁ G₂) :
    ∃ lam, IsOptimalEditPath c lam := by
  have hfin := finite_isEditPath G₁ G₂
  obtain ⟨_, lam₀, hlam₀, _⟩ := editPathCost_image_nonempty c
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr ⟨lam₀, hlam₀⟩
  obtain ⟨lam, hlam_mem, hmin⟩ := Finset.exists_min_image hfin.toFinset (editPathCost c) hne
  exact ⟨lam, hfin.mem_toFinset.mp hlam_mem, fun lam' hlam' ↦
    hmin lam' (hfin.mem_toFinset.mpr hlam')⟩

/-- The graph edit distance is at most the cost of any valid complete edit path. -/
theorem graphEditDistance_le [Finite V₁] [Finite V₂] (c : EditCost G₁ G₂)
    {lam : Finset (EditOp G₁ G₂)} (hlam : IsEditPath G₁ G₂ lam) :
    graphEditDistance c ≤ editPathCost c lam := by
  rw [graphEditDistance_def]
  exact csInf_le (editPathCost_image_bddBelow c) ⟨lam, hlam, rfl⟩

/-- If `r` is a lower bound on the cost of every valid complete edit path, then `r` is at most
`graphEditDistance c`. -/
theorem le_graphEditDistance [Finite V₁] [Finite V₂] (c : EditCost G₁ G₂) {r : ℝ}
    (hr : ∀ lam, IsEditPath G₁ G₂ lam → r ≤ editPathCost c lam) :
    r ≤ graphEditDistance c := by
  rw [graphEditDistance_def]
  refine le_csInf (editPathCost_image_nonempty c) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact hr lam hlam

/-- The graph edit distance is nonnegative whenever `c` is nonnegative. -/
theorem graphEditDistance_nonneg [Finite V₁] [Finite V₂] {c : EditCost G₁ G₂}
    (hc : c.IsNonneg) : 0 ≤ graphEditDistance c :=
  le_graphEditDistance c fun lam _ ↦ editPathCost_nonneg hc lam

/-- An edit path is optimal if and only if it is valid and its cost equals `graphEditDistance c`.
-/
theorem isOptimalEditPath_iff_cost_eq_ged [Finite V₁] [Finite V₂]
    (c : EditCost G₁ G₂) (lam : Finset (EditOp G₁ G₂)) :
    IsOptimalEditPath c lam ↔
      IsEditPath G₁ G₂ lam ∧ editPathCost c lam = graphEditDistance c := by
  constructor
  · rintro ⟨hlam, hmin⟩
    exact ⟨hlam, le_antisymm (le_graphEditDistance c hmin) (graphEditDistance_le c hlam)⟩
  · rintro ⟨hlam, heq⟩
    exact ⟨hlam, fun lam' hlam' ↦ heq.symm ▸ graphEditDistance_le c hlam'⟩

/-- There exists a valid complete edit path whose cost achieves `graphEditDistance c`. -/
theorem exists_editPathCost_eq_graphEditDistance [Finite V₁] [Finite V₂]
    (c : EditCost G₁ G₂) :
    ∃ lam, IsEditPath G₁ G₂ lam ∧ editPathCost c lam = graphEditDistance c := by
  obtain ⟨lam, hopt⟩ := exists_isOptimalEditPath c
  exact ⟨lam, (isOptimalEditPath_iff_cost_eq_ged c lam).mp hopt⟩

end EditDistance

section EdgeMatchingProperties

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}
variable {lam : Finset (EditOp G₁ G₂)}

/-- **Edge-matching property (missing target arc)**: if the endpoints of a source arc `e₁` are
substituted with `v₁` and `v₂` in an edit path `lam`, and there is no arc from `v₁` to `v₂` in
`G₂`, then `lam` must delete `e₁`. -/
theorem isEditPath_delEdge_of_not_adj (hlam : IsEditPath G₁ G₂ lam)
    (e₁ : G₁.digraph.arcSet) {v₁ v₂ : V₂}
    (h₁ : EditOp.substVertex e₁.1.1 v₁ ∈ lam)
    (h₂ : EditOp.substVertex e₁.1.2 v₂ ∈ lam)
    (hnadj : ¬ G₂.digraph.Adj v₁ v₂) :
    EditOp.delEdge e₁ ∈ lam := by
  rcases hlam.delEdge_or_substEdge e₁ with hdel | ⟨e₂, hsub⟩
  · exact hdel
  · obtain ⟨hs1, hs2⟩ := hlam.topology hsub
    have hv1 : e₂.1.1 = v₁ := hlam.substVertex_unique_right hs1 h₁
    have hv2 : e₂.1.2 = v₂ := hlam.substVertex_unique_right hs2 h₂
    have hadj : G₂.digraph.Adj v₁ v₂ := by
      rw [← hv1, ← hv2]
      exact Digraph.mem_arcSet_iff.mp e₂.2
    exact False.elim (hnadj hadj)

/-- **Edge-matching property (missing source arc)**: if `u₁` and `u₂` are substituted with the
endpoints of a target arc `e₂` in an edit path `lam`, and there is no arc from `u₁` to `u₂` in
`G₁`, then `lam` must insert `e₂`. -/
theorem isEditPath_insEdge_of_not_adj (hlam : IsEditPath G₁ G₂ lam)
    {u₁ u₂ : V₁} (e₂ : G₂.digraph.arcSet)
    (h₁ : EditOp.substVertex u₁ e₂.1.1 ∈ lam)
    (h₂ : EditOp.substVertex u₂ e₂.1.2 ∈ lam)
    (hnadj : ¬ G₁.digraph.Adj u₁ u₂) :
    EditOp.insEdge e₂ ∈ lam := by
  rcases hlam.insEdge_or_substEdge e₂ with hins | ⟨e₁, hsub⟩
  · exact hins
  · obtain ⟨hs1, hs2⟩ := hlam.topology hsub
    have hu1 : e₁.1.1 = u₁ := hlam.substVertex_unique_left hs1 h₁
    have hu2 : e₁.1.2 = u₂ := hlam.substVertex_unique_left hs2 h₂
    have hadj : G₁.digraph.Adj u₁ u₂ := by
      rw [← hu1, ← hu2]
      exact Digraph.mem_arcSet_iff.mp e₁.2
    exact False.elim (hnadj hadj)

private lemma isEditPath_delEdge_and_insEdge_of_not_substEdge
    (hlam : IsEditPath G₁ G₂ lam)
    {e₁ : G₁.digraph.arcSet} {e₂ : G₂.digraph.arcSet}
    (h₁ : EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam)
    (h₂ : EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam)
    (hnot : EditOp.substEdge e₁ e₂ ∉ lam) :
    EditOp.delEdge e₁ ∈ lam ∧ EditOp.insEdge e₂ ∈ lam := by
  constructor
  · rcases hlam.delEdge_or_substEdge e₁ with hdel | ⟨e₂', hsub⟩
    · exact hdel
    · obtain ⟨hs1, hs2⟩ := hlam.topology hsub
      have heq : e₂' = e₂ := Subtype.ext (Prod.ext
        (hlam.substVertex_unique_right hs1 h₁)
        (hlam.substVertex_unique_right hs2 h₂))
      exact False.elim (hnot (heq ▸ hsub))
  · rcases hlam.insEdge_or_substEdge e₂ with hins | ⟨e₁', hsub⟩
    · exact hins
    · obtain ⟨hs1, hs2⟩ := hlam.topology hsub
      have heq : e₁' = e₁ := Subtype.ext (Prod.ext
        (hlam.substVertex_unique_left hs1 h₁)
        (hlam.substVertex_unique_left hs2 h₂))
      exact False.elim (hnot (heq ▸ hsub))

private lemma swapEdge_props [DecidableEq (EditOp G₁ G₂)]
    (hlam : IsEditPath G₁ G₂ lam)
    {e₁ : G₁.digraph.arcSet} {e₂ : G₂.digraph.arcSet}
    (h₁ : EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam)
    (h₂ : EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam)
    (hnot : EditOp.substEdge e₁ e₂ ∉ lam) :
    let lam' := insert (EditOp.substEdge e₁ e₂)
      ((lam.erase (EditOp.delEdge e₁)).erase (EditOp.insEdge e₂))
    IsEditPath G₁ G₂ lam' ∧
      lam'.card + 1 = lam.card ∧
      ∀ c : EditCost G₁ G₂,
        editPathCost c lam' + (c.edgeDel e₁ + c.edgeIns e₂) =
          editPathCost c lam + c.edgeSubst e₁ e₂ := by
  intro lam'
  obtain ⟨hdel, hins⟩ := isEditPath_delEdge_and_insEdge_of_not_substEdge hlam h₁ h₂ hnot
  have hmem_vtx : ∀ u v, EditOp.substVertex u v ∈ lam' ↔ EditOp.substVertex u v ∈ lam := by
    intro u v; simp [lam']
  have hmem_delv : ∀ u, EditOp.delVertex u ∈ lam' ↔ EditOp.delVertex u ∈ lam := by
    intro u; simp [lam']
  have hmem_insv : ∀ v, EditOp.insVertex v ∈ lam' ↔ EditOp.insVertex v ∈ lam := by
    intro v; simp [lam']
  have hmem_dele : ∀ e, EditOp.delEdge e ∈ lam' ↔ EditOp.delEdge e ∈ lam ∧ e ≠ e₁ := by
    intro e; simp [lam', and_comm]
  have hmem_inse : ∀ e, EditOp.insEdge e ∈ lam' ↔ EditOp.insEdge e ∈ lam ∧ e ≠ e₂ := by
    intro e; simp [lam', and_comm]
  have hmem_sube : ∀ e e', EditOp.substEdge e e' ∈ lam' ↔
      (e = e₁ ∧ e' = e₂) ∨ EditOp.substEdge e e' ∈ lam := by
    intro e e'; simp [lam', eq_comm]
  have his : IsEditPath G₁ G₂ lam' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u
      simpa [hmem_delv, hmem_vtx] using hlam.1 u
    · intro v
      simpa [hmem_insv, hmem_vtx] using hlam.2.1 v
    · intro e
      by_cases he : e = e₁
      · subst he
        right
        refine ⟨by simp [hmem_dele], e₂, (hmem_sube e e₂).mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
        intro e' he'
        rcases (hmem_sube e e').mp he' with ⟨_, rfl⟩ | hsub
        · rfl
        · exact False.elim (hlam.delEdge_not_substEdge hdel e' hsub)
      · rcases hlam.2.2.1 e with ⟨hde, hno⟩ | ⟨hnde, e', he', huniq⟩
        · left
          refine ⟨(hmem_dele e).mpr ⟨hde, he⟩, fun e'' he'' ↦ ?_⟩
          rcases (hmem_sube e e'').mp he'' with ⟨hbad, _⟩ | hsub
          · exact he hbad
          · exact hno e'' hsub
        · right
          refine ⟨fun hbad ↦ hnde ((hmem_dele e).mp hbad).1, e',
            (hmem_sube e e').mpr (Or.inr he'), fun e'' he'' ↦ ?_⟩
          rcases (hmem_sube e e'').mp he'' with ⟨hbad, _⟩ | hsub
          · exact False.elim (he hbad)
          · exact huniq e'' hsub
    · intro e'
      by_cases he' : e' = e₂
      · subst he'
        right
        refine ⟨by simp [hmem_inse], e₁, (hmem_sube e₁ e').mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
        intro e he
        rcases (hmem_sube e e').mp he with ⟨rfl, _⟩ | hsub
        · rfl
        · exact False.elim (hlam.insEdge_not_substEdge hins e hsub)
      · rcases hlam.2.2.2.1 e' with ⟨hine, hno⟩ | ⟨hnine, e, he, huniq⟩
        · left
          refine ⟨(hmem_inse e').mpr ⟨hine, he'⟩, fun e'' he'' ↦ ?_⟩
          rcases (hmem_sube e'' e').mp he'' with ⟨_, hbad⟩ | hsub
          · exact he' hbad
          · exact hno e'' hsub
        · right
          refine ⟨fun hbad ↦ hnine ((hmem_inse e').mp hbad).1, e,
            (hmem_sube e e').mpr (Or.inr he), fun e'' he'' ↦ ?_⟩
          rcases (hmem_sube e'' e').mp he'' with ⟨_, hbad⟩ | hsub
          · exact False.elim (he' hbad)
          · exact huniq e'' hsub
    · intro e e' he
      rcases (hmem_sube e e').mp he with ⟨rfl, rfl⟩ | hsub
      · exact ⟨(hmem_vtx _ _).mpr h₁, (hmem_vtx _ _).mpr h₂⟩
      · obtain ⟨hs1, hs2⟩ := hlam.topology hsub
        exact ⟨(hmem_vtx _ _).mpr hs1, (hmem_vtx _ _).mpr hs2⟩
  have hins_mem_erase : EditOp.insEdge e₂ ∈ lam.erase (EditOp.delEdge e₁) :=
    mem_erase.mpr ⟨by simp, hins⟩
  have hnot_mem_erase :
      EditOp.substEdge e₁ e₂ ∉ (lam.erase (EditOp.delEdge e₁)).erase (EditOp.insEdge e₂) := by
    intro h
    exact hnot (mem_of_mem_erase (mem_of_mem_erase h))
  have hcard : lam'.card + 1 = lam.card := by
    have h1 := card_erase_add_one hdel
    have h2 := card_erase_add_one hins_mem_erase
    have h3 : lam'.card =
        ((lam.erase (EditOp.delEdge e₁)).erase (EditOp.insEdge e₂)).card + 1 :=
      card_insert_of_notMem hnot_mem_erase
    omega
  refine ⟨his, hcard, fun c ↦ ?_⟩
  rw [editPathCost_def, editPathCost_def]
  have hs_ins : ∑ o ∈ lam', c.eval o =
      c.edgeSubst e₁ e₂ +
        ∑ o ∈ (lam.erase (EditOp.delEdge e₁)).erase (EditOp.insEdge e₂), c.eval o := by
    rw [sum_insert hnot_mem_erase, EditCost.eval_substEdge]
  have hs_e2 : c.edgeIns e₂ +
      ∑ o ∈ (lam.erase (EditOp.delEdge e₁)).erase (EditOp.insEdge e₂), c.eval o =
      ∑ o ∈ lam.erase (EditOp.delEdge e₁), c.eval o := by
    rw [← EditCost.eval_insEdge c e₂]
    exact add_sum_erase (lam.erase (EditOp.delEdge e₁)) (EditCost.eval c) hins_mem_erase
  have hs_e1 : c.edgeDel e₁ + ∑ o ∈ lam.erase (EditOp.delEdge e₁), c.eval o =
      ∑ o ∈ lam, c.eval o := by
    rw [← EditCost.eval_delEdge c e₁]
    exact add_sum_erase lam (EditCost.eval c) hdel
  linarith

/-- **Edge-matching property (strict edge subadditivity)**: under a strictly edge-subadditive
edit cost `c`, every optimal edit path substitutes `e₁` with `e₂` whenever both endpoint pairs
`(e₁.1.1, e₂.1.1)` and `(e₁.1.2, e₂.1.2)` are substituted. -/
theorem isOptimalEditPath_substEdge_of_strict_subadditive
    {c : EditCost G₁ G₂}
    (hc : c.IsStrictEdgeSubadditive) {lam : Finset (EditOp G₁ G₂)}
    (hopt : IsOptimalEditPath c lam)
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet)
    (h₁ : EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam)
    (h₂ : EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam) :
    EditOp.substEdge e₁ e₂ ∈ lam := by
  classical
  by_contra hnot
  obtain ⟨hlam, hmin⟩ := hopt
  obtain ⟨his', _, hcost'⟩ := swapEdge_props hlam h₁ h₂ hnot
  have hle : editPathCost c lam ≤
      editPathCost c (insert (EditOp.substEdge e₁ e₂)
        ((lam.erase (EditOp.delEdge e₁)).erase (EditOp.insEdge e₂))) :=
    hmin _ his'
  have hlt : c.edgeSubst e₁ e₂ < c.edgeDel e₁ + c.edgeIns e₂ :=
    (EditCost.isStrictEdgeSubadditive_iff c).mp hc e₁ e₂
  linarith [hcost' c]

/-- **Edge-matching property (weak edge subadditivity)**: under a weakly edge-subadditive edit
cost `c`, there exists an optimal edit path performing `substEdge e₁ e₂` for every pair of arcs
`e₁, e₂` whose endpoint pairs are both substituted. -/
theorem exists_isOptimalEditPath_case1_of_subadditive
    [Finite V₁] [Finite V₂] {c : EditCost G₁ G₂}
    (hc : c.IsEdgeSubadditive) :
    ∃ lam, IsOptimalEditPath c lam ∧
      ∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet,
        EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam →
        EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam →
        EditOp.substEdge e₁ e₂ ∈ lam := by
  classical
  have hstep : ∀ n : ℕ, ∀ lam : Finset (EditOp G₁ G₂),
      lam.card = n → IsOptimalEditPath c lam →
      ∃ lam', IsOptimalEditPath c lam' ∧
        ∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet,
          EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam' →
          EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam' →
          EditOp.substEdge e₁ e₂ ∈ lam' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro lam hcard hopt
      by_cases hcase1 : ∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet,
          EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam →
          EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam →
          EditOp.substEdge e₁ e₂ ∈ lam
      · exact ⟨lam, hopt, hcase1⟩
      · push Not at hcase1
        obtain ⟨e₁, e₂, h₁, h₂, hnot⟩ := hcase1
        obtain ⟨hlam, hmin⟩ := hopt
        obtain ⟨his', hcard', hcost'⟩ := swapEdge_props hlam h₁ h₂ hnot
        have hsub : c.edgeSubst e₁ e₂ ≤ c.edgeDel e₁ + c.edgeIns e₂ :=
          (EditCost.isEdgeSubadditive_iff c).mp hc e₁ e₂
        have hcost_le : editPathCost c (insert (EditOp.substEdge e₁ e₂)
            ((lam.erase (EditOp.delEdge e₁)).erase (EditOp.insEdge e₂))) ≤
            editPathCost c lam := by
          linarith [hcost' c]
        have hopt' : IsOptimalEditPath c (insert (EditOp.substEdge e₁ e₂)
            ((lam.erase (EditOp.delEdge e₁)).erase (EditOp.insEdge e₂))) :=
          ⟨his', fun lam'' hlam'' ↦ hcost_le.trans (hmin lam'' hlam'')⟩
        have hlt : (insert (EditOp.substEdge e₁ e₂)
            ((lam.erase (EditOp.delEdge e₁)).erase (EditOp.insEdge e₂))).card < n := by
          omega
        exact ih _ hlt _ rfl hopt'
  obtain ⟨lam₀, hopt₀⟩ := exists_isOptimalEditPath c
  exact hstep lam₀.card lam₀ rfl hopt₀

end EdgeMatchingProperties

end AttributedGraph

end Papers.arxiv_2104_06186
