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

public import Papers.arxiv_2104_06186.Defs

/-!
# Graph Edit Paths, Constraints, and Constructive Graph Transformation

Formalization of Section 2.2 (`arXiv:2104.06186v2`) on complete graph edit paths, edit path
constraints, and constructive graph transformation.

## Main declarations

All declarations live under `Papers.arxiv_2104_06186.AttributedGraph`:

- **Edit paths and constraints**:
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath`,
  `Papers.arxiv_2104_06186.AttributedGraph.isEditPath_def`,
  `Papers.arxiv_2104_06186.AttributedGraph.isEditPath_iff`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.delVertex_not_substVertex`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.substVertex_unique_right`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.delVertex_or_substVertex`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.insVertex_not_substVertex`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.substVertex_unique_left`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.insVertex_or_substVertex`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.delEdge_not_substEdge`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.substEdge_unique_right`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.delEdge_or_substEdge`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.insEdge_not_substEdge`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.substEdge_unique_left`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.insEdge_or_substEdge`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.topology`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.delEdge_of_delVertex_left`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.delEdge_of_delVertex_right`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.endpoints_present_of_insEdge`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.edge_unique_to_target`,
  `Papers.arxiv_2104_06186.AttributedGraph.IsEditPath.card_pos_of_nonempty`.
- **Constructive graph transformation**:
  `Papers.arxiv_2104_06186.AttributedGraph.EditedVertex`,
  `Papers.arxiv_2104_06186.AttributedGraph.editedVertex_def`,
  `Papers.arxiv_2104_06186.AttributedGraph.editedVertexEquiv`,
  `Papers.arxiv_2104_06186.AttributedGraph.editedVertexEquiv_apply_inl`,
  `Papers.arxiv_2104_06186.AttributedGraph.editedVertexEquiv_apply_inr`,
  `Papers.arxiv_2104_06186.AttributedGraph.editedVertexEquiv_symm_apply_ins`,
  `Papers.arxiv_2104_06186.AttributedGraph.editedVertexEquiv_symm_apply_subst`,
  `Papers.arxiv_2104_06186.AttributedGraph.applyEditPath`,
  `Papers.arxiv_2104_06186.AttributedGraph.applyEditPath_digraph_adj`,
  `Papers.arxiv_2104_06186.AttributedGraph.applyEditPathDigraphIso`,
  `Papers.arxiv_2104_06186.AttributedGraph.applyEditPathDigraphIso_apply`,
  `Papers.arxiv_2104_06186.AttributedGraph.applyEditPath_vertexLabel_eq`,
  `Papers.arxiv_2104_06186.AttributedGraph.applyEditPath_edgeLabel_eq`.

## Source correspondence

- `elsarticle-template-1-num.tex` (Section 2.2):
  - Definition 1 (`Edit Path`): `IsEditPath`, `EditedVertex`, `editedVertexEquiv`,
    `applyEditPath`, `applyEditPathDigraphIso`, `applyEditPath_vertexLabel_eq`,
    `applyEditPath_edgeLabel_eq`.
  - Definition 2 (`Edit operations constraints`): `IsEditPath.delEdge_of_delVertex_left`,
    `IsEditPath.delEdge_of_delVertex_right`, `IsEditPath.endpoints_present_of_insEdge`,
    `IsEditPath.edge_unique_to_target`.
  - Definition 3 (`Edit path constraints`): `IsEditPath.card_pos_of_nonempty` and the partition
    axioms of `IsEditPath`.
  - Definition 4 (`Topological constraint`): `IsEditPath.topology`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06186

open Finset

namespace AttributedGraph

section EditPath

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}
variable {lam : Finset (EditOp G₁ G₂)}

/-- A finite set of edit operations `lam : Finset (EditOp G₁ G₂)` is a complete edit path from
`G₁` to `G₂` if it partitions vertices of `V₁` (each deleted or uniquely substituted), vertices of
`V₂` (each inserted or uniquely substituted), directed arcs of `G₁` (each deleted or uniquely
substituted), and directed arcs of `G₂` (each inserted or uniquely substituted), while obeying the
topological constraint that substituting two arcs requires substituting both pairs of endpoints. -/
@[expose] def IsEditPath (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (lam : Finset (EditOp G₁ G₂)) : Prop :=
  (∀ u : V₁, (EditOp.delVertex u ∈ lam ∧ ∀ v : V₂, EditOp.substVertex u v ∉ lam) ∨
    (EditOp.delVertex u ∉ lam ∧ ∃! v : V₂, EditOp.substVertex u v ∈ lam)) ∧
  (∀ v : V₂, (EditOp.insVertex v ∈ lam ∧ ∀ u : V₁, EditOp.substVertex u v ∉ lam) ∨
    (EditOp.insVertex v ∉ lam ∧ ∃! u : V₁, EditOp.substVertex u v ∈ lam)) ∧
  (∀ e₁ : G₁.digraph.arcSet,
    (EditOp.delEdge e₁ ∈ lam ∧ ∀ e₂ : G₂.digraph.arcSet, EditOp.substEdge e₁ e₂ ∉ lam) ∨
    (EditOp.delEdge e₁ ∉ lam ∧ ∃! e₂ : G₂.digraph.arcSet, EditOp.substEdge e₁ e₂ ∈ lam)) ∧
  (∀ e₂ : G₂.digraph.arcSet,
    (EditOp.insEdge e₂ ∈ lam ∧ ∀ e₁ : G₁.digraph.arcSet, EditOp.substEdge e₁ e₂ ∉ lam) ∨
    (EditOp.insEdge e₂ ∉ lam ∧ ∃! e₁ : G₁.digraph.arcSet, EditOp.substEdge e₁ e₂ ∈ lam)) ∧
  (∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet,
    EditOp.substEdge e₁ e₂ ∈ lam →
      EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam ∧ EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam)

/-- Definitional unfolding of `IsEditPath`. -/
lemma isEditPath_def (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (lam : Finset (EditOp G₁ G₂)) :
    IsEditPath G₁ G₂ lam =
      ((∀ u : V₁, (EditOp.delVertex u ∈ lam ∧ ∀ v : V₂, EditOp.substVertex u v ∉ lam) ∨
        (EditOp.delVertex u ∉ lam ∧ ∃! v : V₂, EditOp.substVertex u v ∈ lam)) ∧
      (∀ v : V₂, (EditOp.insVertex v ∈ lam ∧ ∀ u : V₁, EditOp.substVertex u v ∉ lam) ∨
        (EditOp.insVertex v ∉ lam ∧ ∃! u : V₁, EditOp.substVertex u v ∈ lam)) ∧
      (∀ e₁ : G₁.digraph.arcSet,
        (EditOp.delEdge e₁ ∈ lam ∧ ∀ e₂ : G₂.digraph.arcSet, EditOp.substEdge e₁ e₂ ∉ lam) ∨
        (EditOp.delEdge e₁ ∉ lam ∧ ∃! e₂ : G₂.digraph.arcSet, EditOp.substEdge e₁ e₂ ∈ lam)) ∧
      (∀ e₂ : G₂.digraph.arcSet,
        (EditOp.insEdge e₂ ∈ lam ∧ ∀ e₁ : G₁.digraph.arcSet, EditOp.substEdge e₁ e₂ ∉ lam) ∨
        (EditOp.insEdge e₂ ∉ lam ∧ ∃! e₁ : G₁.digraph.arcSet, EditOp.substEdge e₁ e₂ ∈ lam)) ∧
      (∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet,
        EditOp.substEdge e₁ e₂ ∈ lam →
          EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam ∧ EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam)) :=
  rfl

/-- Logical equivalence characterization of `IsEditPath`. -/
theorem isEditPath_iff (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (lam : Finset (EditOp G₁ G₂)) :
    IsEditPath G₁ G₂ lam ↔
      (∀ u : V₁, (EditOp.delVertex u ∈ lam ∧ ∀ v : V₂, EditOp.substVertex u v ∉ lam) ∨
        (EditOp.delVertex u ∉ lam ∧ ∃! v : V₂, EditOp.substVertex u v ∈ lam)) ∧
      (∀ v : V₂, (EditOp.insVertex v ∈ lam ∧ ∀ u : V₁, EditOp.substVertex u v ∉ lam) ∨
        (EditOp.insVertex v ∉ lam ∧ ∃! u : V₁, EditOp.substVertex u v ∈ lam)) ∧
      (∀ e₁ : G₁.digraph.arcSet,
        (EditOp.delEdge e₁ ∈ lam ∧ ∀ e₂ : G₂.digraph.arcSet, EditOp.substEdge e₁ e₂ ∉ lam) ∨
        (EditOp.delEdge e₁ ∉ lam ∧ ∃! e₂ : G₂.digraph.arcSet, EditOp.substEdge e₁ e₂ ∈ lam)) ∧
      (∀ e₂ : G₂.digraph.arcSet,
        (EditOp.insEdge e₂ ∈ lam ∧ ∀ e₁ : G₁.digraph.arcSet, EditOp.substEdge e₁ e₂ ∉ lam) ∨
        (EditOp.insEdge e₂ ∉ lam ∧ ∃! e₁ : G₁.digraph.arcSet, EditOp.substEdge e₁ e₂ ∈ lam)) ∧
      (∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet,
        EditOp.substEdge e₁ e₂ ∈ lam →
          EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam ∧ EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam) :=
  .rfl

/-- Deleting a source vertex `u` in an edit path excludes substituting `u` with any target
vertex `v`. -/
theorem IsEditPath.delVertex_not_substVertex (hlam : IsEditPath G₁ G₂ lam)
    {u : V₁} (hdel : EditOp.delVertex u ∈ lam) (v : V₂) :
    EditOp.substVertex u v ∉ lam := by
  rcases hlam.1 u with ⟨_, hno⟩ | ⟨hndel, _⟩
  · exact hno v
  · exact absurd hdel hndel

/-- Every source vertex `u` is substituted with at most one target vertex in an edit path. -/
theorem IsEditPath.substVertex_unique_right (hlam : IsEditPath G₁ G₂ lam)
    {u : V₁} {v₁ v₂ : V₂} (h₁ : EditOp.substVertex u v₁ ∈ lam)
    (h₂ : EditOp.substVertex u v₂ ∈ lam) : v₁ = v₂ := by
  rcases hlam.1 u with ⟨_, hno⟩ | ⟨_, v, _, hv⟩
  · exact absurd h₁ (hno v₁)
  · exact (hv v₁ h₁).trans (hv v₂ h₂).symm

/-- Every source vertex `u` in an edit path is either deleted or substituted with some target
vertex. -/
theorem IsEditPath.delVertex_or_substVertex (hlam : IsEditPath G₁ G₂ lam) (u : V₁) :
    EditOp.delVertex u ∈ lam ∨ ∃ v : V₂, EditOp.substVertex u v ∈ lam := by
  rcases hlam.1 u with ⟨hdel, _⟩ | ⟨_, v, hv, _⟩
  · exact Or.inl hdel
  · exact Or.inr ⟨v, hv⟩

/-- Inserting a target vertex `v` in an edit path excludes substituting any source vertex `u`
with `v`. -/
theorem IsEditPath.insVertex_not_substVertex (hlam : IsEditPath G₁ G₂ lam)
    {v : V₂} (hins : EditOp.insVertex v ∈ lam) (u : V₁) :
    EditOp.substVertex u v ∉ lam := by
  rcases hlam.2.1 v with ⟨_, hno⟩ | ⟨hnins, _⟩
  · exact hno u
  · exact absurd hins hnins

/-- Every target vertex `v` is substituted from at most one source vertex in an edit path. -/
theorem IsEditPath.substVertex_unique_left (hlam : IsEditPath G₁ G₂ lam)
    {u₁ u₂ : V₁} {v : V₂} (h₁ : EditOp.substVertex u₁ v ∈ lam)
    (h₂ : EditOp.substVertex u₂ v ∈ lam) : u₁ = u₂ := by
  rcases hlam.2.1 v with ⟨_, hno⟩ | ⟨_, u, _, hu⟩
  · exact absurd h₁ (hno u₁)
  · exact (hu u₁ h₁).trans (hu u₂ h₂).symm

/-- Every target vertex `v` in an edit path is either inserted or substituted from some source
vertex. -/
theorem IsEditPath.insVertex_or_substVertex (hlam : IsEditPath G₁ G₂ lam) (v : V₂) :
    EditOp.insVertex v ∈ lam ∨ ∃ u : V₁, EditOp.substVertex u v ∈ lam := by
  rcases hlam.2.1 v with ⟨hins, _⟩ | ⟨_, u, hu, _⟩
  · exact Or.inl hins
  · exact Or.inr ⟨u, hu⟩

/-- Deleting a source arc `e₁` in an edit path excludes substituting `e₁` with any target arc. -/
theorem IsEditPath.delEdge_not_substEdge (hlam : IsEditPath G₁ G₂ lam)
    {e₁ : G₁.digraph.arcSet} (hdel : EditOp.delEdge e₁ ∈ lam) (e₂ : G₂.digraph.arcSet) :
    EditOp.substEdge e₁ e₂ ∉ lam := by
  rcases hlam.2.2.1 e₁ with ⟨_, hno⟩ | ⟨hndel, _⟩
  · exact hno e₂
  · exact absurd hdel hndel

/-- Every source arc `e₁` is substituted with at most one target arc in an edit path. -/
theorem IsEditPath.substEdge_unique_right (hlam : IsEditPath G₁ G₂ lam)
    {e₁ : G₁.digraph.arcSet} {e₂ e₂' : G₂.digraph.arcSet}
    (h₁ : EditOp.substEdge e₁ e₂ ∈ lam) (h₂ : EditOp.substEdge e₁ e₂' ∈ lam) : e₂ = e₂' := by
  rcases hlam.2.2.1 e₁ with ⟨_, hno⟩ | ⟨_, e, _, he⟩
  · exact absurd h₁ (hno e₂)
  · exact (he e₂ h₁).trans (he e₂' h₂).symm

/-- Every source arc `e₁` in an edit path is either deleted or substituted with some target arc. -/
theorem IsEditPath.delEdge_or_substEdge (hlam : IsEditPath G₁ G₂ lam)
    (e₁ : G₁.digraph.arcSet) :
    EditOp.delEdge e₁ ∈ lam ∨ ∃ e₂ : G₂.digraph.arcSet, EditOp.substEdge e₁ e₂ ∈ lam := by
  rcases hlam.2.2.1 e₁ with ⟨hdel, _⟩ | ⟨_, e₂, he₂, _⟩
  · exact Or.inl hdel
  · exact Or.inr ⟨e₂, he₂⟩

/-- Inserting a target arc `e₂` in an edit path excludes substituting any source arc with `e₂`. -/
theorem IsEditPath.insEdge_not_substEdge (hlam : IsEditPath G₁ G₂ lam)
    {e₂ : G₂.digraph.arcSet} (hins : EditOp.insEdge e₂ ∈ lam) (e₁ : G₁.digraph.arcSet) :
    EditOp.substEdge e₁ e₂ ∉ lam := by
  rcases hlam.2.2.2.1 e₂ with ⟨_, hno⟩ | ⟨hnins, _⟩
  · exact hno e₁
  · exact absurd hins hnins

/-- Every target arc `e₂` is substituted from at most one source arc in an edit path. -/
theorem IsEditPath.substEdge_unique_left (hlam : IsEditPath G₁ G₂ lam)
    {e₁ e₁' : G₁.digraph.arcSet} {e₂ : G₂.digraph.arcSet}
    (h₁ : EditOp.substEdge e₁ e₂ ∈ lam) (h₂ : EditOp.substEdge e₁' e₂ ∈ lam) : e₁ = e₁' := by
  rcases hlam.2.2.2.1 e₂ with ⟨_, hno⟩ | ⟨_, e, _, he⟩
  · exact absurd h₁ (hno e₁)
  · exact (he e₁ h₁).trans (he e₁' h₂).symm

/-- Every target arc `e₂` in an edit path is either inserted or substituted from some source arc.
-/
theorem IsEditPath.insEdge_or_substEdge (hlam : IsEditPath G₁ G₂ lam)
    (e₂ : G₂.digraph.arcSet) :
    EditOp.insEdge e₂ ∈ lam ∨ ∃ e₁ : G₁.digraph.arcSet, EditOp.substEdge e₁ e₂ ∈ lam := by
  rcases hlam.2.2.2.1 e₂ with ⟨hins, _⟩ | ⟨_, e₁, he₁, _⟩
  · exact Or.inl hins
  · exact Or.inr ⟨e₁, he₁⟩

/-- **Topological constraint**: substituting source arc `e₁` with target arc `e₂` in an edit path
requires both endpoint pairs `(e₁.1.1, e₂.1.1)` and `(e₁.1.2, e₂.1.2)` to be substituted. -/
theorem IsEditPath.topology (hlam : IsEditPath G₁ G₂ lam)
    {e₁ : G₁.digraph.arcSet} {e₂ : G₂.digraph.arcSet}
    (he : EditOp.substEdge e₁ e₂ ∈ lam) :
    EditOp.substVertex e₁.1.1 e₂.1.1 ∈ lam ∧ EditOp.substVertex e₁.1.2 e₂.1.2 ∈ lam :=
  hlam.2.2.2.2 e₁ e₂ he

/-- Deleting the tail vertex `e₁.1.1` of a source arc `e₁` implies deleting `e₁`. -/
theorem IsEditPath.delEdge_of_delVertex_left (hlam : IsEditPath G₁ G₂ lam)
    {e₁ : G₁.digraph.arcSet} (hdel : EditOp.delVertex e₁.1.1 ∈ lam) :
    EditOp.delEdge e₁ ∈ lam := by
  rcases hlam.delEdge_or_substEdge e₁ with h | ⟨e₂, he⟩
  · exact h
  · exact False.elim (hlam.delVertex_not_substVertex hdel e₂.1.1 (hlam.topology he).1)

/-- Deleting the head vertex `e₁.1.2` of a source arc `e₁` implies deleting `e₁`. -/
theorem IsEditPath.delEdge_of_delVertex_right (hlam : IsEditPath G₁ G₂ lam)
    {e₁ : G₁.digraph.arcSet} (hdel : EditOp.delVertex e₁.1.2 ∈ lam) :
    EditOp.delEdge e₁ ∈ lam := by
  rcases hlam.delEdge_or_substEdge e₁ with h | ⟨e₂, he⟩
  · exact h
  · exact False.elim (hlam.delVertex_not_substVertex hdel e₂.1.2 (hlam.topology he).2)

/-- Inserting a target arc `e₂` requires both endpoints `e₂.1.1` and `e₂.1.2` to be present in the
target graph, either via vertex insertion or via vertex substitution from `G₁`. -/
theorem IsEditPath.endpoints_present_of_insEdge (hlam : IsEditPath G₁ G₂ lam)
    {e₂ : G₂.digraph.arcSet} (hins : EditOp.insEdge e₂ ∈ lam) :
    (EditOp.insVertex e₂.1.1 ∈ lam ∨ ∃ u₁ : V₁, EditOp.substVertex u₁ e₂.1.1 ∈ lam) ∧
      (EditOp.insVertex e₂.1.2 ∈ lam ∨ ∃ u₂ : V₁, EditOp.substVertex u₂ e₂.1.2 ∈ lam) := by
  rcases hlam.insEdge_or_substEdge e₂ with _ | ⟨e₁, hsub⟩
  · exact ⟨hlam.insVertex_or_substVertex e₂.1.1, hlam.insVertex_or_substVertex e₂.1.2⟩
  · exact False.elim (hlam.insEdge_not_substEdge hins e₁ hsub)

/-- No target arc `e₂` receives multiple edge operations: it can never receive two distinct
substitutions, nor both an insertion and a substitution. -/
theorem IsEditPath.edge_unique_to_target (hlam : IsEditPath G₁ G₂ lam)
    (e₂ : G₂.digraph.arcSet) :
    (∀ e₁ e₁' : G₁.digraph.arcSet,
      EditOp.substEdge e₁ e₂ ∈ lam → EditOp.substEdge e₁' e₂ ∈ lam → e₁ = e₁') ∧
      (EditOp.insEdge e₂ ∈ lam → ∀ e₁ : G₁.digraph.arcSet, EditOp.substEdge e₁ e₂ ∉ lam) :=
  ⟨fun _ _ h₁ h₂ ↦ hlam.substEdge_unique_left h₁ h₂, fun hins e₁ ↦
    hlam.insEdge_not_substEdge hins e₁⟩

/-- Any complete edit path between graphs with at least one vertex in `V₁ ⊕ V₂` contains at least
one edit operation. -/
theorem IsEditPath.card_pos_of_nonempty (hlam : IsEditPath G₁ G₂ lam)
    (hne : Nonempty (V₁ ⊕ V₂)) : 0 < lam.card := by
  obtain ⟨x⟩ := hne
  have hmem : lam.Nonempty := by
    cases x with
    | inl u =>
      rcases hlam.delVertex_or_substVertex u with h | ⟨v, h⟩
      · exact ⟨.delVertex u, h⟩
      · exact ⟨.substVertex u v, h⟩
    | inr v =>
      rcases hlam.insVertex_or_substVertex v with h | ⟨u, h⟩
      · exact ⟨.insVertex v, h⟩
      · exact ⟨.substVertex u v, h⟩
  exact hmem.card_pos

end EditPath

section ApplyEditPath

variable {V₁ V₂ L_V L_E : Type*}

/-- Vertex type of the graph obtained by applying edit operations `lam` to `G₁`: surviving source
vertices `.inl u` that are substituted with some target vertex, together with inserted target
vertices `.inr v`. -/
@[expose] def EditedVertex (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (lam : Finset (EditOp G₁ G₂)) : Type _ :=
  {x : V₁ ⊕ V₂ // match x with
    | .inl u => ∃ v, EditOp.substVertex u v ∈ lam
    | .inr v => EditOp.insVertex v ∈ lam}

/-- Definitional unfolding of `EditedVertex`. -/
lemma editedVertex_def (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (lam : Finset (EditOp G₁ G₂)) :
    EditedVertex G₁ G₂ lam =
      {x : V₁ ⊕ V₂ // match x with
        | .inl u => ∃ v, EditOp.substVertex u v ∈ lam
        | .inr v => EditOp.insVertex v ∈ lam} :=
  rfl

/-- Canonical bijection between the edited vertex type `EditedVertex G₁ G₂ lam` and the target
vertex type `V₂`, induced by a complete edit path `hlam`. -/
@[expose] noncomputable def editedVertexEquiv (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) : EditedVertex G₁ G₂ lam ≃ V₂ := by
  classical
  let toFun : EditedVertex G₁ G₂ lam → V₂ := fun x ↦
    match x with
    | ⟨.inl _, hu⟩ => hu.choose
    | ⟨.inr v, _⟩ => v
  let invFun : V₂ → EditedVertex G₁ G₂ lam := fun v ↦
    if hv : EditOp.insVertex v ∈ lam then ⟨.inr v, hv⟩
    else
      have hex : ∃ u : V₁, EditOp.substVertex u v ∈ lam :=
        (hlam.insVertex_or_substVertex v).resolve_left hv
      ⟨.inl hex.choose, ⟨v, hex.choose_spec⟩⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    cases x with
    | inl u =>
      have hsub : EditOp.substVertex u hx.choose ∈ lam := hx.choose_spec
      have hnins : EditOp.insVertex hx.choose ∉ lam :=
        fun hins ↦ hlam.insVertex_not_substVertex hins u hsub
      have hto : toFun ⟨.inl u, hx⟩ = hx.choose := rfl
      have hinv : invFun hx.choose =
          ⟨.inl ((hlam.insVertex_or_substVertex hx.choose).resolve_left hnins).choose,
            ⟨hx.choose,
              ((hlam.insVertex_or_substVertex hx.choose).resolve_left hnins).choose_spec⟩⟩ := by
        apply Subtype.ext
        simp [invFun, hnins]
      rw [hto, hinv]
      apply Subtype.ext
      exact congrArg Sum.inl (hlam.substVertex_unique_left
        ((hlam.insVertex_or_substVertex hx.choose).resolve_left hnins).choose_spec hsub)
    | inr v =>
      have hto : toFun ⟨.inr v, hx⟩ = v := rfl
      have hinv : invFun v = ⟨.inr v, hx⟩ := by
        apply Subtype.ext
        simp [invFun, show EditOp.insVertex v ∈ lam from hx]
      rw [hto, hinv]
  · intro v
    by_cases hv : EditOp.insVertex v ∈ lam
    · have hinv : invFun v = ⟨.inr v, hv⟩ := by
        apply Subtype.ext
        simp [invFun, hv]
      rw [hinv]
    · have hex : ∃ u : V₁, EditOp.substVertex u v ∈ lam :=
        (hlam.insVertex_or_substVertex v).resolve_left hv
      have hinv : invFun v = ⟨.inl hex.choose, ⟨v, hex.choose_spec⟩⟩ := by
        apply Subtype.ext
        simp [invFun, hv]
      rw [hinv]
      exact hlam.substVertex_unique_right
        (⟨v, hex.choose_spec⟩ : ∃ v', EditOp.substVertex hex.choose v' ∈ lam).choose_spec
        hex.choose_spec

/-- Evaluation of `editedVertexEquiv` on a surviving source vertex `x` with `x.1 = .inl u` when
`substVertex u v ∈ lam`. -/
theorem editedVertexEquiv_apply_inl (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) {x : EditedVertex G₁ G₂ lam} {u : V₁} {v : V₂}
    (hx : x.1 = .inl u) (hsub : EditOp.substVertex u v ∈ lam) :
    editedVertexEquiv G₁ G₂ lam hlam x = v := by
  classical
  rcases x with ⟨x', hx'⟩
  dsimp only at hx
  subst hx
  exact hlam.substVertex_unique_right hx'.choose_spec hsub

/-- Evaluation of `editedVertexEquiv` on an inserted target vertex `⟨.inr v, hv⟩`. -/
@[simp]
theorem editedVertexEquiv_apply_inr (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) (v : V₂) (hv : EditOp.insVertex v ∈ lam) :
    editedVertexEquiv G₁ G₂ lam hlam ⟨.inr v, hv⟩ = v := by
  classical
  rfl

/-- Inverse of `editedVertexEquiv` on an inserted target vertex `v`. -/
theorem editedVertexEquiv_symm_apply_ins (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) {v : V₂} (hv : EditOp.insVertex v ∈ lam) :
    (editedVertexEquiv G₁ G₂ lam hlam).symm v = ⟨.inr v, hv⟩ := by
  apply (editedVertexEquiv G₁ G₂ lam hlam).injective
  simp

/-- Inverse of `editedVertexEquiv` on a substituted target vertex `v`. -/
theorem editedVertexEquiv_symm_apply_subst (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) {u : V₁} {v : V₂}
    (hsub : EditOp.substVertex u v ∈ lam) :
    (editedVertexEquiv G₁ G₂ lam hlam).symm v = ⟨.inl u, ⟨v, hsub⟩⟩ := by
  apply (editedVertexEquiv G₁ G₂ lam hlam).injective
  let x : EditedVertex G₁ G₂ lam := ⟨.inl u, ⟨v, hsub⟩⟩
  have hx : x.1 = .inl u := rfl
  rw [Equiv.apply_symm_apply]
  exact (editedVertexEquiv_apply_inl G₁ G₂ lam hlam hx hsub).symm

private theorem editedVertex_matches_apply {G₁ : AttributedGraph V₁ L_V L_E}
    {G₂ : AttributedGraph V₂ L_V L_E} {lam : Finset (EditOp G₁ G₂)}
    (hlam : IsEditPath G₁ G₂ lam) (x : EditedVertex G₁ G₂ lam) :
    (∃ u : V₁, x.1 = .inl u ∧
      EditOp.substVertex u (editedVertexEquiv G₁ G₂ lam hlam x) ∈ lam) ∨
      x.1 = .inr (editedVertexEquiv G₁ G₂ lam hlam x) := by
  rcases x with ⟨x', hx'⟩
  cases x' with
  | inl u =>
    obtain ⟨v, hv⟩ := hx'
    left
    let x0 : EditedVertex G₁ G₂ lam := ⟨.inl u, ⟨v, hv⟩⟩
    have hx0 : x0.1 = .inl u := rfl
    refine ⟨u, rfl, ?_⟩
    change EditOp.substVertex u (editedVertexEquiv G₁ G₂ lam hlam x0) ∈ lam
    rwa [editedVertexEquiv_apply_inl G₁ G₂ lam hlam hx0 hv]
  | inr v =>
    right
    simp

/-- Apply a complete edit path `lam` to `G₁` to construct the transformed attributed graph on
`EditedVertex G₁ G₂ lam`, whose directed arcs consist of substituted arcs `substEdge e₁ e₂ ∈ lam`
and inserted arcs `insEdge e₂ ∈ lam`, with vertex and edge labels inherited from the edit
operations targeting `G₂`. -/
@[expose] noncomputable def applyEditPath (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) :
    AttributedGraph (EditedVertex G₁ G₂ lam) L_V L_E := by
  classical
  let D : Digraph (EditedVertex G₁ G₂ lam) :=
    { Adj := fun x y ↦
        (∃ e₁ : G₁.digraph.arcSet, ∃ e₂ : G₂.digraph.arcSet,
          EditOp.substEdge e₁ e₂ ∈ lam ∧ x.1 = .inl e₁.1.1 ∧ y.1 = .inl e₁.1.2) ∨
        (∃ e₂ : G₂.digraph.arcSet, EditOp.insEdge e₂ ∈ lam ∧
          ((∃ u₁ : V₁, x.1 = .inl u₁ ∧ EditOp.substVertex u₁ e₂.1.1 ∈ lam) ∨
            x.1 = .inr e₂.1.1) ∧
          ((∃ u₂ : V₁, y.1 = .inl u₂ ∧ EditOp.substVertex u₂ e₂.1.2 ∈ lam) ∨
            y.1 = .inr e₂.1.2)) }
  let eLabel : D.arcSet → L_E := fun e ↦
    have hadj : D.Adj e.1.1 e.1.2 := Digraph.mem_arcSet_iff.mp e.2
    if h : ∃ e₁ : G₁.digraph.arcSet, ∃ e₂ : G₂.digraph.arcSet,
        EditOp.substEdge e₁ e₂ ∈ lam ∧ e.1.1.1 = .inl e₁.1.1 ∧ e.1.2.1 = .inl e₁.1.2
    then G₂.edgeLabel h.choose_spec.choose
    else G₂.edgeLabel (Or.resolve_left hadj h).choose
  exact
    { digraph := D
      vertexLabel := fun x ↦ G₂.vertexLabel (editedVertexEquiv G₁ G₂ lam hlam x)
      edgeLabel := eLabel }

/-- Adjacency characterization for the digraph obtained from `applyEditPath`. -/
theorem applyEditPath_digraph_adj (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) (x y : EditedVertex G₁ G₂ lam) :
    (applyEditPath G₁ G₂ lam hlam).digraph.Adj x y ↔
      (∃ e₁ : G₁.digraph.arcSet, ∃ e₂ : G₂.digraph.arcSet,
        EditOp.substEdge e₁ e₂ ∈ lam ∧ x.1 = .inl e₁.1.1 ∧ y.1 = .inl e₁.1.2) ∨
      (∃ e₂ : G₂.digraph.arcSet, EditOp.insEdge e₂ ∈ lam ∧
        ((∃ u₁ : V₁, x.1 = .inl u₁ ∧ EditOp.substVertex u₁ e₂.1.1 ∈ lam) ∨
          x.1 = .inr e₂.1.1) ∧
        ((∃ u₂ : V₁, y.1 = .inl u₂ ∧ EditOp.substVertex u₂ e₂.1.2 ∈ lam) ∨
          y.1 = .inr e₂.1.2)) := by
  classical
  rfl

private theorem editedVertex_eq_target_of_match {G₁ : AttributedGraph V₁ L_V L_E}
    {G₂ : AttributedGraph V₂ L_V L_E} {lam : Finset (EditOp G₁ G₂)}
    (hlam : IsEditPath G₁ G₂ lam) {x : EditedVertex G₁ G₂ lam} {v : V₂}
    (hm : (∃ u : V₁, x.1 = .inl u ∧ EditOp.substVertex u v ∈ lam) ∨ x.1 = .inr v) :
    editedVertexEquiv G₁ G₂ lam hlam x = v := by
  rcases hm with ⟨u, hx, hsub⟩ | hxr
  · exact editedVertexEquiv_apply_inl G₁ G₂ lam hlam hx hsub
  · have hx' : x = ⟨.inr v, hxr ▸ x.2⟩ := Subtype.ext hxr
    rw [hx']
    simp

private theorem editedVertex_eq_inl_of_subst {G₁ : AttributedGraph V₁ L_V L_E}
    {G₂ : AttributedGraph V₂ L_V L_E} {lam : Finset (EditOp G₁ G₂)}
    (hlam : IsEditPath G₁ G₂ lam) {x : EditedVertex G₁ G₂ lam} {u : V₁}
    (hsub : EditOp.substVertex u (editedVertexEquiv G₁ G₂ lam hlam x) ∈ lam) :
    x.1 = .inl u := by
  rcases x with ⟨x', hx'⟩
  cases x' with
  | inl u' =>
    obtain ⟨v, hv⟩ := hx'
    have heqv : editedVertexEquiv G₁ G₂ lam hlam ⟨.inl u', ⟨v, hv⟩⟩ = v :=
      editedVertexEquiv_apply_inl G₁ G₂ lam hlam rfl hv
    rw [heqv] at hsub
    exact congrArg Sum.inl (hlam.substVertex_unique_left hv hsub)
  | inr v =>
    have heqv : editedVertexEquiv G₁ G₂ lam hlam ⟨.inr v, hx'⟩ = v :=
      editedVertexEquiv_apply_inr G₁ G₂ lam hlam v hx'
    rw [heqv] at hsub
    exact False.elim (hlam.insVertex_not_substVertex hx' u hsub)

/-- Digraph isomorphism between `(applyEditPath G₁ G₂ lam hlam).digraph` and `G₂.digraph`, whose
underlying vertex equivalence is `editedVertexEquiv G₁ G₂ lam hlam`. -/
@[expose] noncomputable def applyEditPathDigraphIso (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) :
    (applyEditPath G₁ G₂ lam hlam).digraph.Iso G₂.digraph where
  toEquiv := editedVertexEquiv G₁ G₂ lam hlam
  map_rel_iff' := by
    intro x y
    rw [applyEditPath_digraph_adj]
    constructor
    · intro hadj
      let e₂ : G₂.digraph.arcSet :=
        ⟨(editedVertexEquiv G₁ G₂ lam hlam x, editedVertexEquiv G₁ G₂ lam hlam y),
          Digraph.mem_arcSet_iff.mpr hadj⟩
      rcases hlam.insEdge_or_substEdge e₂ with hins | ⟨e₁, hsub⟩
      · right
        exact ⟨e₂, hins, editedVertex_matches_apply hlam x,
          editedVertex_matches_apply hlam y⟩
      · left
        obtain ⟨h1, h2⟩ := hlam.topology hsub
        exact ⟨e₁, e₂, hsub,
          editedVertex_eq_inl_of_subst hlam h1,
          editedVertex_eq_inl_of_subst hlam h2⟩
    · rintro (⟨e₁, e₂, hsub, hx, hy⟩ | ⟨e₂, _, hmx, hmy⟩)
      · obtain ⟨h1, h2⟩ := hlam.topology hsub
        rw [editedVertexEquiv_apply_inl G₁ G₂ lam hlam hx h1,
          editedVertexEquiv_apply_inl G₁ G₂ lam hlam hy h2]
        exact Digraph.mem_arcSet_iff.mp e₂.2
      · rw [editedVertex_eq_target_of_match hlam hmx,
          editedVertex_eq_target_of_match hlam hmy]
        exact Digraph.mem_arcSet_iff.mp e₂.2

@[simp]
theorem applyEditPathDigraphIso_apply (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) (x : EditedVertex G₁ G₂ lam) :
    applyEditPathDigraphIso G₁ G₂ lam hlam x = editedVertexEquiv G₁ G₂ lam hlam x :=
  rfl

/-- Vertex labels of `applyEditPath G₁ G₂ lam hlam` match `G₂.vertexLabel` under
`editedVertexEquiv G₁ G₂ lam hlam`. -/
theorem applyEditPath_vertexLabel_eq (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam) (x : EditedVertex G₁ G₂ lam) :
    (applyEditPath G₁ G₂ lam hlam).vertexLabel x =
      G₂.vertexLabel (editedVertexEquiv G₁ G₂ lam hlam x) := by
  classical
  rfl

/-- Edge labels of `applyEditPath G₁ G₂ lam hlam` match `G₂.edgeLabel` under
`editedVertexEquiv G₁ G₂ lam hlam`. -/
theorem applyEditPath_edgeLabel_eq (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (lam : Finset (EditOp G₁ G₂))
    (hlam : IsEditPath G₁ G₂ lam)
    (e : (applyEditPath G₁ G₂ lam hlam).digraph.arcSet)
    (e₂ : G₂.digraph.arcSet)
    (he : e₂.1 = (editedVertexEquiv G₁ G₂ lam hlam e.1.1,
      editedVertexEquiv G₁ G₂ lam hlam e.1.2)) :
    (applyEditPath G₁ G₂ lam hlam).edgeLabel e = G₂.edgeLabel e₂ := by
  classical
  dsimp only [applyEditPath]
  split_ifs with h
  · obtain ⟨hsub, hx, hy⟩ := h.choose_spec.choose_spec
    obtain ⟨h1, h2⟩ := hlam.topology hsub
    have hfst : (h.choose_spec.choose : G₂.digraph.arcSet).1.1 =
        editedVertexEquiv G₁ G₂ lam hlam e.1.1 :=
      (editedVertexEquiv_apply_inl G₁ G₂ lam hlam hx h1).symm
    have hsnd : (h.choose_spec.choose : G₂.digraph.arcSet).1.2 =
        editedVertexEquiv G₁ G₂ lam hlam e.1.2 :=
      (editedVertexEquiv_apply_inl G₁ G₂ lam hlam hy h2).symm
    have heq : h.choose_spec.choose = e₂ :=
      Subtype.ext (Prod.ext (hfst.trans (congrArg Prod.fst he).symm)
        (hsnd.trans (congrArg Prod.snd he).symm))
    rw [heq]
  · have hadj := (applyEditPath_digraph_adj G₁ G₂ lam hlam e.1.1 e.1.2).mp
      (Digraph.mem_arcSet_iff.mp e.2)
    obtain ⟨_, hmx, hmy⟩ := (Or.resolve_left hadj h).choose_spec
    have hfst : ((Or.resolve_left hadj h).choose : G₂.digraph.arcSet).1.1 =
        editedVertexEquiv G₁ G₂ lam hlam e.1.1 :=
      (editedVertex_eq_target_of_match hlam hmx).symm
    have hsnd : ((Or.resolve_left hadj h).choose : G₂.digraph.arcSet).1.2 =
        editedVertexEquiv G₁ G₂ lam hlam e.1.2 :=
      (editedVertex_eq_target_of_match hlam hmy).symm
    have heq : (Or.resolve_left hadj h).choose = e₂ :=
      Subtype.ext (Prod.ext (hfst.trans (congrArg Prod.fst he).symm)
        (hsnd.trans (congrArg Prod.snd he).symm))
    rw [heq]

end ApplyEditPath

end AttributedGraph

end Papers.arxiv_2104_06186
