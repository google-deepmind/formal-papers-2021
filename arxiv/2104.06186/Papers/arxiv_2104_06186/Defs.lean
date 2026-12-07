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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Attributed Graphs, Edit Costs, Similarities, and Assignment Formulations

Foundational definitions, cost/similarity bridges, and assignment data structures for the
unification of Graph Matching (GM) and Graph Edit Distance (GED) (`arXiv:2104.06186v2`).

## Main declarations

All declarations live in `Papers.arxiv_2104_06186`:

- **Attributed graphs and finite arcs**: `Papers.arxiv_2104_06186.AttributedGraph`,
  `Papers.arxiv_2104_06186.AttributedGraph.ext`,
  `Papers.arxiv_2104_06186.AttributedGraph.ext_of_digraph`,
  `Papers.arxiv_2104_06186.AttributedGraph.arcFinset`,
  `Papers.arxiv_2104_06186.AttributedGraph.mem_arcFinset`,
  `Papers.arxiv_2104_06186.AttributedGraph.arcFinset_eq_univ`,
  `Papers.arxiv_2104_06186.AttributedGraph.card_arcFinset`,
  `Papers.arxiv_2104_06186.AttributedGraph.sum_arcFinset_eq_sum_univ`.
- **Similarities and edit operations/costs**:
  `Papers.arxiv_2104_06186.AttributedGraph.GraphSimilarity`,
  `Papers.arxiv_2104_06186.AttributedGraph.GraphSimilarity.ofLabel`,
  `Papers.arxiv_2104_06186.AttributedGraph.GraphSimilarity.IsEdgeNonneg`,
  `Papers.arxiv_2104_06186.AttributedGraph.EditOp`,
  `Papers.arxiv_2104_06186.AttributedGraph.EditCost`,
  `Papers.arxiv_2104_06186.AttributedGraph.EditCost.ofLabel`,
  `Papers.arxiv_2104_06186.AttributedGraph.EditCost.eval`,
  `Papers.arxiv_2104_06186.AttributedGraph.EditCost.IsNonneg`,
  `Papers.arxiv_2104_06186.AttributedGraph.EditCost.IsEdgeSubadditive`,
  `Papers.arxiv_2104_06186.AttributedGraph.EditCost.IsStrictEdgeSubadditive`.
- **Cost-similarity bridges**:
  `Papers.arxiv_2104_06186.AttributedGraph.inducedSimilarity`,
  `Papers.arxiv_2104_06186.AttributedGraph.isEdgeNonneg_inducedSimilarity_iff`,
  `Papers.arxiv_2104_06186.AttributedGraph.vertexShift`,
  `Papers.arxiv_2104_06186.AttributedGraph.edgeShift`,
  `Papers.arxiv_2104_06186.AttributedGraph.EditCost.ofSimilarity`,
  `Papers.arxiv_2104_06186.AttributedGraph.isNonneg_ofSimilarity`,
  `Papers.arxiv_2104_06186.AttributedGraph.inducedSimilarity_ofSimilarity`,
  `Papers.arxiv_2104_06186.AttributedGraph.isEdgeSubadditive_ofSimilarity_iff`.
- **Assignment formulations**: `Papers.arxiv_2104_06186.AttributedGraph.F1Assignment`,
  `Papers.arxiv_2104_06186.AttributedGraph.F2Assignment`,
  `Papers.arxiv_2104_06186.AttributedGraph.F1Assignment.toF2Assignment`.

## Source correspondence

- `elsarticle-template-1-num.tex`:
  - Section 2 (`G = (V, E, \mu, \zeta)`): `AttributedGraph`.
  - Section 2.1 (Eq. `(2)`): `GraphSimilarity`.
  - Section 2.2 (Definition 1, Problem 1, Definition 2, Definition 3, Definition 4):
    `EditOp`, `EditCost`.
  - Section 4 (Eqs. `(4)`–`(8)`, Model 2 `F2`): `F1Assignment`, `F2Assignment`,
    `F1Assignment.toF2Assignment`.
  - Section 5 (Proposition 1): `inducedSimilarity`,
    `isEdgeNonneg_inducedSimilarity_iff`, `vertexShift`, `edgeShift`, `EditCost.ofSimilarity`,
    `isNonneg_ofSimilarity`, `inducedSimilarity_ofSimilarity`,
    `isEdgeSubadditive_ofSimilarity_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06186

open Finset

/-! ### Attributed graphs and finite arc sets -/

/-- A directed attributed graph `G = (V, E, μ, ζ)` consisting of a digraph `digraph` on vertex
type `V`, a vertex labeling `vertexLabel : V → L_V`, and a directed-arc labeling
`edgeLabel : digraph.arcSet → L_E`. -/
structure AttributedGraph (V L_V L_E : Type*) where
  /-- Underlying directed graph `(V, E)`. -/
  digraph : Digraph V
  /-- Vertex labeling function `μ : V → L_V`. -/
  vertexLabel : V → L_V
  /-- Directed-arc labeling function `ζ : E → L_E`. -/
  edgeLabel : digraph.arcSet → L_E

namespace AttributedGraph

section AttributedGraphAPI

variable {V L_V L_E : Type*}

/-- Extensionality for `AttributedGraph` using `HEq` on the dependent `edgeLabel` field. -/
@[ext]
theorem ext {G₁ G₂ : AttributedGraph V L_V L_E}
    (hd : G₁.digraph = G₂.digraph)
    (hv : G₁.vertexLabel = G₂.vertexLabel)
    (he : HEq G₁.edgeLabel G₂.edgeLabel) : G₁ = G₂ := by
  cases G₁; cases G₂; cases hd; cases hv; cases he; rfl

/-- Extensionality for `AttributedGraph` avoiding `HEq` by matching arc pairs `(u, v)`. -/
theorem ext_of_digraph {G₁ G₂ : AttributedGraph V L_V L_E}
    (hd : G₁.digraph = G₂.digraph)
    (hv : ∀ v, G₁.vertexLabel v = G₂.vertexLabel v)
    (he : ∀ (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet),
      e₁.1 = e₂.1 → G₁.edgeLabel e₁ = G₂.edgeLabel e₂) : G₁ = G₂ := by
  cases G₁ with | mk d₁ v₁ e₁ =>
  cases G₂ with | mk d₂ v₂ e₂ =>
  dsimp at hd hv he
  subst hd
  have hv' : v₁ = v₂ := funext hv
  have he' : e₁ = e₂ := funext fun e ↦ he e e rfl
  subst hv' he'
  rfl

/-- Canonical `Finset` of all directed arcs of `G` when `V` is finite. -/
@[expose] noncomputable def arcFinset [Fintype V] (G : AttributedGraph V L_V L_E) :
    Finset G.digraph.arcSet := by
  classical exact @Finset.univ _ (Fintype.ofFinite G.digraph.arcSet)

/-- Definitional unfolding of `AttributedGraph.arcFinset`. -/
lemma arcFinset_def [Fintype V] (G : AttributedGraph V L_V L_E) :
    G.arcFinset = @Finset.univ _ (Fintype.ofFinite G.digraph.arcSet) := rfl

/-- Every directed arc of `G` belongs to `G.arcFinset`. -/
@[simp, grind ←]
theorem mem_arcFinset [Fintype V] (G : AttributedGraph V L_V L_E)
    (e : G.digraph.arcSet) : e ∈ G.arcFinset := by
  rw [arcFinset_def]
  exact @Finset.mem_univ _ (Fintype.ofFinite G.digraph.arcSet) e

/-- `G.arcFinset` equals `Finset.univ` whenever `G.digraph.arcSet` carries a `Fintype` instance.
-/
theorem arcFinset_eq_univ [Fintype V] (G : AttributedGraph V L_V L_E)
    [Fintype G.digraph.arcSet] : G.arcFinset = Finset.univ := by
  ext e; simp [mem_arcFinset G]

/-- The cardinality of `G.arcFinset` equals `G.digraph.arcCount`. -/
theorem card_arcFinset [Fintype V] (G : AttributedGraph V L_V L_E) :
    G.arcFinset.card = G.digraph.arcCount := by
  rw [arcFinset_def, @Finset.card_univ _ (Fintype.ofFinite G.digraph.arcSet),
    Digraph.arcCount_def, ← Nat.card_coe_set_eq,
    @Nat.card_eq_fintype_card _ (Fintype.ofFinite G.digraph.arcSet)]

/-- Summing over `G.arcFinset` equals summing over `univ : Finset G.digraph.arcSet`. -/
theorem sum_arcFinset_eq_sum_univ [Fintype V] (G : AttributedGraph V L_V L_E)
    [Fintype G.digraph.arcSet] {M : Type*} [AddCommMonoid M]
    (f : G.digraph.arcSet → M) :
    ∑ e ∈ G.arcFinset, f e = ∑ e, f e := by
  rw [arcFinset_eq_univ G]

end AttributedGraphAPI

/-! ### Graph similarities, edit operations, and edit costs -/

/-- First-order (vertex) and second-order (directed-arc) similarity functions between two
attributed graphs `G₁` and `G₂`. -/
@[ext]
structure GraphSimilarity {V₁ V₂ L_V L_E : Type*}
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) where
  /-- First-order similarity `s(u_i → v_k)` on vertex pairs. -/
  vertexSim : V₁ → V₂ → ℝ
  /-- Second-order similarity `s(e_{ij} → e_{kl})` on directed-arc pairs. -/
  edgeSim : G₁.digraph.arcSet → G₂.digraph.arcSet → ℝ

namespace GraphSimilarity

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Construct a `GraphSimilarity` solely from vertex-label and edge-label similarity functions. -/
@[expose] def ofLabel (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (vertexLabelSim : L_V → L_V → ℝ) (edgeLabelSim : L_E → L_E → ℝ) :
    GraphSimilarity G₁ G₂ where
  vertexSim i k := vertexLabelSim (G₁.vertexLabel i) (G₂.vertexLabel k)
  edgeSim e₁ e₂ := edgeLabelSim (G₁.edgeLabel e₁) (G₂.edgeLabel e₂)

/-- Definitional unfolding of `GraphSimilarity.ofLabel`. -/
lemma ofLabel_def (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (vertexLabelSim : L_V → L_V → ℝ) (edgeLabelSim : L_E → L_E → ℝ) :
    ofLabel G₁ G₂ vertexLabelSim edgeLabelSim =
      ⟨fun i k ↦ vertexLabelSim (G₁.vertexLabel i) (G₂.vertexLabel k),
       fun e₁ e₂ ↦ edgeLabelSim (G₁.edgeLabel e₁) (G₂.edgeLabel e₂)⟩ := rfl

@[simp, grind =]
theorem ofLabel_vertexSim (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (vertexLabelSim : L_V → L_V → ℝ)
    (edgeLabelSim : L_E → L_E → ℝ) (i : V₁) (k : V₂) :
    (ofLabel G₁ G₂ vertexLabelSim edgeLabelSim).vertexSim i k =
      vertexLabelSim (G₁.vertexLabel i) (G₂.vertexLabel k) := rfl

@[simp, grind =]
theorem ofLabel_edgeSim (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (vertexLabelSim : L_V → L_V → ℝ)
    (edgeLabelSim : L_E → L_E → ℝ) (e₁ : G₁.digraph.arcSet)
    (e₂ : G₂.digraph.arcSet) :
    (ofLabel G₁ G₂ vertexLabelSim edgeLabelSim).edgeSim e₁ e₂ =
      edgeLabelSim (G₁.edgeLabel e₁) (G₂.edgeLabel e₂) := rfl

/-- Predicate stating that all second-order (edge) similarity values are nonnegative. -/
@[expose] def IsEdgeNonneg (s : GraphSimilarity G₁ G₂) : Prop :=
  ∀ e₁ e₂, 0 ≤ s.edgeSim e₁ e₂

/-- Definitional unfolding of `GraphSimilarity.IsEdgeNonneg`. -/
lemma isEdgeNonneg_def (s : GraphSimilarity G₁ G₂) :
    s.IsEdgeNonneg = (∀ e₁ e₂, 0 ≤ s.edgeSim e₁ e₂) := rfl

@[grind =]
theorem isEdgeNonneg_iff (s : GraphSimilarity G₁ G₂) :
    s.IsEdgeNonneg ↔ ∀ e₁ e₂, 0 ≤ s.edgeSim e₁ e₂ := by
  rw [isEdgeNonneg_def s]

end GraphSimilarity

/-- Elementary graph edit operations transforming an attributed graph `G₁` into `G₂`:
vertex/edge substitution, deletion, and insertion. -/
inductive EditOp {V₁ V₂ L_V L_E : Type*}
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) where
  /-- Substitute vertex `u : V₁` with `v : V₂`. -/
  | substVertex (u : V₁) (v : V₂)
  /-- Delete vertex `u : V₁`. -/
  | delVertex (u : V₁)
  /-- Insert vertex `v : V₂`. -/
  | insVertex (v : V₂)
  /-- Substitute directed arc `e₁` of `G₁` with directed arc `e₂` of `G₂`. -/
  | substEdge (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet)
  /-- Delete directed arc `e₁` of `G₁`. -/
  | delEdge (e₁ : G₁.digraph.arcSet)
  /-- Insert directed arc `e₂` of `G₂`. -/
  | insEdge (e₂ : G₂.digraph.arcSet)

/-- When `V₁` and `V₂` are finite, the type of elementary edit operations `EditOp G₁ G₂` is finite.
-/
scoped instance instFiniteEditOp {V₁ V₂ L_V L_E : Type*} [Finite V₁] [Finite V₂]
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) :
    Finite (EditOp G₁ G₂) := by
  let enc : EditOp G₁ G₂ →
      (V₁ × V₂) ⊕ V₁ ⊕ V₂ ⊕ (G₁.digraph.arcSet × G₂.digraph.arcSet) ⊕
        G₁.digraph.arcSet ⊕ G₂.digraph.arcSet
    | .substVertex u v => Sum.inl (u, v)
    | .delVertex u => Sum.inr (Sum.inl u)
    | .insVertex v => Sum.inr (Sum.inr (Sum.inl v))
    | .substEdge e₁ e₂ => Sum.inr (Sum.inr (Sum.inr (Sum.inl (e₁, e₂))))
    | .delEdge e₁ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e₁))))
    | .insEdge e₂ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr e₂))))
  refine Finite.of_injective enc fun a b hab ↦ ?_
  cases a <;> cases b <;> simp_all [enc]

/-- Edit cost function assigning real costs to vertex and edge substitutions, deletions, and
insertions between `G₁` and `G₂`. -/
@[ext]
structure EditCost {V₁ V₂ L_V L_E : Type*}
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) where
  /-- Vertex substitution cost `c(u_i → v_k)`. -/
  vertexSubst : V₁ → V₂ → ℝ
  /-- Vertex deletion cost `c(u_i → ε)`. -/
  vertexDel : V₁ → ℝ
  /-- Vertex insertion cost `c(ε → v_k)`. -/
  vertexIns : V₂ → ℝ
  /-- Edge substitution cost `c(e_{ij} → e_{kl})`. -/
  edgeSubst : G₁.digraph.arcSet → G₂.digraph.arcSet → ℝ
  /-- Edge deletion cost `c(e_{ij} → ε)`. -/
  edgeDel : G₁.digraph.arcSet → ℝ
  /-- Edge insertion cost `c(ε → e_{kl})`. -/
  edgeIns : G₂.digraph.arcSet → ℝ

namespace EditCost

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Construct an `EditCost` purely from label-level cost functions on `L_V` and `L_E`. -/
@[expose] def ofLabel (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (cVS : L_V → L_V → ℝ) (cVD cVI : L_V → ℝ)
    (cES : L_E → L_E → ℝ) (cED cEI : L_E → ℝ) : EditCost G₁ G₂ where
  vertexSubst i k := cVS (G₁.vertexLabel i) (G₂.vertexLabel k)
  vertexDel i := cVD (G₁.vertexLabel i)
  vertexIns k := cVI (G₂.vertexLabel k)
  edgeSubst e₁ e₂ := cES (G₁.edgeLabel e₁) (G₂.edgeLabel e₂)
  edgeDel e₁ := cED (G₁.edgeLabel e₁)
  edgeIns e₂ := cEI (G₂.edgeLabel e₂)

/-- Definitional unfolding of `EditCost.ofLabel`. -/
lemma ofLabel_def (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (cVS : L_V → L_V → ℝ) (cVD cVI : L_V → ℝ)
    (cES : L_E → L_E → ℝ) (cED cEI : L_E → ℝ) :
    ofLabel G₁ G₂ cVS cVD cVI cES cED cEI =
      ⟨fun i k ↦ cVS (G₁.vertexLabel i) (G₂.vertexLabel k),
       fun i ↦ cVD (G₁.vertexLabel i),
       fun k ↦ cVI (G₂.vertexLabel k),
       fun e₁ e₂ ↦ cES (G₁.edgeLabel e₁) (G₂.edgeLabel e₂),
       fun e₁ ↦ cED (G₁.edgeLabel e₁),
       fun e₂ ↦ cEI (G₂.edgeLabel e₂)⟩ := rfl

@[simp, grind =]
theorem ofLabel_vertexSubst (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (cVS : L_V → L_V → ℝ) (cVD cVI : L_V → ℝ)
    (cES : L_E → L_E → ℝ) (cED cEI : L_E → ℝ) (i : V₁) (k : V₂) :
    (ofLabel G₁ G₂ cVS cVD cVI cES cED cEI).vertexSubst i k =
      cVS (G₁.vertexLabel i) (G₂.vertexLabel k) := rfl

@[simp, grind =]
theorem ofLabel_vertexDel (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (cVS : L_V → L_V → ℝ) (cVD cVI : L_V → ℝ)
    (cES : L_E → L_E → ℝ) (cED cEI : L_E → ℝ) (i : V₁) :
    (ofLabel G₁ G₂ cVS cVD cVI cES cED cEI).vertexDel i = cVD (G₁.vertexLabel i) := rfl

@[simp, grind =]
theorem ofLabel_vertexIns (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (cVS : L_V → L_V → ℝ) (cVD cVI : L_V → ℝ)
    (cES : L_E → L_E → ℝ) (cED cEI : L_E → ℝ) (k : V₂) :
    (ofLabel G₁ G₂ cVS cVD cVI cES cED cEI).vertexIns k = cVI (G₂.vertexLabel k) := rfl

@[simp, grind =]
theorem ofLabel_edgeSubst (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (cVS : L_V → L_V → ℝ) (cVD cVI : L_V → ℝ)
    (cES : L_E → L_E → ℝ) (cED cEI : L_E → ℝ)
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    (ofLabel G₁ G₂ cVS cVD cVI cES cED cEI).edgeSubst e₁ e₂ =
      cES (G₁.edgeLabel e₁) (G₂.edgeLabel e₂) := rfl

@[simp, grind =]
theorem ofLabel_edgeDel (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (cVS : L_V → L_V → ℝ) (cVD cVI : L_V → ℝ)
    (cES : L_E → L_E → ℝ) (cED cEI : L_E → ℝ) (e₁ : G₁.digraph.arcSet) :
    (ofLabel G₁ G₂ cVS cVD cVI cES cED cEI).edgeDel e₁ = cED (G₁.edgeLabel e₁) := rfl

@[simp, grind =]
theorem ofLabel_edgeIns (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (cVS : L_V → L_V → ℝ) (cVD cVI : L_V → ℝ)
    (cES : L_E → L_E → ℝ) (cED cEI : L_E → ℝ) (e₂ : G₂.digraph.arcSet) :
    (ofLabel G₁ G₂ cVS cVD cVI cES cED cEI).edgeIns e₂ = cEI (G₂.edgeLabel e₂) := rfl

/-- Evaluate an `EditCost` on an elementary edit operation `EditOp G₁ G₂`. -/
@[expose] def eval (c : EditCost G₁ G₂) : EditOp G₁ G₂ → ℝ
  | .substVertex u v => c.vertexSubst u v
  | .delVertex u => c.vertexDel u
  | .insVertex v => c.vertexIns v
  | .substEdge e₁ e₂ => c.edgeSubst e₁ e₂
  | .delEdge e₁ => c.edgeDel e₁
  | .insEdge e₂ => c.edgeIns e₂

/-- Definitional unfolding of `EditCost.eval`. -/
lemma eval_def (c : EditCost G₁ G₂) (o : EditOp G₁ G₂) :
    c.eval o = match o with
      | .substVertex u v => c.vertexSubst u v
      | .delVertex u => c.vertexDel u
      | .insVertex v => c.vertexIns v
      | .substEdge e₁ e₂ => c.edgeSubst e₁ e₂
      | .delEdge e₁ => c.edgeDel e₁
      | .insEdge e₂ => c.edgeIns e₂ := by
  rcases c with ⟨_, _, _, _, _, _⟩
  cases o <;> rfl

@[simp, grind =]
theorem eval_substVertex (c : EditCost G₁ G₂) (u : V₁) (v : V₂) :
    c.eval (.substVertex u v) = c.vertexSubst u v := rfl

@[simp, grind =]
theorem eval_delVertex (c : EditCost G₁ G₂) (u : V₁) :
    c.eval (.delVertex u) = c.vertexDel u := rfl

@[simp, grind =]
theorem eval_insVertex (c : EditCost G₁ G₂) (v : V₂) :
    c.eval (.insVertex v) = c.vertexIns v := rfl

@[simp, grind =]
theorem eval_substEdge (c : EditCost G₁ G₂)
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    c.eval (.substEdge e₁ e₂) = c.edgeSubst e₁ e₂ := rfl

@[simp, grind =]
theorem eval_delEdge (c : EditCost G₁ G₂) (e₁ : G₁.digraph.arcSet) :
    c.eval (.delEdge e₁) = c.edgeDel e₁ := rfl

@[simp, grind =]
theorem eval_insEdge (c : EditCost G₁ G₂) (e₂ : G₂.digraph.arcSet) :
    c.eval (.insEdge e₂) = c.edgeIns e₂ := rfl

/-- Predicate stating that all six components of an `EditCost` are nonnegative. -/
@[expose] def IsNonneg (c : EditCost G₁ G₂) : Prop :=
  (∀ u v, 0 ≤ c.vertexSubst u v) ∧
  (∀ u, 0 ≤ c.vertexDel u) ∧
  (∀ v, 0 ≤ c.vertexIns v) ∧
  (∀ e₁ e₂, 0 ≤ c.edgeSubst e₁ e₂) ∧
  (∀ e₁, 0 ≤ c.edgeDel e₁) ∧
  (∀ e₂, 0 ≤ c.edgeIns e₂)

/-- Definitional unfolding of `EditCost.IsNonneg`. -/
lemma isNonneg_def (c : EditCost G₁ G₂) :
    c.IsNonneg =
      ((∀ u v, 0 ≤ c.vertexSubst u v) ∧
       (∀ u, 0 ≤ c.vertexDel u) ∧
       (∀ v, 0 ≤ c.vertexIns v) ∧
       (∀ e₁ e₂, 0 ≤ c.edgeSubst e₁ e₂) ∧
       (∀ e₁, 0 ≤ c.edgeDel e₁) ∧
       (∀ e₂, 0 ≤ c.edgeIns e₂)) := rfl

/-- Componentwise characterization of `EditCost.IsNonneg`. -/
theorem isNonneg_iff (c : EditCost G₁ G₂) :
    c.IsNonneg ↔
      (∀ u v, 0 ≤ c.vertexSubst u v) ∧
      (∀ u, 0 ≤ c.vertexDel u) ∧
      (∀ v, 0 ≤ c.vertexIns v) ∧
      (∀ e₁ e₂, 0 ≤ c.edgeSubst e₁ e₂) ∧
      (∀ e₁, 0 ≤ c.edgeDel e₁) ∧
      (∀ e₂, 0 ≤ c.edgeIns e₂) := by
  rw [isNonneg_def c]

/-- A nonnegative `EditCost` evaluates nonnegatively on every `EditOp`. -/
theorem IsNonneg.eval_nonneg {c : EditCost G₁ G₂} (hc : c.IsNonneg)
    (o : EditOp G₁ G₂) : 0 ≤ c.eval o := by
  rcases hc with ⟨hvs, hvd, hvi, hes, hed, hei⟩
  cases o with
  | substVertex u v => exact hvs u v
  | delVertex u => exact hvd u
  | insVertex v => exact hvi v
  | substEdge e₁ e₂ => exact hes e₁ e₂
  | delEdge e₁ => exact hed e₁
  | insEdge e₂ => exact hei e₂

/-- Edge subadditivity of an edit cost function: substituting `e₁` by `e₂` costs at most deleting
`e₁` plus inserting `e₂`. -/
@[expose] def IsEdgeSubadditive (c : EditCost G₁ G₂) : Prop :=
  ∀ e₁ e₂, c.edgeSubst e₁ e₂ ≤ c.edgeDel e₁ + c.edgeIns e₂

/-- Definitional unfolding of `EditCost.IsEdgeSubadditive`. -/
lemma isEdgeSubadditive_def (c : EditCost G₁ G₂) :
    c.IsEdgeSubadditive = (∀ e₁ e₂, c.edgeSubst e₁ e₂ ≤ c.edgeDel e₁ + c.edgeIns e₂) := rfl

@[grind =]
theorem isEdgeSubadditive_iff (c : EditCost G₁ G₂) :
    c.IsEdgeSubadditive ↔ ∀ e₁ e₂, c.edgeSubst e₁ e₂ ≤ c.edgeDel e₁ + c.edgeIns e₂ := by
  rw [isEdgeSubadditive_def c]

/-- Strict edge subadditivity of an edit cost function: substituting `e₁` by `e₂` costs strictly
less than deleting `e₁` plus inserting `e₂`. -/
@[expose] def IsStrictEdgeSubadditive (c : EditCost G₁ G₂) : Prop :=
  ∀ e₁ e₂, c.edgeSubst e₁ e₂ < c.edgeDel e₁ + c.edgeIns e₂

/-- Definitional unfolding of `EditCost.IsStrictEdgeSubadditive`. -/
lemma isStrictEdgeSubadditive_def (c : EditCost G₁ G₂) :
    c.IsStrictEdgeSubadditive =
      (∀ e₁ e₂, c.edgeSubst e₁ e₂ < c.edgeDel e₁ + c.edgeIns e₂) := rfl

@[grind =]
theorem isStrictEdgeSubadditive_iff (c : EditCost G₁ G₂) :
    c.IsStrictEdgeSubadditive ↔
      ∀ e₁ e₂, c.edgeSubst e₁ e₂ < c.edgeDel e₁ + c.edgeIns e₂ := by
  rw [isStrictEdgeSubadditive_def c]

/-- Strict edge subadditivity implies weak edge subadditivity. -/
theorem IsStrictEdgeSubadditive.isEdgeSubadditive {c : EditCost G₁ G₂}
    (hc : c.IsStrictEdgeSubadditive) : c.IsEdgeSubadditive :=
  fun e₁ e₂ ↦ (hc e₁ e₂).le

end EditCost

/-! ### Cost-similarity bridges -/

section CostSimilarityBridge

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Similarity function `s'` induced by an edit cost `c`, defined by
`s'(u_i → v_k) = -(c(u_i → v_k) - c(u_i → ε) - c(ε → v_k))` and
`s'(e_{ij} → e_{kl}) = -(c(e_{ij} → e_{kl}) - c(e_{ij} → ε) - c(ε → e_{kl}))`. -/
@[expose] def inducedSimilarity (c : EditCost G₁ G₂) : GraphSimilarity G₁ G₂ where
  vertexSim i k := -(c.vertexSubst i k - c.vertexDel i - c.vertexIns k)
  edgeSim e₁ e₂ := -(c.edgeSubst e₁ e₂ - c.edgeDel e₁ - c.edgeIns e₂)

/-- Definitional unfolding of `inducedSimilarity`. -/
lemma inducedSimilarity_def (c : EditCost G₁ G₂) :
    inducedSimilarity c =
      ⟨fun i k ↦ -(c.vertexSubst i k - c.vertexDel i - c.vertexIns k),
       fun e₁ e₂ ↦ -(c.edgeSubst e₁ e₂ - c.edgeDel e₁ - c.edgeIns e₂)⟩ := rfl

@[simp, grind =]
theorem inducedSimilarity_vertexSim (c : EditCost G₁ G₂) (i : V₁) (k : V₂) :
    (inducedSimilarity c).vertexSim i k =
      -(c.vertexSubst i k - c.vertexDel i - c.vertexIns k) := rfl

@[simp, grind =]
theorem inducedSimilarity_edgeSim (c : EditCost G₁ G₂)
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    (inducedSimilarity c).edgeSim e₁ e₂ =
      -(c.edgeSubst e₁ e₂ - c.edgeDel e₁ - c.edgeIns e₂) := rfl

/-- The induced similarity has nonnegative edge scores if and only if the edit cost is edge
subadditive. -/
theorem isEdgeNonneg_inducedSimilarity_iff (c : EditCost G₁ G₂) :
    (inducedSimilarity c).IsEdgeNonneg ↔ c.IsEdgeSubadditive := by
  simp only [GraphSimilarity.isEdgeNonneg_iff, inducedSimilarity_edgeSim c,
    EditCost.isEdgeSubadditive_iff c]
  constructor <;> intro h e₁ e₂ <;> linarith [h e₁ e₂]

/-- Nonnegative upper bound shift `M_V` for vertex similarities, equal to
`sup ({0} ∪ {s.vertexSim i k})`. -/
noncomputable def vertexShift [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) : ℝ :=
  sSup (insert (0 : ℝ)
    ((fun p : V₁ × V₂ ↦ s.vertexSim p.1 p.2) '' ((Finset.univ : Finset (V₁ × V₂)) : Set _)))

/-- Definitional unfolding of `vertexShift` as a `sSup` over `Set.range`. -/
theorem vertexShift_def [Fintype V₁] [Fintype V₂] (s : GraphSimilarity G₁ G₂) :
    vertexShift s =
      sSup (insert (0 : ℝ) (Set.range fun p : V₁ × V₂ ↦ s.vertexSim p.1 p.2)) := by
  have hcoe : (fun p : V₁ × V₂ ↦ s.vertexSim p.1 p.2) ''
      ((Finset.univ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) =
      Set.range (fun p : V₁ × V₂ ↦ s.vertexSim p.1 p.2) := by
    simp
  rw [vertexShift, hcoe]

private theorem bddAbove_vertexShift_set [Finite V₁] [Finite V₂]
    (s : GraphSimilarity G₁ G₂) :
    BddAbove (insert (0 : ℝ) (Set.range fun p : V₁ × V₂ ↦ s.vertexSim p.1 p.2)) :=
  ((Set.finite_range _).insert 0).bddAbove

/-- `vertexShift s` is always nonnegative. -/
theorem zero_le_vertexShift [Fintype V₁] [Fintype V₂] (s : GraphSimilarity G₁ G₂) :
    0 ≤ vertexShift s := by
  rw [vertexShift_def]
  exact le_csSup (bddAbove_vertexShift_set s) (Set.mem_insert 0 _)

/-- Every vertex similarity `s.vertexSim i k` is bounded above by `vertexShift s`. -/
theorem vertexSim_le_vertexShift [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) (i : V₁) (k : V₂) :
    s.vertexSim i k ≤ vertexShift s := by
  rw [vertexShift_def]
  exact le_csSup (bddAbove_vertexShift_set s)
    (Set.mem_insert_of_mem 0 ⟨(i, k), rfl⟩)

/-- Nonnegative upper bound shift `M_E` for edge similarities, equal to
`sup ({0} ∪ {s.edgeSim e₁ e₂})`. -/
noncomputable def edgeShift [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) : ℝ :=
  sSup (insert (0 : ℝ)
    ((fun p : G₁.digraph.arcSet × G₂.digraph.arcSet ↦ s.edgeSim p.1 p.2) ''
      ((G₁.arcFinset ×ˢ G₂.arcFinset : Finset _) : Set _)))

/-- Definitional unfolding of `edgeShift` as a `sSup` over `Set.range`. -/
theorem edgeShift_def [Fintype V₁] [Fintype V₂] (s : GraphSimilarity G₁ G₂) :
    edgeShift s = sSup (insert (0 : ℝ)
      (Set.range fun p : G₁.digraph.arcSet × G₂.digraph.arcSet ↦ s.edgeSim p.1 p.2)) := by
  have hcoe : (↑(G₁.arcFinset ×ˢ G₂.arcFinset) :
      Set (G₁.digraph.arcSet × G₂.digraph.arcSet)) = Set.univ := by
    ext p
    simp [mem_arcFinset]
  have himg : (fun p : G₁.digraph.arcSet × G₂.digraph.arcSet ↦ s.edgeSim p.1 p.2) ''
      ((G₁.arcFinset ×ˢ G₂.arcFinset : Finset _) : Set _) =
      Set.range (fun p : G₁.digraph.arcSet × G₂.digraph.arcSet ↦ s.edgeSim p.1 p.2) := by
    rw [hcoe, Set.image_univ]
  rw [edgeShift, himg]

private theorem bddAbove_edgeShift_set [Finite V₁] [Finite V₂]
    (s : GraphSimilarity G₁ G₂) :
    BddAbove (insert (0 : ℝ)
      (Set.range fun p : G₁.digraph.arcSet × G₂.digraph.arcSet ↦ s.edgeSim p.1 p.2)) :=
  ((Set.finite_range _).insert 0).bddAbove

/-- `edgeShift s` is always nonnegative. -/
theorem zero_le_edgeShift [Fintype V₁] [Fintype V₂] (s : GraphSimilarity G₁ G₂) :
    0 ≤ edgeShift s := by
  rw [edgeShift_def]
  exact le_csSup (bddAbove_edgeShift_set s) (Set.mem_insert 0 _)

/-- Every edge similarity `s.edgeSim e₁ e₂` is bounded above by `edgeShift s`. -/
theorem edgeSim_le_edgeShift [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    s.edgeSim e₁ e₂ ≤ edgeShift s := by
  rw [edgeShift_def]
  exact le_csSup (bddAbove_edgeShift_set s)
    (Set.mem_insert_of_mem 0 ⟨(e₁, e₂), rfl⟩)

/-- Construct a nonnegative `EditCost` realizing a given `GraphSimilarity s` on finite graphs by
setting deletion/insertion costs to `vertexShift s` and `edgeShift s`. -/
@[expose] noncomputable def EditCost.ofSimilarity [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) : EditCost G₁ G₂ where
  vertexSubst i k := 2 * vertexShift s - s.vertexSim i k
  vertexDel _ := vertexShift s
  vertexIns _ := vertexShift s
  edgeSubst e₁ e₂ := 2 * edgeShift s - s.edgeSim e₁ e₂
  edgeDel _ := edgeShift s
  edgeIns _ := edgeShift s

/-- Definitional unfolding of `EditCost.ofSimilarity`. -/
lemma EditCost.ofSimilarity_def [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) :
    EditCost.ofSimilarity s =
      ⟨fun i k ↦ 2 * vertexShift s - s.vertexSim i k,
       fun _ ↦ vertexShift s,
       fun _ ↦ vertexShift s,
       fun e₁ e₂ ↦ 2 * edgeShift s - s.edgeSim e₁ e₂,
       fun _ ↦ edgeShift s,
       fun _ ↦ edgeShift s⟩ := rfl

@[simp, grind =]
theorem EditCost.ofSimilarity_vertexSubst [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) (i : V₁) (k : V₂) :
    (EditCost.ofSimilarity s).vertexSubst i k = 2 * vertexShift s - s.vertexSim i k := rfl

@[simp, grind =]
theorem EditCost.ofSimilarity_vertexDel [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) (i : V₁) :
    (EditCost.ofSimilarity s).vertexDel i = vertexShift s := rfl

@[simp, grind =]
theorem EditCost.ofSimilarity_vertexIns [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) (k : V₂) :
    (EditCost.ofSimilarity s).vertexIns k = vertexShift s := rfl

@[simp, grind =]
theorem EditCost.ofSimilarity_edgeSubst [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    (EditCost.ofSimilarity s).edgeSubst e₁ e₂ = 2 * edgeShift s - s.edgeSim e₁ e₂ := rfl

@[simp, grind =]
theorem EditCost.ofSimilarity_edgeDel [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) (e₁ : G₁.digraph.arcSet) :
    (EditCost.ofSimilarity s).edgeDel e₁ = edgeShift s := rfl

@[simp, grind =]
theorem EditCost.ofSimilarity_edgeIns [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) (e₂ : G₂.digraph.arcSet) :
    (EditCost.ofSimilarity s).edgeIns e₂ = edgeShift s := rfl

/-- `EditCost.ofSimilarity s` is unconditionally nonnegative on finite graphs. -/
theorem isNonneg_ofSimilarity [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) : (EditCost.ofSimilarity s).IsNonneg := by
  refine ⟨fun i k ↦ ?_, fun _ ↦ zero_le_vertexShift s, fun _ ↦ zero_le_vertexShift s,
    fun e₁ e₂ ↦ ?_, fun _ ↦ zero_le_edgeShift s, fun _ ↦ zero_le_edgeShift s⟩
  · have h1 := zero_le_vertexShift s
    have h2 := vertexSim_le_vertexShift s i k
    simp only [EditCost.ofSimilarity_vertexSubst]
    linarith
  · have h1 := zero_le_edgeShift s
    have h2 := edgeSim_le_edgeShift s e₁ e₂
    simp only [EditCost.ofSimilarity_edgeSubst]
    linarith

/-- Taking `inducedSimilarity` of `EditCost.ofSimilarity s` recovers `s` unconditionally. -/
@[simp]
theorem inducedSimilarity_ofSimilarity [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) :
    inducedSimilarity (EditCost.ofSimilarity s) = s := by
  ext i k
  · simp only [inducedSimilarity_vertexSim, EditCost.ofSimilarity_vertexSubst s,
      EditCost.ofSimilarity_vertexDel s, EditCost.ofSimilarity_vertexIns s]; ring
  · simp only [inducedSimilarity_edgeSim, EditCost.ofSimilarity_edgeSubst s,
      EditCost.ofSimilarity_edgeDel s, EditCost.ofSimilarity_edgeIns s]; ring

/-- `EditCost.ofSimilarity s` is edge subadditive if and only if `s` has nonnegative edge
similarities. -/
theorem isEdgeSubadditive_ofSimilarity_iff [Fintype V₁] [Fintype V₂]
    (s : GraphSimilarity G₁ G₂) :
    (EditCost.ofSimilarity s).IsEdgeSubadditive ↔ s.IsEdgeNonneg := by
  rw [← isEdgeNonneg_inducedSimilarity_iff, inducedSimilarity_ofSimilarity s]

end CostSimilarityBridge

/-! ### Assignment variable bundles for formulations F1 and F2 -/

/-- Variable bundle `(y, z, a, b, g, h)` for the F1 integer linear programming formulation of GED.
-/
@[ext]
structure F1Assignment {V₁ V₂ L_V L_E : Type*}
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) where
  /-- Vertex substitution variable `y_{i,k}`. -/
  y : Matrix V₁ V₂ ℝ
  /-- Edge substitution variable `z_{ij,kl}`. -/
  z : G₁.digraph.arcSet → G₂.digraph.arcSet → ℝ
  /-- Vertex deletion variable `a_i`. -/
  a : V₁ → ℝ
  /-- Edge deletion variable `b_{ij}`. -/
  b : G₁.digraph.arcSet → ℝ
  /-- Vertex insertion variable `g_k`. -/
  g : V₂ → ℝ
  /-- Edge insertion variable `h_{kl}`. -/
  h : G₂.digraph.arcSet → ℝ

/-- Reduced variable bundle `(y, z)` for the F2 formulation of GED (and intermediate linear model
F2'). -/
@[ext]
structure F2Assignment {V₁ V₂ L_V L_E : Type*}
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) where
  /-- Vertex substitution variable `y_{i,k}`. -/
  y : Matrix V₁ V₂ ℝ
  /-- Edge substitution variable `z_{ij,kl}`. -/
  z : G₁.digraph.arcSet → G₂.digraph.arcSet → ℝ

namespace F1Assignment

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Project an F1 variable bundle `(y, z, a, b, g, h)` onto its F2 substitution components
`(y, z)`. -/
@[expose] def toF2Assignment (x : F1Assignment G₁ G₂) : F2Assignment G₁ G₂ where
  y := x.y
  z := x.z

/-- Definitional unfolding of `F1Assignment.toF2Assignment`. -/
lemma toF2Assignment_def (x : F1Assignment G₁ G₂) :
    x.toF2Assignment = ⟨x.y, x.z⟩ := rfl

@[simp, grind =]
theorem toF2Assignment_y (x : F1Assignment G₁ G₂) : x.toF2Assignment.y = x.y := rfl

@[simp, grind =]
theorem toF2Assignment_z (x : F1Assignment G₁ G₂) : x.toF2Assignment.z = x.z := rfl

end F1Assignment

end AttributedGraph

end Papers.arxiv_2104_06186
