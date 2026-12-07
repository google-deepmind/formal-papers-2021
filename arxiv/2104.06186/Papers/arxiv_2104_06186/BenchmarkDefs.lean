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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2104_06186.Defs

/-!
# Concrete Benchmark Instances for GM and GED

Concrete attributed-graph benchmark instances and edit-cost properties for the unification of
Graph Matching (GM) and Graph Edit Distance (GED) (`arXiv:2104.06186v2`), covering the
Figure 2 (`gmandsubgmproposition3v3.PNG`, compiled Figure 1) comparison instance and the Section 6
GREC-style 2D Euclidean benchmark.

## Main declarations

All declarations live in `Papers.arxiv_2104_06186.AttributedGraph`:

- **Figure 2 benchmark**: `Papers.arxiv_2104_06186.AttributedGraph.fig2Graph₁`,
  `Papers.arxiv_2104_06186.AttributedGraph.fig2Graph₂`,
  `Papers.arxiv_2104_06186.AttributedGraph.fig2Cost`,
  `Papers.arxiv_2104_06186.AttributedGraph.fig2Graph₁_arcFinset`,
  `Papers.arxiv_2104_06186.AttributedGraph.fig2Graph₂_arcFinset`,
  `Papers.arxiv_2104_06186.AttributedGraph.fig2Cost_isNonneg`,
  `Papers.arxiv_2104_06186.AttributedGraph.fig2Cost_isEdgeSubadditive`.
- **Section 6 GREC-style 2D Euclidean benchmark**:
  `Papers.arxiv_2104_06186.AttributedGraph.eucPoint`,
  `Papers.arxiv_2104_06186.AttributedGraph.dist_eucPoint`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucGraph₁`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucGraph₂`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucCost`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucGraph₁_arcFinset_eq`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucGraph₁_arcFinset_card`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucGraph₂_arcFinset_eq`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucGraph₂_arcFinset_card`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucCost_isNonneg`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucCost_isStrictEdgeSubadditive`,
  `Papers.arxiv_2104_06186.AttributedGraph.eucCost_isEdgeSubadditive`.

## Source correspondence

- `elsarticle-template-1-num.tex`:
  - Section 5 (Figure 2 / compiled Figure 1, `gmandsubgmproposition3v3.PNG`): `fig2Graph₁`,
    `fig2Graph₂`, `fig2Cost`.
  - Section 6 (GREC-style 2D Euclidean benchmark): `eucPoint`, `dist_eucPoint`, `eucGraph₁`,
    `eucGraph₂`, `eucCost`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06186

open Finset

namespace AttributedGraph

/-! ### Concrete benchmark instances -/

section Figure2Benchmark

/-- First attributed graph `G₁` of the 1-vertex vs. 2-vertex edgeless comparison instance: a single
vertex `i` (`0 : Fin 1`) and no edges. -/
@[expose] def fig2Graph₁ : AttributedGraph (Fin 1) Unit Unit where
  digraph := ⊥
  vertexLabel _ := ()
  edgeLabel _ := ()

/-- Second attributed graph `G₂` of the 1-vertex vs. 2-vertex edgeless comparison instance: two
vertices `k, l` (`0, 1 : Fin 2`) and no edges. -/
@[expose] def fig2Graph₂ : AttributedGraph (Fin 2) Unit Unit where
  digraph := ⊥
  vertexLabel _ := ()
  edgeLabel _ := ()

/-- Edit cost function on `fig2Graph₁` and `fig2Graph₂`: `c(i → k) = 0`, `c(i → l) = 10`,
`c(i → ε) = 10`, `c(ε → k) = 10`, `c(ε → l) = 30`, and `0` on empty edge sets. -/
@[expose] def fig2Cost : EditCost fig2Graph₁ fig2Graph₂ where
  vertexSubst _ k := if k = 0 then 0 else 10
  vertexDel _ := 10
  vertexIns k := if k = 0 then 10 else 30
  edgeSubst _ _ := 0
  edgeDel _ := 0
  edgeIns _ := 0

/-- `fig2Graph₁` has no directed arcs. -/
theorem fig2Graph₁_arcFinset : fig2Graph₁.arcFinset = ∅ := by
  ext e; exact False.elim e.2

/-- `fig2Graph₂` has no directed arcs. -/
theorem fig2Graph₂_arcFinset : fig2Graph₂.arcFinset = ∅ := by
  ext e; exact False.elim e.2

@[simp]
theorem fig2Cost_vertexSubst_zero_zero : fig2Cost.vertexSubst 0 0 = 0 := rfl

@[simp]
theorem fig2Cost_vertexSubst_zero_one : fig2Cost.vertexSubst 0 1 = 10 := rfl

@[simp]
theorem fig2Cost_vertexDel_zero : fig2Cost.vertexDel 0 = 10 := rfl

@[simp]
theorem fig2Cost_vertexIns_zero : fig2Cost.vertexIns 0 = 10 := rfl

@[simp]
theorem fig2Cost_vertexIns_one : fig2Cost.vertexIns 1 = 30 := rfl

@[simp]
theorem fig2Cost_edgeSubst (e₁ : fig2Graph₁.digraph.arcSet)
    (e₂ : fig2Graph₂.digraph.arcSet) : fig2Cost.edgeSubst e₁ e₂ = 0 := rfl

@[simp]
theorem fig2Cost_edgeDel (e₁ : fig2Graph₁.digraph.arcSet) :
    fig2Cost.edgeDel e₁ = 0 := rfl

@[simp]
theorem fig2Cost_edgeIns (e₂ : fig2Graph₂.digraph.arcSet) :
    fig2Cost.edgeIns e₂ = 0 := rfl

/-- All edit costs in `fig2Cost` are nonnegative. -/
theorem fig2Cost_isNonneg : fig2Cost.IsNonneg := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_,
    fun e₁ _ ↦ False.elim e₁.2, fun e₁ ↦ False.elim e₁.2, fun e₂ ↦ False.elim e₂.2⟩
  · fin_cases u; fin_cases v <;> simp
  · fin_cases u; simp
  · fin_cases v <;> simp

/-- `fig2Cost` is vacuously edge subadditive since both graphs are edgeless. -/
theorem fig2Cost_isEdgeSubadditive : fig2Cost.IsEdgeSubadditive :=
  fun e₁ _ ↦ False.elim e₁.2

end Figure2Benchmark

section EuclideanBenchmark

/-- Embed a planar point `(x, y)` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def eucPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)

/-- Definitional unfolding of `eucPoint`. -/
lemma eucPoint_def (x y : ℝ) :
    eucPoint x y = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y) := rfl

@[simp]
theorem eucPoint_zero (x y : ℝ) : eucPoint x y 0 = x := rfl

@[simp]
theorem eucPoint_one (x y : ℝ) : eucPoint x y 1 = y := rfl

/-- Exact Euclidean distance formula `√((x₁ - x₂)^2 + (y₁ - y₂)^2)` for `eucPoint`. -/
theorem dist_eucPoint (x₁ y₁ x₂ y₂ : ℝ) :
    dist (eucPoint x₁ y₁) (eucPoint x₂ y₂) = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- First 3-vertex directed planar attributed graph in the GREC-style Euclidean benchmark:
vertices `(0, 0), (3, 0), (0, 4)` with directed path `(0, 1), (1, 2)` and edge lengths `3, 5`. -/
@[expose] def eucGraph₁ : AttributedGraph (Fin 3) (EuclideanSpace ℝ (Fin 2)) ℝ where
  digraph := ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)⟩
  vertexLabel i := match i with
    | 0 => eucPoint 0 0
    | 1 => eucPoint 3 0
    | 2 => eucPoint 0 4
  edgeLabel e := if e.1 = (0, 1) then 3 else 5

/-- Second 3-vertex directed planar attributed graph in the GREC-style Euclidean benchmark:
vertices `(0, 0), (0, 4), (3, 0)` with directed cycle `(0, 2), (2, 1), (1, 0)` and edge lengths
`3, 5, 4`. -/
@[expose] def eucGraph₂ : AttributedGraph (Fin 3) (EuclideanSpace ℝ (Fin 2)) ℝ where
  digraph := ⟨fun k l ↦ (k = 0 ∧ l = 2) ∨ (k = 2 ∧ l = 1) ∨ (k = 1 ∧ l = 0)⟩
  vertexLabel k := match k with
    | 0 => eucPoint 0 0
    | 1 => eucPoint 0 4
    | 2 => eucPoint 3 0
  edgeLabel e := if e.1 = (0, 2) then 3 else if e.1 = (2, 1) then 5 else 4

/-- GREC-style Euclidean edit cost between `eucGraph₁` and `eucGraph₂`. -/
@[expose] noncomputable def eucCost : EditCost eucGraph₁ eucGraph₂ where
  vertexSubst i k := dist (eucGraph₁.vertexLabel i) (eucGraph₂.vertexLabel k)
  vertexDel _ := 10
  vertexIns _ := 10
  edgeSubst e₁ e₂ := |eucGraph₁.edgeLabel e₁ - eucGraph₂.edgeLabel e₂|
  edgeDel _ := 5
  edgeIns _ := 5

@[simp]
theorem eucGraph₁_vertexLabel_zero : eucGraph₁.vertexLabel 0 = eucPoint 0 0 := rfl

@[simp]
theorem eucGraph₁_vertexLabel_one : eucGraph₁.vertexLabel 1 = eucPoint 3 0 := rfl

@[simp]
theorem eucGraph₁_vertexLabel_two : eucGraph₁.vertexLabel 2 = eucPoint 0 4 := rfl

@[simp]
theorem eucGraph₂_vertexLabel_zero : eucGraph₂.vertexLabel 0 = eucPoint 0 0 := rfl

@[simp]
theorem eucGraph₂_vertexLabel_one : eucGraph₂.vertexLabel 1 = eucPoint 0 4 := rfl

@[simp]
theorem eucGraph₂_vertexLabel_two : eucGraph₂.vertexLabel 2 = eucPoint 3 0 := rfl

@[simp]
theorem eucGraph₁_edgeLabel_zero_one (h : eucGraph₁.digraph.Adj 0 1) :
    eucGraph₁.edgeLabel ⟨(0, 1), h⟩ = 3 := rfl

@[simp]
theorem eucGraph₁_edgeLabel_one_two (h : eucGraph₁.digraph.Adj 1 2) :
    eucGraph₁.edgeLabel ⟨(1, 2), h⟩ = 5 := rfl

@[simp]
theorem eucGraph₂_edgeLabel_zero_two (h : eucGraph₂.digraph.Adj 0 2) :
    eucGraph₂.edgeLabel ⟨(0, 2), h⟩ = 3 := rfl

@[simp]
theorem eucGraph₂_edgeLabel_two_one (h : eucGraph₂.digraph.Adj 2 1) :
    eucGraph₂.edgeLabel ⟨(2, 1), h⟩ = 5 := rfl

@[simp]
theorem eucGraph₂_edgeLabel_one_zero (h : eucGraph₂.digraph.Adj 1 0) :
    eucGraph₂.edgeLabel ⟨(1, 0), h⟩ = 4 := rfl

@[simp]
theorem eucCost_vertexDel (i : Fin 3) : eucCost.vertexDel i = 10 := rfl

@[simp]
theorem eucCost_vertexIns (k : Fin 3) : eucCost.vertexIns k = 10 := rfl

@[simp]
theorem eucCost_edgeDel (e₁ : eucGraph₁.digraph.arcSet) : eucCost.edgeDel e₁ = 5 := rfl

@[simp]
theorem eucCost_edgeIns (e₂ : eucGraph₂.digraph.arcSet) : eucCost.edgeIns e₂ = 5 := rfl

@[simp]
theorem eucCost_vertexSubst_zero_zero : eucCost.vertexSubst 0 0 = 0 := by
  simp [eucCost]

@[simp]
theorem eucCost_vertexSubst_zero_one : eucCost.vertexSubst 0 1 = 4 := by
  simp [eucCost, dist_eucPoint]

@[simp]
theorem eucCost_vertexSubst_zero_two : eucCost.vertexSubst 0 2 = 3 := by
  simp [eucCost, dist_eucPoint]

@[simp]
theorem eucCost_vertexSubst_one_zero : eucCost.vertexSubst 1 0 = 3 := by
  simp [eucCost, dist_eucPoint]

@[simp]
theorem eucCost_vertexSubst_one_one : eucCost.vertexSubst 1 1 = 5 := by
  simp only [eucCost, eucGraph₁_vertexLabel_one, eucGraph₂_vertexLabel_one, dist_eucPoint]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  norm_num

@[simp]
theorem eucCost_vertexSubst_one_two : eucCost.vertexSubst 1 2 = 0 := by
  simp [eucCost]

@[simp]
theorem eucCost_vertexSubst_two_zero : eucCost.vertexSubst 2 0 = 4 := by
  simp [eucCost, dist_eucPoint]

@[simp]
theorem eucCost_vertexSubst_two_one : eucCost.vertexSubst 2 1 = 0 := by
  simp [eucCost]

@[simp]
theorem eucCost_vertexSubst_two_two : eucCost.vertexSubst 2 2 = 5 := by
  simp only [eucCost, eucGraph₁_vertexLabel_two, eucGraph₂_vertexLabel_two, dist_eucPoint]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  norm_num

@[simp]
theorem eucCost_edgeSubst (e₁ : eucGraph₁.digraph.arcSet) (e₂ : eucGraph₂.digraph.arcSet) :
    eucCost.edgeSubst e₁ e₂ = |eucGraph₁.edgeLabel e₁ - eucGraph₂.edgeLabel e₂| := rfl

/-- Explicit enumeration of the 2 directed arcs of `eucGraph₁`. -/
theorem eucGraph₁_arcFinset_eq :
    eucGraph₁.arcFinset =
      {⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩, ⟨(1, 2), Or.inr ⟨rfl, rfl⟩⟩} := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [mem_arcFinset, mem_insert, mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  exact ⟨fun _ ↦ hij, fun _ ↦ trivial⟩

/-- `eucGraph₁` has exactly `2` directed arcs. -/
theorem eucGraph₁_arcFinset_card : eucGraph₁.arcFinset.card = 2 := by
  rw [eucGraph₁_arcFinset_eq, Finset.card_pair]
  intro h
  have := congrArg (fun e : eucGraph₁.digraph.arcSet ↦ e.1.1) h
  norm_num at this

/-- Explicit enumeration of the 3 directed arcs of `eucGraph₂`. -/
theorem eucGraph₂_arcFinset_eq :
    eucGraph₂.arcFinset =
      {⟨(0, 2), Or.inl ⟨rfl, rfl⟩⟩,
       ⟨(2, 1), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
       ⟨(1, 0), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩} := by
  ext ⟨⟨k, l⟩, hkl⟩
  simp only [mem_arcFinset, mem_insert, mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  exact ⟨fun _ ↦ hkl, fun _ ↦ trivial⟩

/-- `eucGraph₂` has exactly `3` directed arcs. -/
theorem eucGraph₂_arcFinset_card : eucGraph₂.arcFinset.card = 3 := by
  rw [eucGraph₂_arcFinset_eq, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h
    have := congrArg (fun e : eucGraph₂.digraph.arcSet ↦ e.1.1) h
    norm_num at this
  · simp [Subtype.ext_iff]

/-- All edit costs in `eucCost` are nonnegative. -/
theorem eucCost_isNonneg : eucCost.IsNonneg :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ ↦ by norm_num [eucCost], fun _ ↦ by norm_num [eucCost],
   fun _ _ ↦ abs_nonneg _, fun _ ↦ by norm_num [eucCost], fun _ ↦ by norm_num [eucCost]⟩

/-- `eucCost` is strictly edge subadditive: every arc substitution costs at most `2 < 5 + 5`. -/
theorem eucCost_isStrictEdgeSubadditive : eucCost.IsStrictEdgeSubadditive := by
  intro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩
  have h1 : eucGraph₁.edgeLabel ⟨(i, j), hij⟩ = 3 ∨
      eucGraph₁.edgeLabel ⟨(i, j), hij⟩ = 5 := by
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · left; have hp : (i, j) = (0, 1) := Prod.ext hi hj; simp [eucGraph₁, hp]
    · right; have hp : (i, j) = (1, 2) := Prod.ext hi hj; simp [eucGraph₁, hp]
  have h2 : eucGraph₂.edgeLabel ⟨(k, l), hkl⟩ = 3 ∨
      eucGraph₂.edgeLabel ⟨(k, l), hkl⟩ = 5 ∨
      eucGraph₂.edgeLabel ⟨(k, l), hkl⟩ = 4 := by
    rcases hkl with ⟨hk, hl⟩ | ⟨hk, hl⟩ | ⟨hk, hl⟩
    · left; have hp : (k, l) = (0, 2) := Prod.ext hk hl; simp [eucGraph₂, hp]
    · right; left; have hp : (k, l) = (2, 1) := Prod.ext hk hl; simp [eucGraph₂, hp]
    · right; right; have hp : (k, l) = (1, 0) := Prod.ext hk hl; simp [eucGraph₂, hp]
  simp only [eucCost]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- `eucCost` is weakly edge subadditive. -/
theorem eucCost_isEdgeSubadditive : eucCost.IsEdgeSubadditive :=
  eucCost_isStrictEdgeSubadditive.isEdgeSubadditive

end EuclideanBenchmark

end AttributedGraph

end Papers.arxiv_2104_06186
