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

public import Papers.arxiv_2104_06186.EditDistanceOpt
public import Papers.arxiv_2104_06186.GraphMatching

/-!
# Integer Linear Programming Formulation F1 for Graph Edit Distance

Formalization of Section 4 (Model `F1`, Eqs. `(4)`–`(8)`)
of `arXiv:2104.06186v2`, establishing the binary integer linear programming formulation `F1` for
the Graph Edit Distance (GED) problem and proving its exact equivalence (solution-set bijection and
objective preservation) with complete graph edit paths.

## Main declarations

All declarations live under `Papers.arxiv_2104_06186.AttributedGraph`:

- **Model F1**: `IsF1Feasible`, `isF1Feasible_def`, `isF1Feasible_iff`,
  `IsF1Feasible.isMatchingFeasible`, `IsF1Feasible.z_binary`, `IsF1Feasible.z_nonneg`,
  `IsF1Feasible.z_le_one`, `IsF1Feasible.a_eq`, `IsF1Feasible.g_eq`, `IsF1Feasible.b_eq`,
  `IsF1Feasible.h_eq`, `IsF1Feasible.y_rowSum_le_one`, `IsF1Feasible.y_colSum_le_one`,
  `IsF1Feasible.z_rightSum_le_one`, `IsF1Feasible.z_leftSum_le_one`, `IsF1Feasible.z_le_y_head`,
  `IsF1Feasible.z_le_y_tail`, `finite_isF1Feasible`, `f1Cost`, `f1Cost_def`, `IsF1Optimal`,
  `isF1Optimal_def`, `isF1Optimal_iff`, `minF1Cost`, `minF1Cost_def`, `f1Cost_image_nonempty`,
  `f1Cost_image_bddBelow`, `exists_isF1Optimal`, `minF1Cost_le`, `le_minF1Cost`,
  `isF1Optimal_iff_f1Cost_eq_minF1Cost`, `exists_f1Cost_eq_minF1Cost`.
- **Edit-path to F1 equivalence**: `isF1Feasible_of_isEditPath`, `isEditPath_of_isF1Feasible`,
  `editPathEquivF1`, `y_editPathEquivF1_eq_one_iff`, `y_editPathEquivF1_eq_zero_iff`,
  `z_editPathEquivF1_eq_one_iff`, `z_editPathEquivF1_eq_zero_iff`,
  `a_editPathEquivF1_eq_one_iff`, `b_editPathEquivF1_eq_one_iff`,
  `g_editPathEquivF1_eq_one_iff`, `h_editPathEquivF1_eq_one_iff`,
  `substVertex_mem_editPathEquivF1_symm`, `substEdge_mem_editPathEquivF1_symm`,
  `delVertex_mem_editPathEquivF1_symm`, `delEdge_mem_editPathEquivF1_symm`,
  `insVertex_mem_editPathEquivF1_symm`, `insEdge_mem_editPathEquivF1_symm`,
  `f1Cost_editPathEquivF1`, `editPathCost_editPathEquivF1_symm`, `minF1Cost_eq_graphEditDistance`,
  `isF1Optimal_editPathEquivF1_iff`, `isOptimalEditPath_editPathEquivF1_symm_iff`.

## Source correspondence

- `elsarticle-template-1-num.tex` (Section 4):
  - Eqs. `(5a)`–`(8)`: `IsF1Feasible`,
    `finite_isF1Feasible`, `editPathEquivF1`.
  - Eq. `(4)`: `f1Cost`, `IsF1Optimal`, `minF1Cost`, `minF1Cost_eq_graphEditDistance`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06186

open Finset PaperLib

namespace AttributedGraph

/-! ### Model F1: binary variables, constraints, objective, and minimization -/

section ModelF1

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Feasibility predicate for Model F1 on an assignment bundle `(y, z, a, b, g, h)`: binary
domains on all six variable families, vertex and edge partition equalities, and topological
head/tail endpoint inequalities. -/
@[expose] def IsF1Feasible [Fintype V₁] [Fintype V₂] (x : F1Assignment G₁ G₂) : Prop :=
  UnitCommitment.IsBinaryMatrix x.y ∧
    (∀ e₁ e₂, x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1) ∧
    UnitCommitment.IsBinaryVec x.a ∧
    (∀ e₁, x.b e₁ = 0 ∨ x.b e₁ = 1) ∧
    UnitCommitment.IsBinaryVec x.g ∧
    (∀ e₂, x.h e₂ = 0 ∨ x.h e₂ = 1) ∧
    (∀ i : V₁, x.a i + ∑ k : V₂, x.y i k = 1) ∧
    (∀ k : V₂, x.g k + ∑ i : V₁, x.y i k = 1) ∧
    (∀ e₁ : G₁.digraph.arcSet, x.b e₁ + ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ = 1) ∧
    (∀ e₂ : G₂.digraph.arcSet, x.h e₂ + ∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂ = 1) ∧
    (∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet, x.z e₁ e₂ ≤ x.y e₁.1.1 e₂.1.1) ∧
    (∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet, x.z e₁ e₂ ≤ x.y e₁.1.2 e₂.1.2)

/-- Definitional unfolding of `IsF1Feasible`. -/
lemma isF1Feasible_def [Fintype V₁] [Fintype V₂] (x : F1Assignment G₁ G₂) :
    IsF1Feasible x =
      (UnitCommitment.IsBinaryMatrix x.y ∧
        (∀ e₁ e₂, x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1) ∧
        UnitCommitment.IsBinaryVec x.a ∧
        (∀ e₁, x.b e₁ = 0 ∨ x.b e₁ = 1) ∧
        UnitCommitment.IsBinaryVec x.g ∧
        (∀ e₂, x.h e₂ = 0 ∨ x.h e₂ = 1) ∧
        (∀ i : V₁, x.a i + ∑ k : V₂, x.y i k = 1) ∧
        (∀ k : V₂, x.g k + ∑ i : V₁, x.y i k = 1) ∧
        (∀ e₁ : G₁.digraph.arcSet, x.b e₁ + ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ = 1) ∧
        (∀ e₂ : G₂.digraph.arcSet, x.h e₂ + ∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂ = 1) ∧
        (∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet, x.z e₁ e₂ ≤ x.y e₁.1.1 e₂.1.1) ∧
        (∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet, x.z e₁ e₂ ≤ x.y e₁.1.2 e₂.1.2)) :=
  rfl

/-- Equivalence characterization of `IsF1Feasible`. -/
@[grind =]
theorem isF1Feasible_iff [Fintype V₁] [Fintype V₂] (x : F1Assignment G₁ G₂) :
    IsF1Feasible x ↔
      UnitCommitment.IsBinaryMatrix x.y ∧
        (∀ e₁ e₂, x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1) ∧
        UnitCommitment.IsBinaryVec x.a ∧
        (∀ e₁, x.b e₁ = 0 ∨ x.b e₁ = 1) ∧
        UnitCommitment.IsBinaryVec x.g ∧
        (∀ e₂, x.h e₂ = 0 ∨ x.h e₂ = 1) ∧
        (∀ i : V₁, x.a i + ∑ k : V₂, x.y i k = 1) ∧
        (∀ k : V₂, x.g k + ∑ i : V₁, x.y i k = 1) ∧
        (∀ e₁ : G₁.digraph.arcSet, x.b e₁ + ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ = 1) ∧
        (∀ e₂ : G₂.digraph.arcSet, x.h e₂ + ∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂ = 1) ∧
        (∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet, x.z e₁ e₂ ≤ x.y e₁.1.1 e₂.1.1) ∧
        (∀ e₁ : G₁.digraph.arcSet, ∀ e₂ : G₂.digraph.arcSet, x.z e₁ e₂ ≤ x.y e₁.1.2 e₂.1.2) := by
  rw [isF1Feasible_def x]

namespace IsF1Feasible

variable [Fintype V₁] [Fintype V₂] {x : F1Assignment G₁ G₂}

/-- The vertex assignment matrix `x.y` of an F1-feasible assignment is matching feasible. -/
theorem isMatchingFeasible (hx : IsF1Feasible x) : IsMatchingFeasible x.y := by
  rw [isF1Feasible_iff] at hx
  rcases hx with ⟨hy, _, ha, _, hg, _, hsumx1, hsumx2, _⟩
  rw [isMatchingFeasible_iff]
  refine ⟨hy, fun k ↦ ?_, fun i ↦ ?_⟩
  · have hgk : 0 ≤ x.g k := (ha.isUnitBoxVec |> fun _ ↦ (hg.isUnitBoxVec k).1)
    rw [UnitCommitment.colSum_apply]
    linarith [hsumx2 k]
  · have hai : 0 ≤ x.a i := (ha.isUnitBoxVec i).1
    rw [UnitCommitment.rowSum_apply]
    linarith [hsumx1 i]

/-- Every edge substitution entry `x.z e₁ e₂` of an F1-feasible assignment is `0` or `1`. -/
theorem z_binary (hx : IsF1Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1 :=
  ((isF1Feasible_iff x).mp hx).2.1 e₁ e₂

/-- Every edge substitution entry `x.z e₁ e₂` of an F1-feasible assignment is nonnegative. -/
theorem z_nonneg (hx : IsF1Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    0 ≤ x.z e₁ e₂ := by
  rcases hx.z_binary e₁ e₂ with h | h <;> linarith

/-- Every edge substitution entry `x.z e₁ e₂` of an F1-feasible assignment is at most `1`. -/
theorem z_le_one (hx : IsF1Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    x.z e₁ e₂ ≤ 1 := by
  rcases hx.z_binary e₁ e₂ with h | h <;> linarith

/-- Vertex deletion variables in an F1-feasible assignment satisfy `x.a i = 1 - ∑ k, x.y i k`. -/
theorem a_eq (hx : IsF1Feasible x) (i : V₁) : x.a i = 1 - ∑ k : V₂, x.y i k := by
  linarith [((isF1Feasible_iff x).mp hx).2.2.2.2.2.2.1 i]

/-- Vertex insertion variables in an F1-feasible assignment satisfy `x.g k = 1 - ∑ i, x.y i k`. -/
theorem g_eq (hx : IsF1Feasible x) (k : V₂) : x.g k = 1 - ∑ i : V₁, x.y i k := by
  linarith [((isF1Feasible_iff x).mp hx).2.2.2.2.2.2.2.1 k]

/-- Edge deletion variables in an F1-feasible assignment satisfy
`x.b e₁ = 1 - ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂`. -/
theorem b_eq (hx : IsF1Feasible x) (e₁ : G₁.digraph.arcSet) :
    x.b e₁ = 1 - ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ := by
  linarith [((isF1Feasible_iff x).mp hx).2.2.2.2.2.2.2.2.1 e₁]

/-- Edge insertion variables in an F1-feasible assignment satisfy
`x.h e₂ = 1 - ∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂`. -/
theorem h_eq (hx : IsF1Feasible x) (e₂ : G₂.digraph.arcSet) :
    x.h e₂ = 1 - ∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂ := by
  linarith [((isF1Feasible_iff x).mp hx).2.2.2.2.2.2.2.2.2.1 e₂]

/-- Row sum bound `∑ k, x.y i k ≤ 1` for an F1-feasible assignment. -/
theorem y_rowSum_le_one (hx : IsF1Feasible x) (i : V₁) : ∑ k : V₂, x.y i k ≤ 1 := by
  simpa [UnitCommitment.rowSum_apply] using hx.isMatchingFeasible.rowSum_le_one i

/-- Column sum bound `∑ i, x.y i k ≤ 1` for an F1-feasible assignment. -/
theorem y_colSum_le_one (hx : IsF1Feasible x) (k : V₂) : ∑ i : V₁, x.y i k ≤ 1 := by
  simpa [UnitCommitment.colSum_apply] using hx.isMatchingFeasible.colSum_le_one k

/-- Each source arc `e₁` is substituted with at most one target arc in an F1-feasible assignment.
-/
theorem z_rightSum_le_one (hx : IsF1Feasible x) (e₁ : G₁.digraph.arcSet) :
    ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ 1 := by
  rcases ((isF1Feasible_iff x).mp hx).2.2.2.1 e₁ with h | h <;> linarith [hx.b_eq e₁]

/-- Each target arc `e₂` is substituted from at most one source arc in an F1-feasible assignment.
-/
theorem z_leftSum_le_one (hx : IsF1Feasible x) (e₂ : G₂.digraph.arcSet) :
    ∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂ ≤ 1 := by
  rcases ((isF1Feasible_iff x).mp hx).2.2.2.2.2.1 e₂ with h | h <;> linarith [hx.h_eq e₂]

/-- Topological head-vertex bound `x.z e₁ e₂ ≤ x.y e₁.1.1 e₂.1.1` (matching first endpoints). -/
theorem z_le_y_head (hx : IsF1Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    x.z e₁ e₂ ≤ x.y e₁.1.1 e₂.1.1 :=
  ((isF1Feasible_iff x).mp hx).2.2.2.2.2.2.2.2.2.2.1 e₁ e₂

/-- Topological tail-vertex bound `x.z e₁ e₂ ≤ x.y e₁.1.2 e₂.1.2` (matching second endpoints). -/
theorem z_le_y_tail (hx : IsF1Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    x.z e₁ e₂ ≤ x.y e₁.1.2 e₂.1.2 :=
  ((isF1Feasible_iff x).mp hx).2.2.2.2.2.2.2.2.2.2.2 e₁ e₂

end IsF1Feasible

private lemma finite_binary_fun {α : Type*} [Finite α] :
    {f : α → ℝ | ∀ a, f a = 0 ∨ f a = 1}.Finite := by
  rw [show {f : α → ℝ | ∀ a, f a = 0 ∨ f a = 1} = {f | ∀ a, f a ∈ ({0, 1} : Set ℝ)} by
    ext f; simp]
  exact Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0

private lemma finite_binary_fun2 {α β : Type*} [Finite α] [Finite β] :
    {z : α → β → ℝ | ∀ a b, z a b = 0 ∨ z a b = 1}.Finite := by
  rw [show {z : α → β → ℝ | ∀ a b, z a b = 0 ∨ z a b = 1} =
      {z | ∀ a, z a ∈ {f : β → ℝ | ∀ b, f b = 0 ∨ f b = 1}} by ext z; simp]
  exact Set.Finite.pi' fun _ ↦ finite_binary_fun

/-- On finite graphs, the set of F1-feasible assignment bundles is finite. -/
theorem finite_isF1Feasible [Fintype V₁] [Fintype V₂]
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) :
    {x : F1Assignment G₁ G₂ | IsF1Feasible x}.Finite := by
  let enc : F1Assignment G₁ G₂ →
      Matrix V₁ V₂ ℝ × (G₁.digraph.arcSet → G₂.digraph.arcSet → ℝ) ×
        (V₁ → ℝ) × (G₁.digraph.arcSet → ℝ) × (V₂ → ℝ) × (G₂.digraph.arcSet → ℝ) :=
    fun x ↦ (x.y, x.z, x.a, x.b, x.g, x.h)
  have henc_inj : Function.Injective enc := fun _ _ h ↦ by
    rcases Prod.ext_iff.mp h with ⟨hy, h⟩; rcases Prod.ext_iff.mp h with ⟨hz, h⟩
    rcases Prod.ext_iff.mp h with ⟨ha, h⟩; rcases Prod.ext_iff.mp h with ⟨hb, h⟩
    rcases Prod.ext_iff.mp h with ⟨hg, hh⟩; exact F1Assignment.ext hy hz ha hb hg hh
  have hprod :
      ({y : Matrix V₁ V₂ ℝ | UnitCommitment.IsBinaryMatrix y} ×ˢ
        {z : G₁.digraph.arcSet → G₂.digraph.arcSet → ℝ |
          ∀ e₁ e₂, z e₁ e₂ = 0 ∨ z e₁ e₂ = 1} ×ˢ
        {a : V₁ → ℝ | UnitCommitment.IsBinaryVec a} ×ˢ
        {b : G₁.digraph.arcSet → ℝ | ∀ e₁, b e₁ = 0 ∨ b e₁ = 1} ×ˢ
        {g : V₂ → ℝ | UnitCommitment.IsBinaryVec g} ×ˢ
        {h : G₂.digraph.arcSet → ℝ | ∀ e₂, h e₂ = 0 ∨ h e₂ = 1}).Finite :=
    UnitCommitment.finite_isBinaryMatrix.prod
      (finite_binary_fun2.prod (UnitCommitment.finite_isBinaryVec.prod
        (finite_binary_fun.prod (UnitCommitment.finite_isBinaryVec.prod finite_binary_fun))))
  refine Set.Finite.of_finite_image (hprod.subset ?_) henc_inj.injOn
  rintro _ ⟨x, hx, rfl⟩
  change IsF1Feasible x at hx
  rw [isF1Feasible_iff] at hx
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩

/-- Objective function `C(y, z, a, b, g, h)` of Model F1 under edit cost `c`. -/
@[expose] noncomputable def f1Cost [Fintype V₁] [Fintype V₂]
    (c : EditCost G₁ G₂) (x : F1Assignment G₁ G₂) : ℝ :=
  (∑ i : V₁, ∑ k : V₂, c.vertexSubst i k * x.y i k) +
    (∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset, c.edgeSubst e₁ e₂ * x.z e₁ e₂) +
    (∑ i : V₁, c.vertexDel i * x.a i) +
    (∑ k : V₂, c.vertexIns k * x.g k) +
    (∑ e₁ ∈ G₁.arcFinset, c.edgeDel e₁ * x.b e₁) +
    (∑ e₂ ∈ G₂.arcFinset, c.edgeIns e₂ * x.h e₂)

/-- Definitional unfolding of `f1Cost`. -/
lemma f1Cost_def [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) (x : F1Assignment G₁ G₂) :
    f1Cost c x =
      (∑ i : V₁, ∑ k : V₂, c.vertexSubst i k * x.y i k) +
        (∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset, c.edgeSubst e₁ e₂ * x.z e₁ e₂) +
        (∑ i : V₁, c.vertexDel i * x.a i) +
        (∑ k : V₂, c.vertexIns k * x.g k) +
        (∑ e₁ ∈ G₁.arcFinset, c.edgeDel e₁ * x.b e₁) +
        (∑ e₂ ∈ G₂.arcFinset, c.edgeIns e₂ * x.h e₂) := rfl

/-- Predicate stating that `xStar` is an optimal solution to Model F1 under edit cost `c`. -/
@[expose]
def IsF1Optimal [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) (xStar : F1Assignment G₁ G₂) :
    Prop :=
  IsF1Feasible xStar ∧ ∀ x, IsF1Feasible x → f1Cost c xStar ≤ f1Cost c x

/-- Definitional unfolding of `IsF1Optimal`. -/
lemma isF1Optimal_def [Fintype V₁] [Fintype V₂]
    (c : EditCost G₁ G₂) (xStar : F1Assignment G₁ G₂) :
    IsF1Optimal c xStar =
      (IsF1Feasible xStar ∧ ∀ x, IsF1Feasible x → f1Cost c xStar ≤ f1Cost c x) := rfl

/-- Equivalence characterization of `IsF1Optimal`. -/
@[grind =]
theorem isF1Optimal_iff [Fintype V₁] [Fintype V₂]
    (c : EditCost G₁ G₂) (xStar : F1Assignment G₁ G₂) :
    IsF1Optimal c xStar ↔
      IsF1Feasible xStar ∧ ∀ x, IsF1Feasible x → f1Cost c xStar ≤ f1Cost c x := by
  rw [isF1Optimal_def c xStar]

/-- Minimum achievable objective value of Model F1 over all F1-feasible assignments on finite
graphs `G₁` and `G₂`. -/
@[expose] noncomputable def minF1Cost [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) : ℝ :=
  sInf (f1Cost c '' {x | IsF1Feasible x})

/-- Definitional unfolding of `minF1Cost`. -/
lemma minF1Cost_def [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    minF1Cost c = sInf (f1Cost c '' {x | IsF1Feasible x}) := rfl

private def trivialF1Assignment (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) : F1Assignment G₁ G₂ :=
  { y := 0, z := fun _ _ ↦ 0, a := fun _ ↦ 1, b := fun _ ↦ 1, g := fun _ ↦ 1, h := fun _ ↦ 1 }

private theorem trivialF1Assignment_isF1Feasible [Fintype V₁] [Fintype V₂] :
    IsF1Feasible (trivialF1Assignment G₁ G₂) := by
  rw [isF1Feasible_iff]
  refine ⟨UnitCommitment.IsBinaryMatrix.zero, fun _ _ ↦ Or.inl rfl,
    fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr rfl,
    fun _ ↦ by simp [trivialF1Assignment], fun _ ↦ by simp [trivialF1Assignment],
    fun _ ↦ by simp [trivialF1Assignment], fun _ ↦ by simp [trivialF1Assignment],
    fun _ _ ↦ by simp [trivialF1Assignment], fun _ _ ↦ by simp [trivialF1Assignment]⟩

/-- The set of F1 objective values over feasible assignments is nonempty. -/
theorem f1Cost_image_nonempty [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    (f1Cost c '' {x | IsF1Feasible x}).Nonempty :=
  ⟨f1Cost c (trivialF1Assignment G₁ G₂), trivialF1Assignment G₁ G₂,
    trivialF1Assignment_isF1Feasible, rfl⟩

/-- The set of F1 objective values over feasible assignments on finite graphs is bounded below. -/
theorem f1Cost_image_bddBelow [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    BddBelow (f1Cost c '' {x | IsF1Feasible x}) :=
  ((finite_isF1Feasible G₁ G₂).image (f1Cost c)).bddBelow

/-- Every finite pair of attributed graphs admits an F1-optimal assignment under any `EditCost`. -/
theorem exists_isF1Optimal [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    ∃ xStar, IsF1Optimal c xStar := by
  have hfin := finite_isF1Feasible G₁ G₂
  obtain ⟨_, x₀, hx₀, _⟩ := f1Cost_image_nonempty c
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr ⟨x₀, hx₀⟩
  obtain ⟨xStar, hxStar, hmin⟩ := Finset.exists_min_image hfin.toFinset (f1Cost c) hne
  exact ⟨xStar, hfin.mem_toFinset.mp hxStar, fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx)⟩

/-- `minF1Cost c` is at most the F1 objective of any F1-feasible assignment. -/
theorem minF1Cost_le [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂)
    {x : F1Assignment G₁ G₂} (hx : IsF1Feasible x) :
    minF1Cost c ≤ f1Cost c x := by
  rw [minF1Cost_def]; exact csInf_le (f1Cost_image_bddBelow c) ⟨x, hx, rfl⟩

/-- Any lower bound on `f1Cost c x` over all F1-feasible assignments bounds `minF1Cost c` from
below. -/
theorem le_minF1Cost [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) {r : ℝ}
    (hr : ∀ x, IsF1Feasible x → r ≤ f1Cost c x) :
    r ≤ minF1Cost c := by
  rw [minF1Cost_def]; refine le_csInf (f1Cost_image_nonempty c) ?_
  rintro _ ⟨x, hx, rfl⟩; exact hr x hx

/-- An assignment `xStar` is F1-optimal if and only if it is F1-feasible and its cost equals
`minF1Cost c`. -/
theorem isF1Optimal_iff_f1Cost_eq_minF1Cost [Fintype V₁] [Fintype V₂]
    (c : EditCost G₁ G₂) (xStar : F1Assignment G₁ G₂) :
    IsF1Optimal c xStar ↔ IsF1Feasible xStar ∧ f1Cost c xStar = minF1Cost c := by
  rw [isF1Optimal_iff]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, le_antisymm (le_minF1Cost c hmin) (minF1Cost_le c hfeas)⟩,
    fun ⟨hfeas, heq⟩ ↦ ⟨hfeas, fun x hx ↦ heq ▸ minF1Cost_le c hx⟩⟩

/-- There exists an F1-feasible assignment achieving `minF1Cost c`. -/
theorem exists_f1Cost_eq_minF1Cost [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    ∃ xStar, IsF1Feasible xStar ∧ f1Cost c xStar = minF1Cost c := by
  obtain ⟨xStar, hopt⟩ := exists_isF1Optimal c
  exact ⟨xStar, (isF1Optimal_iff_f1Cost_eq_minF1Cost c xStar).mp hopt⟩

end ModelF1

/-! ### Equivalence between complete edit paths and Model F1 -/

section EditPathF1Equiv

variable {V₁ V₂ L_V L_E : Type*}

private lemma sum_eq_one_existsUnique_mem {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) (hsum : ∑ a ∈ s, f a = 1) :
    ∃! a : α, a ∈ s ∧ f a = 1 := by
  classical
  have hex : ∃ a ∈ s, f a = 1 := by
    by_contra hno; push Not at hno
    have hs0 : ∑ a ∈ s, f a = 0 := Finset.sum_eq_zero fun a ha ↦ (hf a ha).resolve_right (hno a ha)
    linarith
  obtain ⟨a₀, ha₀, hfa₀⟩ := hex
  refine ⟨a₀, ⟨ha₀, hfa₀⟩, fun a ⟨ha, hfa⟩ ↦ ?_⟩
  by_contra hne
  have hnonneg : ∀ b ∈ s, 0 ≤ f b := fun b hb ↦ by rcases hf b hb with h0 | h1 <;> linarith
  have hsub : ({a, a₀} : Finset α) ⊆ s := by
    intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> assumption
  have hle : f a + f a₀ ≤ ∑ b ∈ s, f b :=
    (Finset.sum_pair (f := f) hne).symm ▸
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ ↦ hnonneg b hb
  linarith

private lemma sum_eq_zero_forall_ne_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) (hsum : ∑ a ∈ s, f a = 0) :
    ∀ a ∈ s, f a ≠ 1 := by
  have hnonneg : ∀ a ∈ s, 0 ≤ f a := fun a ha ↦ by rcases hf a ha with h0 | h1 <;> linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  intro a ha h1; linarith [hzero a ha]

private lemma indicator_add_sum_eq_one {α : Type*} (P : Prop) (s : Finset α) (Q : α → Prop)
    (h : (P ∧ ∀ a, ¬ Q a) ∨ (¬ P ∧ ∃! a, Q a)) (hs : ∀ a, a ∈ s) :
    (by classical exact if P then (1 : ℝ) else 0) +
      ∑ a ∈ s, (by classical exact if Q a then (1 : ℝ) else 0) = (1 : ℝ) := by
  classical
  have h1 : (by classical exact if P then (1 : ℝ) else 0) = if P then (1 : ℝ) else 0 := by
    split_ifs <;> rfl
  have h2 : (∑ a ∈ s, (by classical exact if Q a then (1 : ℝ) else 0)) =
      ∑ a ∈ s, if Q a then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [h1, h2]
  rcases h with ⟨hP, hQ⟩ | ⟨hnP, a₀, hQa₀, huniq⟩
  · have hsum0 : (∑ a ∈ s, if Q a then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [hQ a]
    simp [hP, hsum0]
  · have hsum1 : (∑ a ∈ s, if Q a then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single a₀]
      · simp [hQa₀]
      · intro a _ hne
        have : ¬ Q a := fun hQa ↦ hne (huniq a hQa)
        simp [this]
      · intro hnot; exact False.elim (hnot (hs a₀))
    simp [hnP, hsum1]

private lemma mem_or_unique_of_binary_sum {α : Type*} {s : Finset α} {P : Prop} {Q : α → Prop}
    {vP : ℝ} {vQ : α → ℝ}
    (hvP : vP = 0 ∨ vP = 1) (hvQ : ∀ a ∈ s, vQ a = 0 ∨ vQ a = 1)
    (hP : P ↔ vP = 1) (hQ : ∀ a, Q a ↔ vQ a = 1)
    (hsum : vP + ∑ a ∈ s, vQ a = 1) (hs : ∀ a, a ∈ s) :
    (P ∧ ∀ a, ¬ Q a) ∨ (¬ P ∧ ∃! a, Q a) := by
  rcases hvP with hv0 | hv1
  · right
    have hs1 : ∑ a ∈ s, vQ a = 1 := by linarith
    obtain ⟨a₀, ⟨_, ha₀⟩, huniq⟩ := sum_eq_one_existsUnique_mem hvQ hs1
    exact ⟨fun hp ↦ by linarith [hP.mp hp], a₀, (hQ a₀).mpr ha₀,
      fun a ha ↦ huniq a ⟨hs a, (hQ a).mp ha⟩⟩
  · left
    have hs0 : ∑ a ∈ s, vQ a = 0 := by linarith
    have hne := sum_eq_zero_forall_ne_one hvQ hs0
    exact ⟨hP.mpr hv1, fun a ha ↦ hne a (hs a) ((hQ a).mp ha)⟩

/-- Feasibility of the F1 assignment induced by a complete edit path `lam`. -/
theorem isF1Feasible_of_isEditPath [Fintype V₁] [Fintype V₂]
    {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}
    {lam : Finset (EditOp G₁ G₂)} (hlam : IsEditPath G₁ G₂ lam) :
    IsF1Feasible
      ({ y := Matrix.of fun i k ↦ by classical exact if EditOp.substVertex i k ∈ lam then 1 else 0
         z := fun e₁ e₂ ↦ by classical exact if EditOp.substEdge e₁ e₂ ∈ lam then 1 else 0
         a := fun i ↦ by classical exact if EditOp.delVertex i ∈ lam then 1 else 0
         b := fun e₁ ↦ by classical exact if EditOp.delEdge e₁ ∈ lam then 1 else 0
         g := fun k ↦ by classical exact if EditOp.insVertex k ∈ lam then 1 else 0
         h := fun e₂ ↦ by classical exact if EditOp.insEdge e₂ ∈ lam then 1 else 0 } :
        F1Assignment G₁ G₂) := by
  classical
  simp only [isF1Feasible_iff, UnitCommitment.isBinaryMatrix_iff,
    UnitCommitment.isBinaryVec_iff]
  refine ⟨fun _ _ ↦ by dsimp; split_ifs <;> simp, fun _ _ ↦ by split_ifs <;> simp,
    fun _ ↦ by split_ifs <;> simp, fun _ ↦ by split_ifs <;> simp,
    fun _ ↦ by split_ifs <;> simp, fun _ ↦ by split_ifs <;> simp,
    fun i ↦ ?_, fun k ↦ ?_, fun e₁ ↦ ?_, fun e₂ ↦ ?_, fun e₁ e₂ ↦ ?_, fun e₁ e₂ ↦ ?_⟩
  · dsimp; convert indicator_add_sum_eq_one (EditOp.delVertex i ∈ lam) Finset.univ
      (fun k ↦ EditOp.substVertex i k ∈ lam) (hlam.1 i) Finset.mem_univ
  · dsimp; convert indicator_add_sum_eq_one (EditOp.insVertex k ∈ lam) Finset.univ
      (fun i ↦ EditOp.substVertex i k ∈ lam) (hlam.2.1 k) Finset.mem_univ
  · convert indicator_add_sum_eq_one (EditOp.delEdge e₁ ∈ lam) G₂.arcFinset
      (fun e₂ ↦ EditOp.substEdge e₁ e₂ ∈ lam) (hlam.2.2.1 e₁) (mem_arcFinset G₂)
  · convert indicator_add_sum_eq_one (EditOp.insEdge e₂ ∈ lam) G₁.arcFinset
      (fun e₁ ↦ EditOp.substEdge e₁ e₂ ∈ lam) (hlam.2.2.2.1 e₂) (mem_arcFinset G₁)
  · dsimp; split_ifs with hsub h1 <;>
      first | rfl | (norm_num; done) | exact False.elim (h1 (hlam.topology hsub).1)
  · dsimp; split_ifs with hsub h2 <;>
      first | rfl | (norm_num; done) | exact False.elim (h2 (hlam.topology hsub).2)

/-- Edit-path validity of the operation set induced by an F1-feasible assignment `x`. -/
theorem isEditPath_of_isF1Feasible [Fintype V₁] [Fintype V₂]
    {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}
    {x : F1Assignment G₁ G₂} (hx : IsF1Feasible x) :
    IsEditPath G₁ G₂
      (by
        classical
        exact (@Finset.univ (EditOp G₁ G₂) (Fintype.ofFinite _)).filter fun o ↦
          match o with
          | .substVertex i k => x.y i k = 1
          | .delVertex i => x.a i = 1
          | .insVertex k => x.g k = 1
          | .substEdge e₁ e₂ => x.z e₁ e₂ = 1
          | .delEdge e₁ => x.b e₁ = 1
          | .insEdge e₂ => x.h e₂ = 1) := by
  classical
  have hmem : ∀ o : EditOp G₁ G₂,
      o ∈ ((@Finset.univ (EditOp G₁ G₂) (Fintype.ofFinite _)).filter fun o ↦
        match o with
        | .substVertex i k => x.y i k = 1
        | .delVertex i => x.a i = 1
        | .insVertex k => x.g k = 1
        | .substEdge e₁ e₂ => x.z e₁ e₂ = 1
        | .delEdge e₁ => x.b e₁ = 1
        | .insEdge e₂ => x.h e₂ = 1) ↔
        match o with
        | .substVertex i k => x.y i k = 1
        | .delVertex i => x.a i = 1
        | .insVertex k => x.g k = 1
        | .substEdge e₁ e₂ => x.z e₁ e₂ = 1
        | .delEdge e₁ => x.b e₁ = 1
        | .insEdge e₂ => x.h e₂ = 1 :=
    fun o ↦ by simp [Finset.mem_filter, @Finset.mem_univ _ (Fintype.ofFinite _)]
  rcases (isF1Feasible_iff x).mp hx with
    ⟨hy, hz, ha, hb, hg, hh, hsx1, hsx2, hsy1, hsy2, htop1, htop2⟩
  rw [isEditPath_iff]
  refine ⟨fun i ↦ mem_or_unique_of_binary_sum (ha i) (fun k _ ↦ hy i k) (hmem _)
      (fun k ↦ hmem _) (hsx1 i) Finset.mem_univ,
    fun k ↦ mem_or_unique_of_binary_sum (hg k) (fun i _ ↦ hy i k) (hmem _)
      (fun i ↦ hmem _) (hsx2 k) Finset.mem_univ,
    fun e₁ ↦ mem_or_unique_of_binary_sum (hb e₁) (fun e₂ _ ↦ hz e₁ e₂) (hmem _)
      (fun e₂ ↦ hmem _) (hsy1 e₁) (mem_arcFinset G₂),
    fun e₂ ↦ mem_or_unique_of_binary_sum (hh e₂) (fun e₁ _ ↦ hz e₁ e₂) (hmem _)
      (fun e₁ ↦ hmem _) (hsy2 e₂) (mem_arcFinset G₁),
    fun e₁ e₂ hsub ↦ ?_⟩
  have hz1 : x.z e₁ e₂ = 1 := (hmem _).mp hsub
  have hy1 : x.y e₁.1.1 e₂.1.1 = 1 :=
    (hy e₁.1.1 e₂.1.1).resolve_left fun h0 ↦ by linarith [htop1 e₁ e₂]
  have hy2 : x.y e₁.1.2 e₂.1.2 = 1 :=
    (hy e₁.1.2 e₂.1.2).resolve_left fun h0 ↦ by linarith [htop2 e₁ e₂]
  exact ⟨(hmem _).mpr hy1, (hmem _).mpr hy2⟩

/-- Canonical bijection between complete edit paths `IsEditPath G₁ G₂` and feasible assignments of
Model F1 (`IsF1Feasible`). -/
@[expose] noncomputable def editPathEquivF1 (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) [Fintype V₁] [Fintype V₂] :
    {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam} ≃
      {x : F1Assignment G₁ G₂ // IsF1Feasible x} where
  toFun lam :=
    ⟨{ y := Matrix.of fun i k ↦ by classical exact if EditOp.substVertex i k ∈ lam.1 then 1 else 0
       z := fun e₁ e₂ ↦ by classical exact if EditOp.substEdge e₁ e₂ ∈ lam.1 then 1 else 0
       a := fun i ↦ by classical exact if EditOp.delVertex i ∈ lam.1 then 1 else 0
       b := fun e₁ ↦ by classical exact if EditOp.delEdge e₁ ∈ lam.1 then 1 else 0
       g := fun k ↦ by classical exact if EditOp.insVertex k ∈ lam.1 then 1 else 0
       h := fun e₂ ↦ by classical exact if EditOp.insEdge e₂ ∈ lam.1 then 1 else 0 },
      isF1Feasible_of_isEditPath lam.2⟩
  invFun x :=
    ⟨by
      classical
      exact (@Finset.univ (EditOp G₁ G₂) (Fintype.ofFinite _)).filter fun o ↦
        match o with
        | .substVertex i k => x.1.y i k = 1
        | .delVertex i => x.1.a i = 1
        | .insVertex k => x.1.g k = 1
        | .substEdge e₁ e₂ => x.1.z e₁ e₂ = 1
        | .delEdge e₁ => x.1.b e₁ = 1
        | .insEdge e₂ => x.1.h e₂ = 1,
      isEditPath_of_isF1Feasible x.2⟩
  left_inv lam := by
    classical
    apply Subtype.ext; ext o
    simp only [Finset.mem_filter, @Finset.mem_univ _ (Fintype.ofFinite _), true_and]
    cases o <;> simp
  right_inv x := by
    classical
    apply Subtype.ext
    rcases (isF1Feasible_iff x.1).mp x.2 with ⟨hy, hz, ha, hb, hg, hh, _⟩
    rw [UnitCommitment.isBinaryMatrix_iff] at hy
    rw [UnitCommitment.isBinaryVec_iff] at ha hg
    ext i k
    · rcases hy i k with h | h <;> simp [h]
    · rcases hz i k with h | h <;> simp [h]
    · rcases ha i with h | h <;> simp [h]
    · rcases hb i with h | h <;> simp [h]
    · rcases hg i with h | h <;> simp [h]
    · rcases hh i with h | h <;> simp [h]

private lemma ite_one_zero_eq_one (P : Prop) {d : Decidable P} :
    (@ite ℝ P d 1 0) = 1 ↔ P := by split_ifs <;> simp_all

private lemma ite_one_zero_eq_zero (P : Prop) {d : Decidable P} :
    (@ite ℝ P d 1 0) = 0 ↔ ¬ P := by split_ifs <;> simp_all

private def editOpEquivSum {V₁ V₂ L_V L_E : Type*}
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) :
    EditOp G₁ G₂ ≃
      (V₁ × V₂) ⊕ (G₁.digraph.arcSet × G₂.digraph.arcSet) ⊕
        V₁ ⊕ V₂ ⊕ G₁.digraph.arcSet ⊕ G₂.digraph.arcSet where
  toFun
    | .substVertex i k => .inl (i, k)
    | .substEdge e₁ e₂ => .inr (.inl (e₁, e₂))
    | .delVertex i => .inr (.inr (.inl i))
    | .insVertex k => .inr (.inr (.inr (.inl k)))
    | .delEdge e₁ => .inr (.inr (.inr (.inr (.inl e₁))))
    | .insEdge e₂ => .inr (.inr (.inr (.inr (.inr e₂))))
  invFun
    | .inl (i, k) => .substVertex i k
    | .inr (.inl (e₁, e₂)) => .substEdge e₁ e₂
    | .inr (.inr (.inl i)) => .delVertex i
    | .inr (.inr (.inr (.inl k))) => .insVertex k
    | .inr (.inr (.inr (.inr (.inl e₁)))) => .delEdge e₁
    | .inr (.inr (.inr (.inr (.inr e₂)))) => .insEdge e₂
  left_inv o := by cases o <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | _ | _ <;> rfl

private lemma mem_filter_univ_iff {α : Type*} [Finite α] (P : α → Prop) (o : α) :
    (by classical exact o ∈ (@Finset.univ α (Fintype.ofFinite _)).filter P) ↔ P o := by
  classical
  simp [@Finset.mem_univ _ (Fintype.ofFinite _)]

section EditPathF1Lemmas

variable [Fintype V₁] [Fintype V₂]
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

@[simp] theorem y_editPathEquivF1_eq_one_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) (i : V₁) (k : V₂) :
    (editPathEquivF1 G₁ G₂ lam).1.y i k = 1 ↔ EditOp.substVertex i k ∈ lam.1 :=
  ite_one_zero_eq_one _

@[simp] theorem y_editPathEquivF1_eq_zero_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) (i : V₁) (k : V₂) :
    (editPathEquivF1 G₁ G₂ lam).1.y i k = 0 ↔ EditOp.substVertex i k ∉ lam.1 :=
  ite_one_zero_eq_zero _

@[simp] theorem z_editPathEquivF1_eq_one_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam})
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    (editPathEquivF1 G₁ G₂ lam).1.z e₁ e₂ = 1 ↔ EditOp.substEdge e₁ e₂ ∈ lam.1 :=
  ite_one_zero_eq_one _

@[simp] theorem z_editPathEquivF1_eq_zero_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam})
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    (editPathEquivF1 G₁ G₂ lam).1.z e₁ e₂ = 0 ↔ EditOp.substEdge e₁ e₂ ∉ lam.1 :=
  ite_one_zero_eq_zero _

@[simp] theorem a_editPathEquivF1_eq_one_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) (i : V₁) :
    (editPathEquivF1 G₁ G₂ lam).1.a i = 1 ↔ EditOp.delVertex i ∈ lam.1 :=
  ite_one_zero_eq_one _

@[simp] theorem b_editPathEquivF1_eq_one_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam})
    (e₁ : G₁.digraph.arcSet) :
    (editPathEquivF1 G₁ G₂ lam).1.b e₁ = 1 ↔ EditOp.delEdge e₁ ∈ lam.1 :=
  ite_one_zero_eq_one _

@[simp] theorem g_editPathEquivF1_eq_one_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) (k : V₂) :
    (editPathEquivF1 G₁ G₂ lam).1.g k = 1 ↔ EditOp.insVertex k ∈ lam.1 :=
  ite_one_zero_eq_one _

@[simp] theorem h_editPathEquivF1_eq_one_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam})
    (e₂ : G₂.digraph.arcSet) :
    (editPathEquivF1 G₁ G₂ lam).1.h e₂ = 1 ↔ EditOp.insEdge e₂ ∈ lam.1 :=
  ite_one_zero_eq_one _

@[simp] theorem substVertex_mem_editPathEquivF1_symm
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) (i : V₁) (k : V₂) :
    EditOp.substVertex i k ∈ ((editPathEquivF1 G₁ G₂).symm x).1 ↔ x.1.y i k = 1 :=
  mem_filter_univ_iff _ _

@[simp] theorem substEdge_mem_editPathEquivF1_symm
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x})
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    EditOp.substEdge e₁ e₂ ∈ ((editPathEquivF1 G₁ G₂).symm x).1 ↔ x.1.z e₁ e₂ = 1 :=
  mem_filter_univ_iff _ _

@[simp] theorem delVertex_mem_editPathEquivF1_symm
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) (i : V₁) :
    EditOp.delVertex i ∈ ((editPathEquivF1 G₁ G₂).symm x).1 ↔ x.1.a i = 1 :=
  mem_filter_univ_iff _ _

@[simp] theorem delEdge_mem_editPathEquivF1_symm
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) (e₁ : G₁.digraph.arcSet) :
    EditOp.delEdge e₁ ∈ ((editPathEquivF1 G₁ G₂).symm x).1 ↔ x.1.b e₁ = 1 :=
  mem_filter_univ_iff _ _

@[simp] theorem insVertex_mem_editPathEquivF1_symm
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) (k : V₂) :
    EditOp.insVertex k ∈ ((editPathEquivF1 G₁ G₂).symm x).1 ↔ x.1.g k = 1 :=
  mem_filter_univ_iff _ _

@[simp] theorem insEdge_mem_editPathEquivF1_symm
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) (e₂ : G₂.digraph.arcSet) :
    EditOp.insEdge e₂ ∈ ((editPathEquivF1 G₁ G₂).symm x).1 ↔ x.1.h e₂ = 1 :=
  mem_filter_univ_iff _ _

/-- `editPathEquivF1` preserves costs: the F1 objective of `(editPathEquivF1 G₁ G₂ lam).1`
equals `editPathCost c lam.1`. -/
@[simp]
theorem f1Cost_editPathEquivF1 (c : EditCost G₁ G₂)
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) :
    f1Cost c (editPathEquivF1 G₁ G₂ lam).1 = editPathCost c lam.1 := by
  classical
  let U : Finset (EditOp G₁ G₂) := @Finset.univ (EditOp G₁ G₂) (Fintype.ofFinite _)
  let tSum : Finset ((V₁ × V₂) ⊕ (G₁.digraph.arcSet × G₂.digraph.arcSet) ⊕
      V₁ ⊕ V₂ ⊕ G₁.digraph.arcSet ⊕ G₂.digraph.arcSet) :=
    (Finset.univ : Finset (V₁ × V₂)).disjSum
      ((G₁.arcFinset ×ˢ G₂.arcFinset).disjSum
        (Finset.univ.disjSum (Finset.univ.disjSum (G₁.arcFinset.disjSum G₂.arcFinset))))
  have hlam : editPathCost c lam.1 = ∑ o ∈ U, if o ∈ lam.1 then c.eval o else 0 := by
    rw [editPathCost_def, ← Finset.sum_filter]; congr 1; ext o; simp [U]
  have heqv : (∑ o ∈ U, if o ∈ lam.1 then c.eval o else 0) =
      ∑ q ∈ tSum, if (editOpEquivSum G₁ G₂).symm q ∈ lam.1 then
        c.eval ((editOpEquivSum G₁ G₂).symm q) else 0 :=
    Finset.sum_equiv (editOpEquivSum G₁ G₂)
      (fun o ↦ by cases o <;> simp [U, tSum, @Finset.mem_univ _ (Fintype.ofFinite _),
        mem_arcFinset, editOpEquivSum]) (fun _ _ ↦ by simp)
  simp only [tSum, Finset.sum_disjSum, Fintype.sum_prod_type, Finset.sum_product,
    editOpEquivSum, Equiv.coe_fn_symm_mk] at heqv
  have hVS : (∑ i : V₁, ∑ k : V₂, if EditOp.substVertex i k ∈ lam.1 then
        c.eval (EditOp.substVertex i k) else 0) =
      ∑ i : V₁, ∑ k : V₂, c.vertexSubst i k * (editPathEquivF1 G₁ G₂ lam).1.y i k :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases hp : EditOp.substVertex i k ∈ lam.1
      · simp [hp, (y_editPathEquivF1_eq_one_iff lam i k).mpr hp, EditCost.eval_substVertex]
      · simp [hp, (y_editPathEquivF1_eq_zero_iff lam i k).mpr hp]
  have hES : (∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset, if EditOp.substEdge e₁ e₂ ∈ lam.1 then
        c.eval (EditOp.substEdge e₁ e₂) else 0) =
      ∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset,
        c.edgeSubst e₁ e₂ * (editPathEquivF1 G₁ G₂ lam).1.z e₁ e₂ :=
    Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ by
      by_cases hp : EditOp.substEdge e₁ e₂ ∈ lam.1
      · simp [hp, (z_editPathEquivF1_eq_one_iff lam e₁ e₂).mpr hp, EditCost.eval_substEdge]
      · simp [hp, (z_editPathEquivF1_eq_zero_iff lam e₁ e₂).mpr hp]
  have hVD : (∑ i : V₁, if EditOp.delVertex i ∈ lam.1 then
        c.eval (EditOp.delVertex i) else 0) =
      ∑ i : V₁, c.vertexDel i * (editPathEquivF1 G₁ G₂ lam).1.a i :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hp : EditOp.delVertex i ∈ lam.1
      · simp [hp, (a_editPathEquivF1_eq_one_iff lam i).mpr hp, EditCost.eval_delVertex]
      · simp [hp, show (editPathEquivF1 G₁ G₂ lam).1.a i = 0 from (ite_one_zero_eq_zero _).mpr hp]
  have hVI : (∑ k : V₂, if EditOp.insVertex k ∈ lam.1 then
        c.eval (EditOp.insVertex k) else 0) =
      ∑ k : V₂, c.vertexIns k * (editPathEquivF1 G₁ G₂ lam).1.g k :=
    Finset.sum_congr rfl fun k _ ↦ by
      by_cases hp : EditOp.insVertex k ∈ lam.1
      · simp [hp, (g_editPathEquivF1_eq_one_iff lam k).mpr hp, EditCost.eval_insVertex]
      · simp [hp, show (editPathEquivF1 G₁ G₂ lam).1.g k = 0 from (ite_one_zero_eq_zero _).mpr hp]
  have hED : (∑ e₁ ∈ G₁.arcFinset, if EditOp.delEdge e₁ ∈ lam.1 then
        c.eval (EditOp.delEdge e₁) else 0) =
      ∑ e₁ ∈ G₁.arcFinset, c.edgeDel e₁ * (editPathEquivF1 G₁ G₂ lam).1.b e₁ :=
    Finset.sum_congr rfl fun e₁ _ ↦ by
      by_cases hp : EditOp.delEdge e₁ ∈ lam.1
      · simp [hp, (b_editPathEquivF1_eq_one_iff lam e₁).mpr hp, EditCost.eval_delEdge]
      · simp [hp, show (editPathEquivF1 G₁ G₂ lam).1.b e₁ = 0 from (ite_one_zero_eq_zero _).mpr hp]
  have hEI : (∑ e₂ ∈ G₂.arcFinset, if EditOp.insEdge e₂ ∈ lam.1 then
        c.eval (EditOp.insEdge e₂) else 0) =
      ∑ e₂ ∈ G₂.arcFinset, c.edgeIns e₂ * (editPathEquivF1 G₁ G₂ lam).1.h e₂ :=
    Finset.sum_congr rfl fun e₂ _ ↦ by
      by_cases hp : EditOp.insEdge e₂ ∈ lam.1
      · simp [hp, (h_editPathEquivF1_eq_one_iff lam e₂).mpr hp, EditCost.eval_insEdge]
      · simp [hp, show (editPathEquivF1 G₁ G₂ lam).1.h e₂ = 0 from (ite_one_zero_eq_zero _).mpr hp]
  have hsum := congrArg₂ (· + ·) hVS (congrArg₂ (· + ·) hES
    (congrArg₂ (· + ·) hVD (congrArg₂ (· + ·) hVI (congrArg₂ (· + ·) hED hEI))))
  have htot := (hlam.trans heqv).trans hsum
  rw [f1Cost_def]
  linarith [htot]

/-- `(editPathEquivF1 G₁ G₂).symm` preserves costs: the edit-path cost of
`((editPathEquivF1 G₁ G₂).symm x).1` equals `f1Cost c x.1`. -/
@[simp]
theorem editPathCost_editPathEquivF1_symm (c : EditCost G₁ G₂)
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) :
    editPathCost c ((editPathEquivF1 G₁ G₂).symm x).1 = f1Cost c x.1 := by
  have h := f1Cost_editPathEquivF1 c ((editPathEquivF1 G₁ G₂).symm x)
  rw [(editPathEquivF1 G₁ G₂).apply_symm_apply x] at h
  exact h.symm

/-- The minimum objective value of Model F1 equals the Graph Edit Distance `graphEditDistance c`.
-/
theorem minF1Cost_eq_graphEditDistance (c : EditCost G₁ G₂) :
    minF1Cost c = graphEditDistance c := by
  refine le_antisymm ?_ ?_
  · exact le_graphEditDistance c fun lam hlam ↦
      (minF1Cost_le c (editPathEquivF1 G₁ G₂ ⟨lam, hlam⟩).2).trans_eq
        (f1Cost_editPathEquivF1 c ⟨lam, hlam⟩)
  · exact le_minF1Cost c fun x hx ↦
      (graphEditDistance_le c ((editPathEquivF1 G₁ G₂).symm ⟨x, hx⟩).2).trans_eq
        (editPathCost_editPathEquivF1_symm c ⟨x, hx⟩)

/-- A complete edit path `lam` is optimal if and only if its F1 image `(editPathEquivF1 G₁ G₂
lam).1` is F1-optimal. -/
theorem isF1Optimal_editPathEquivF1_iff (c : EditCost G₁ G₂)
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) :
    IsF1Optimal c (editPathEquivF1 G₁ G₂ lam).1 ↔ IsOptimalEditPath c lam.1 := by
  rw [isF1Optimal_iff_f1Cost_eq_minF1Cost, isOptimalEditPath_iff_cost_eq_ged,
    f1Cost_editPathEquivF1, minF1Cost_eq_graphEditDistance]
  exact ⟨fun h ↦ ⟨lam.2, h.2⟩, fun h ↦ ⟨(editPathEquivF1 G₁ G₂ lam).2, h.2⟩⟩

/-- An F1-feasible assignment `x` is F1-optimal if and only if its corresponding edit path
`((editPathEquivF1 G₁ G₂).symm x).1` is optimal. -/
theorem isOptimalEditPath_editPathEquivF1_symm_iff (c : EditCost G₁ G₂)
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) :
    IsOptimalEditPath c ((editPathEquivF1 G₁ G₂).symm x).1 ↔ IsF1Optimal c x.1 := by
  rw [isOptimalEditPath_iff_cost_eq_ged, isF1Optimal_iff_f1Cost_eq_minF1Cost,
    editPathCost_editPathEquivF1_symm, minF1Cost_eq_graphEditDistance]
  exact ⟨fun h ↦ ⟨x.2, h.2⟩, fun h ↦ ⟨((editPathEquivF1 G₁ G₂).symm x).2, h.2⟩⟩

end EditPathF1Lemmas

end EditPathF1Equiv

end AttributedGraph

end Papers.arxiv_2104_06186
