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

public import Papers.arxiv_2104_06186.ModelF1

/-!
# Integer Linear Programming Formulation F2 for Graph Edit Distance

Formalization of Section 4 (Model `F2` / Model 2, Eq. `(10)`,
Eqs. `(13a)`–`(13g)`) of `arXiv:2104.06186v2`, establishing the reduced binary integer
linear programming formulation `F2` for the Graph Edit Distance (GED) problem and proving its exact
equivalence (solution-set bijections and objective preservation) with Model `F1` and complete graph
edit paths, including the Discrepancy 2 endpoint-filter refinement on
Eqs. `(13d)`–`(13e)`.

## Main declarations

All declarations live under `Papers.arxiv_2104_06186.AttributedGraph`:

- **Zero assignment and Model F2**: `F2Assignment.instZero`, `F2Assignment.zero_def`,
  `F2Assignment.zero_y`, `F2Assignment.zero_z`, `gedGamma`, `gedGamma_def`,
  `gedGamma_eq_editPathCost_trivialEditPath`, `gedGamma_nonneg`, `f2Cost`, `f2Cost_def`,
  `f1Cost_eq_f2Cost_toF2Assignment`, `IsF2Feasible`, `isF2Feasible_def`, `isF2Feasible_iff`,
  `IsF2Feasible.isMatchingFeasible`, `IsF2Feasible.z_binary`, `IsF2Feasible.z_nonneg`,
  `IsF2Feasible.z_le_one`, `IsF2Feasible.z_sum_head_le`, `IsF2Feasible.z_sum_tail_le`,
  `IsF2Feasible.z_le_y_head`, `IsF2Feasible.z_le_y_tail`, `IsF2Feasible.sum_z_right_le_one`,
  `IsF2Feasible.sum_z_left_le_one`, `zero_isF2Feasible`, `finite_isF2Feasible`, `IsF2Optimal`,
  `isF2Optimal_def`, `isF2Optimal_iff`, `minF2Cost`, `minF2Cost_def`, `f2Cost_image_nonempty`,
  `f2Cost_image_bddBelow`, `exists_isF2Optimal`, `minF2Cost_le`, `le_minF2Cost`,
  `isF2Optimal_iff_f2Cost_eq_minF2Cost`, `exists_f2Cost_eq_minF2Cost`.
- **F1 to F2 equivalence**: `toF2Assignment_isF2Feasible`, `isF1Feasible_of_isF2Feasible`,
  `f1EquivF2`, `f1EquivF2_apply_y`, `f1EquivF2_apply_z`, `f1EquivF2_symm_y`, `f1EquivF2_symm_z`,
  `toF2Assignment_f1EquivF2_symm`, `f2Cost_f1EquivF2`, `f1Cost_f1EquivF2_symm`,
  `minF2Cost_eq_minF1Cost`, `minF2Cost_eq_graphEditDistance`, `isF2Optimal_f1EquivF2_iff`,
  `isF1Optimal_f1EquivF2_symm_iff`.
- **Edit-path to F2 equivalence**: `editPathEquivF2`, `y_editPathEquivF2_eq_one_iff`,
  `y_editPathEquivF2_eq_zero_iff`, `z_editPathEquivF2_eq_one_iff`,
  `z_editPathEquivF2_eq_zero_iff`, `substVertex_mem_editPathEquivF2_symm`,
  `substEdge_mem_editPathEquivF2_symm`, `f2Cost_editPathEquivF2`,
  `editPathCost_editPathEquivF2_symm`, `isF2Optimal_editPathEquivF2_iff`,
  `isOptimalEditPath_editPathEquivF2_symm_iff`.

## Source correspondence

- `elsarticle-template-1-num.tex` (Section 4):
  - Eq. `(10)`: `gedGamma`, `f2Cost`, `f1Cost_eq_f2Cost_toF2Assignment`.
  - Model 2, Eqs. `(13a)`–`(13g)`: `IsF2Feasible`, `IsF2Optimal`, `minF2Cost`,
    `f1EquivF2`, `minF2Cost_eq_minF1Cost`, `minF2Cost_eq_graphEditDistance`, `editPathEquivF2`.

## Formalization notes

- In `elsarticle-template-1-num.tex` (Section 4, Model `F2`,
  Model 2), constraints `(13d)` and `(13e)` write
  `\sum_{e_{kl} \in E_2} z_{ij,kl} \le y_{i,k}` for all `v_k \in V_2, e_{ij} \in E_1` and
  `\sum_{e_{kl} \in E_2} z_{ij,kl} \le y_{j,l}` for all `v_l \in V_2, e_{ij} \in E_1`, omitting
  the restriction of the summation index `e_{kl} \in E_2` to arcs with head `v_k` in
  `(13d)` and tail `v_l` in `(13e)` needed to aggregate the topological
  constraints `(7)`–`(8)`. Without those endpoint filters,
  whenever `|V_2| \ge 2` the assignment constraints `(13b)` force `y_{i,k} = 0` for some
  `v_k \in V_2`, forcing `z_{ij,kl} = 0` for all arc pairs. Accordingly, `IsF2Feasible` restricts
  the sums to `e₂.1.1 = k` and `e₂.1.2 = l`, from which the edge-degree bounds
  `∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ 1` and `∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂ ≤ 1` are proved
  (`IsF2Feasible.sum_z_right_le_one`, `IsF2Feasible.sum_z_left_le_one`).
-/

public section

namespace Papers.arxiv_2104_06186

open Finset PaperLib

namespace AttributedGraph

/-! ### Model F2: reduced variable bundle, linear objective, constraints, and minimization -/

namespace F2Assignment

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Zero assignment `(0, 0)` in `F2Assignment G₁ G₂`. -/
scoped instance instZero : Zero (F2Assignment G₁ G₂) := ⟨⟨0, 0⟩⟩

/-- Definitional unfolding of `0 : F2Assignment G₁ G₂`. -/
lemma zero_def : (0 : F2Assignment G₁ G₂) = ⟨0, 0⟩ := rfl

/-- The vertex assignment matrix of `0 : F2Assignment G₁ G₂` is `0`. -/
@[simp, grind =]
theorem zero_y : (0 : F2Assignment G₁ G₂).y = 0 := rfl

/-- The edge substitution entries of `0 : F2Assignment G₁ G₂` are `0`. -/
@[simp, grind =]
theorem zero_z : (0 : F2Assignment G₁ G₂).z = 0 := rfl

end F2Assignment

open scoped F2Assignment

section ModelF2

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

private lemma finite_binary_fun {α : Type*} [Finite α] :
    {f : α → ℝ | ∀ a, f a = 0 ∨ f a = 1}.Finite := by
  have hS01 : ({0, 1} : Set ℝ).Finite := (Set.finite_singleton (1 : ℝ)).insert 0
  have hEq : {f : α → ℝ | ∀ a, f a = 0 ∨ f a = 1} = {f | ∀ a, f a ∈ ({0, 1} : Set ℝ)} := by
    ext f; simp
  rw [hEq]
  exact Set.Finite.pi' fun _ ↦ hS01

private lemma finite_binary_fun2 {α β : Type*} [Finite α] [Finite β] :
    {z : α → β → ℝ | ∀ a b, z a b = 0 ∨ z a b = 1}.Finite := by
  have hEq : {z : α → β → ℝ | ∀ a b, z a b = 0 ∨ z a b = 1} =
      {z | ∀ a, z a ∈ {f : β → ℝ | ∀ b, f b = 0 ∨ f b = 1}} := by
    ext z; simp
  rw [hEq]
  exact Set.Finite.pi' fun _ ↦ finite_binary_fun

/-- Constant term `Γ` in the reduced Model F2 objective, equal to the cost of deleting every
vertex and arc of `G₁` and inserting every vertex and arc of `G₂`. -/
@[expose] noncomputable def gedGamma [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) : ℝ :=
  ∑ i : V₁, c.vertexDel i + ∑ k : V₂, c.vertexIns k +
    ∑ e₁ ∈ G₁.arcFinset, c.edgeDel e₁ + ∑ e₂ ∈ G₂.arcFinset, c.edgeIns e₂

/-- Definitional unfolding of `gedGamma`. -/
lemma gedGamma_def [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    gedGamma c =
      ∑ i : V₁, c.vertexDel i + ∑ k : V₂, c.vertexIns k +
        ∑ e₁ ∈ G₁.arcFinset, c.edgeDel e₁ + ∑ e₂ ∈ G₂.arcFinset, c.edgeIns e₂ :=
  rfl

/-- `gedGamma c` equals the edit-path cost of the trivial all-delete/all-insert edit path. -/
theorem gedGamma_eq_editPathCost_trivialEditPath [Fintype V₁] [Fintype V₂]
    (c : EditCost G₁ G₂) :
    gedGamma c = editPathCost c (trivialEditPath G₁ G₂) :=
  (editPathCost_trivialEditPath c).symm

/-- For nonnegative edit costs, `gedGamma c` is nonnegative. -/
theorem gedGamma_nonneg [Fintype V₁] [Fintype V₂] {c : EditCost G₁ G₂} (hc : c.IsNonneg) :
    0 ≤ gedGamma c := by
  rw [gedGamma_eq_editPathCost_trivialEditPath]
  exact editPathCost_nonneg hc _

/-- Linear objective function `C'(y, z)` of Model F2 under edit cost `c`, obtained by expressing
deletions and insertions in terms of `y`, `z`, and `gedGamma c`. -/
@[expose] noncomputable def f2Cost [Fintype V₁] [Fintype V₂]
    (c : EditCost G₁ G₂) (x : F2Assignment G₁ G₂) : ℝ :=
  gedGamma c +
    (∑ i : V₁, ∑ k : V₂, (c.vertexSubst i k - c.vertexDel i - c.vertexIns k) * x.y i k) +
    (∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset,
      (c.edgeSubst e₁ e₂ - c.edgeDel e₁ - c.edgeIns e₂) * x.z e₁ e₂)

/-- Definitional unfolding of `f2Cost`. -/
lemma f2Cost_def [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) (x : F2Assignment G₁ G₂) :
    f2Cost c x =
      gedGamma c +
        (∑ i : V₁, ∑ k : V₂, (c.vertexSubst i k - c.vertexDel i - c.vertexIns k) * x.y i k) +
        (∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset,
          (c.edgeSubst e₁ e₂ - c.edgeDel e₁ - c.edgeIns e₂) * x.z e₁ e₂) :=
  rfl

/-- On any F1-feasible assignment `x`, the F1 objective `f1Cost c x` equals the reduced F2
objective `f2Cost c x.toF2Assignment`. -/
theorem f1Cost_eq_f2Cost_toF2Assignment [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂)
    {x : F1Assignment G₁ G₂} (hx : IsF1Feasible x) :
    f1Cost c x = f2Cost c x.toF2Assignment := by
  rw [f1Cost_def, f2Cost_def, gedGamma_def, F1Assignment.toF2Assignment_y,
    F1Assignment.toF2Assignment_z]
  simp only [hx.a_eq, hx.g_eq, hx.b_eq, hx.h_eq, mul_sub, mul_one, Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib]
  have hc1 : (∑ k : V₂, ∑ i : V₁, c.vertexIns k * x.y i k) =
      ∑ i : V₁, ∑ k : V₂, c.vertexIns k * x.y i k := Finset.sum_comm
  have hc2 : (∑ e₂ ∈ G₂.arcFinset, ∑ e₁ ∈ G₁.arcFinset, c.edgeIns e₂ * x.z e₁ e₂) =
      ∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset, c.edgeIns e₂ * x.z e₁ e₂ := Finset.sum_comm
  rw [hc1, hc2]
  ring

/-- Feasibility predicate for Model F2 on `(y, z)`: vertex matching feasibility on `x.y`,
`{0, 1}`-binarity of `x.z`, and topological head/tail arc-sum inequalities
`∑_{e₂ ∈ G₂.arcFinset, e₂.1.1 = k} x.z e₁ e₂ ≤ x.y e₁.1.1 k` and
`∑_{e₂ ∈ G₂.arcFinset, e₂.1.2 = l} x.z e₁ e₂ ≤ x.y e₁.1.2 l`. -/
@[expose] def IsF2Feasible [Fintype V₁] [Fintype V₂] (x : F2Assignment G₁ G₂) : Prop :=
  IsMatchingFeasible x.y ∧
    (∀ e₁ e₂, x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1) ∧
    (∀ (e₁ : G₁.digraph.arcSet) (k : V₂),
      (by classical exact ∑ e₂ ∈ G₂.arcFinset with e₂.1.1 = k, x.z e₁ e₂) ≤ x.y e₁.1.1 k) ∧
    (∀ (e₁ : G₁.digraph.arcSet) (l : V₂),
      (by classical exact ∑ e₂ ∈ G₂.arcFinset with e₂.1.2 = l, x.z e₁ e₂) ≤ x.y e₁.1.2 l)

/-- Definitional unfolding of `IsF2Feasible`. -/
lemma isF2Feasible_def [Fintype V₁] [Fintype V₂] (x : F2Assignment G₁ G₂) :
    IsF2Feasible x =
      (IsMatchingFeasible x.y ∧
        (∀ e₁ e₂, x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1) ∧
        (∀ (e₁ : G₁.digraph.arcSet) (k : V₂),
          (by classical exact ∑ e₂ ∈ G₂.arcFinset with e₂.1.1 = k, x.z e₁ e₂) ≤ x.y e₁.1.1 k) ∧
        (∀ (e₁ : G₁.digraph.arcSet) (l : V₂),
          (by classical exact ∑ e₂ ∈ G₂.arcFinset with e₂.1.2 = l, x.z e₁ e₂) ≤ x.y e₁.1.2 l)) :=
  rfl

/-- Equivalence characterization of `IsF2Feasible`. -/
@[grind =]
theorem isF2Feasible_iff [Fintype V₁] [Fintype V₂] (x : F2Assignment G₁ G₂) :
    IsF2Feasible x ↔
      IsMatchingFeasible x.y ∧
        (∀ e₁ e₂, x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1) ∧
        (∀ (e₁ : G₁.digraph.arcSet) (k : V₂),
          (by classical exact ∑ e₂ ∈ G₂.arcFinset with e₂.1.1 = k, x.z e₁ e₂) ≤ x.y e₁.1.1 k) ∧
        (∀ (e₁ : G₁.digraph.arcSet) (l : V₂),
          (by classical exact ∑ e₂ ∈ G₂.arcFinset with e₂.1.2 = l, x.z e₁ e₂) ≤ x.y e₁.1.2 l) := by
  rw [isF2Feasible_def x]

private lemma unique_of_binary_sum_le_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) (hsum : ∑ a ∈ s, f a ≤ 1)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (hf₁ : f a₁ = 1) (hf₂ : f a₂ = 1) :
    a₁ = a₂ := by
  classical
  by_contra hne
  have hnonneg : ∀ a ∈ s, 0 ≤ f a := fun a ha ↦ by rcases hf a ha with h0 | h1 <;> linarith
  have hsub : ({a₁, a₂} : Finset α) ⊆ s := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hle : f a₁ + f a₂ ≤ ∑ a ∈ s, f a :=
    (Finset.sum_pair (f := f) hne).symm ▸
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ hnonneg a ha
  linarith

private lemma binary_sum_le_one_of_pairwise {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1)
    (huniq : ∀ a₁ ∈ s, ∀ a₂ ∈ s, f a₁ = 1 → f a₂ = 1 → a₁ = a₂) :
    ∑ a ∈ s, f a ≤ 1 := by
  by_cases hex : ∃ a₀ ∈ s, f a₀ = 1
  · obtain ⟨a₀, ha₀, hfa₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · linarith
    · intro a ha hne
      exact (hf a ha).resolve_right fun h1 ↦ hne (huniq a ha a₀ ha₀ h1 hfa₀)
    · intro hnot; exact False.elim (hnot ha₀)
  · push Not at hex
    have hz : ∑ a ∈ s, f a = 0 := Finset.sum_eq_zero fun a ha ↦ (hf a ha).resolve_right (hex a ha)
    linarith

namespace IsF2Feasible

variable [Fintype V₁] [Fintype V₂] {x : F2Assignment G₁ G₂}

/-- The vertex assignment matrix `x.y` of an F2-feasible assignment is matching feasible. -/
theorem isMatchingFeasible (hx : IsF2Feasible x) : IsMatchingFeasible x.y :=
  ((isF2Feasible_iff x).mp hx).1

/-- Every edge substitution entry `x.z e₁ e₂` of an F2-feasible assignment is `0` or `1`. -/
theorem z_binary (hx : IsF2Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1 :=
  ((isF2Feasible_iff x).mp hx).2.1 e₁ e₂

/-- Every edge substitution entry `x.z e₁ e₂` of an F2-feasible assignment is nonnegative. -/
theorem z_nonneg (hx : IsF2Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    0 ≤ x.z e₁ e₂ := by
  rcases hx.z_binary e₁ e₂ with h0 | h1 <;> linarith

/-- Every edge substitution entry `x.z e₁ e₂` of an F2-feasible assignment is at most `1`. -/
theorem z_le_one (hx : IsF2Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    x.z e₁ e₂ ≤ 1 := by
  rcases hx.z_binary e₁ e₂ with h0 | h1 <;> linarith

/-- Topological head-vertex arc-sum inequality
`∑_{e₂ ∈ G₂.arcFinset, e₂.1.1 = k} x.z e₁ e₂ ≤ x.y e₁.1.1 k` for an F2-feasible assignment. -/
theorem z_sum_head_le (hx : IsF2Feasible x) (e₁ : G₁.digraph.arcSet) (k : V₂) :
    (by classical exact ∑ e₂ ∈ G₂.arcFinset with e₂.1.1 = k, x.z e₁ e₂) ≤ x.y e₁.1.1 k :=
  ((isF2Feasible_iff x).mp hx).2.2.1 e₁ k

/-- Topological tail-vertex arc-sum inequality
`∑_{e₂ ∈ G₂.arcFinset, e₂.1.2 = l} x.z e₁ e₂ ≤ x.y e₁.1.2 l` for an F2-feasible assignment. -/
theorem z_sum_tail_le (hx : IsF2Feasible x) (e₁ : G₁.digraph.arcSet) (l : V₂) :
    (by classical exact ∑ e₂ ∈ G₂.arcFinset with e₂.1.2 = l, x.z e₁ e₂) ≤ x.y e₁.1.2 l :=
  ((isF2Feasible_iff x).mp hx).2.2.2 e₁ l

/-- Pointwise topological head-vertex bound `x.z e₁ e₂ ≤ x.y e₁.1.1 e₂.1.1` for an F2-feasible
assignment `x`. -/
theorem z_le_y_head (hx : IsF2Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    x.z e₁ e₂ ≤ x.y e₁.1.1 e₂.1.1 := by
  classical
  have hle := Finset.single_le_sum (s := G₂.arcFinset.filter fun e₂' ↦ e₂'.1.1 = e₂.1.1)
    (f := fun e₂' ↦ x.z e₁ e₂') (fun e₂' _ ↦ hx.z_nonneg e₁ e₂')
    (Finset.mem_filter.mpr ⟨mem_arcFinset G₂ e₂, rfl⟩)
  have hsum := hx.z_sum_head_le e₁ e₂.1.1
  have heq : (∑ e₂' ∈ G₂.arcFinset with e₂'.1.1 = e₂.1.1, x.z e₁ e₂') =
      by classical exact ∑ e₂' ∈ G₂.arcFinset with e₂'.1.1 = e₂.1.1, x.z e₁ e₂' := by
    simp only [Finset.sum_filter]
  linarith

/-- Pointwise topological tail-vertex bound `x.z e₁ e₂ ≤ x.y e₁.1.2 e₂.1.2` for an F2-feasible
assignment `x`. -/
theorem z_le_y_tail (hx : IsF2Feasible x) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    x.z e₁ e₂ ≤ x.y e₁.1.2 e₂.1.2 := by
  classical
  have hle := Finset.single_le_sum (s := G₂.arcFinset.filter fun e₂' ↦ e₂'.1.2 = e₂.1.2)
    (f := fun e₂' ↦ x.z e₁ e₂') (fun e₂' _ ↦ hx.z_nonneg e₁ e₂')
    (Finset.mem_filter.mpr ⟨mem_arcFinset G₂ e₂, rfl⟩)
  have hsum := hx.z_sum_tail_le e₁ e₂.1.2
  have heq : (∑ e₂' ∈ G₂.arcFinset with e₂'.1.2 = e₂.1.2, x.z e₁ e₂') =
      by classical exact ∑ e₂' ∈ G₂.arcFinset with e₂'.1.2 = e₂.1.2, x.z e₁ e₂' := by
    simp only [Finset.sum_filter]
  linarith

/-- Redundant source-arc degree bound `∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ 1` in Model F2. -/
theorem sum_z_right_le_one (hx : IsF2Feasible x) (e₁ : G₁.digraph.arcSet) :
    ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ 1 := by
  refine binary_sum_le_one_of_pairwise (fun e₂ _ ↦ hx.z_binary e₁ e₂) fun e₂ _ e₂' _ h1 h2 ↦ ?_
  have hy := hx.isMatchingFeasible
  have h11 : x.y e₁.1.1 e₂.1.1 = 1 :=
    le_antisymm (hy.le_one _ _) (by linarith [hx.z_le_y_head e₁ e₂])
  have h11' : x.y e₁.1.1 e₂'.1.1 = 1 :=
    le_antisymm (hy.le_one _ _) (by linarith [hx.z_le_y_head e₁ e₂'])
  have h12 : x.y e₁.1.2 e₂.1.2 = 1 :=
    le_antisymm (hy.le_one _ _) (by linarith [hx.z_le_y_tail e₁ e₂])
  have h12' : x.y e₁.1.2 e₂'.1.2 = 1 :=
    le_antisymm (hy.le_one _ _) (by linarith [hx.z_le_y_tail e₁ e₂'])
  exact Subtype.ext (Prod.ext
    (unique_of_binary_sum_le_one (fun k _ ↦ hy.isBinaryMatrix e₁.1.1 k)
      (by simpa [UnitCommitment.rowSum_apply] using hy.rowSum_le_one e₁.1.1)
      (Finset.mem_univ _) (Finset.mem_univ _) h11 h11')
    (unique_of_binary_sum_le_one (fun k _ ↦ hy.isBinaryMatrix e₁.1.2 k)
      (by simpa [UnitCommitment.rowSum_apply] using hy.rowSum_le_one e₁.1.2)
      (Finset.mem_univ _) (Finset.mem_univ _) h12 h12'))

/-- Redundant target-arc degree bound `∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂ ≤ 1` in Model F2. -/
theorem sum_z_left_le_one (hx : IsF2Feasible x) (e₂ : G₂.digraph.arcSet) :
    ∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂ ≤ 1 := by
  refine binary_sum_le_one_of_pairwise (fun e₁ _ ↦ hx.z_binary e₁ e₂) fun e₁ _ e₁' _ h1 h2 ↦ ?_
  have hy := hx.isMatchingFeasible
  have h11 : x.y e₁.1.1 e₂.1.1 = 1 :=
    le_antisymm (hy.le_one _ _) (by linarith [hx.z_le_y_head e₁ e₂])
  have h11' : x.y e₁'.1.1 e₂.1.1 = 1 :=
    le_antisymm (hy.le_one _ _) (by linarith [hx.z_le_y_head e₁' e₂])
  have h12 : x.y e₁.1.2 e₂.1.2 = 1 :=
    le_antisymm (hy.le_one _ _) (by linarith [hx.z_le_y_tail e₁ e₂])
  have h12' : x.y e₁'.1.2 e₂.1.2 = 1 :=
    le_antisymm (hy.le_one _ _) (by linarith [hx.z_le_y_tail e₁' e₂])
  exact Subtype.ext (Prod.ext
    (unique_of_binary_sum_le_one (fun i _ ↦ hy.isBinaryMatrix i e₂.1.1)
      (by simpa [UnitCommitment.colSum_apply] using hy.colSum_le_one e₂.1.1)
      (Finset.mem_univ _) (Finset.mem_univ _) h11 h11')
    (unique_of_binary_sum_le_one (fun i _ ↦ hy.isBinaryMatrix i e₂.1.2)
      (by simpa [UnitCommitment.colSum_apply] using hy.colSum_le_one e₂.1.2)
      (Finset.mem_univ _) (Finset.mem_univ _) h12 h12'))

end IsF2Feasible

/-- The zero assignment `(0, 0)` is F2-feasible. -/
theorem zero_isF2Feasible [Fintype V₁] [Fintype V₂] :
    IsF2Feasible (0 : F2Assignment G₁ G₂) := by
  rw [isF2Feasible_iff]
  refine ⟨zero_isMatchingFeasible, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp

/-- On finite graphs, the set of F2-feasible assignments `(y, z)` is finite. -/
theorem finite_isF2Feasible [Fintype V₁] [Fintype V₂]
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E) :
    {x : F2Assignment G₁ G₂ | IsF2Feasible x}.Finite := by
  let enc : F2Assignment G₁ G₂ → Matrix V₁ V₂ ℝ × (G₁.digraph.arcSet → G₂.digraph.arcSet → ℝ) :=
    fun x ↦ (x.y, x.z)
  have henc_inj : Function.Injective enc := fun _ _ h ↦
    F2Assignment.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
  refine Set.Finite.of_finite_image
    ((UnitCommitment.finite_isBinaryMatrix.prod finite_binary_fun2).subset ?_) henc_inj.injOn
  rintro _ ⟨x, hx, rfl⟩
  change IsF2Feasible x at hx
  exact ⟨hx.isMatchingFeasible.isBinaryMatrix, hx.z_binary⟩

/-- Predicate stating that `xStar` is an optimal solution to Model F2 under edit cost `c`. -/
@[expose]
def IsF2Optimal [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) (xStar : F2Assignment G₁ G₂) :
    Prop :=
  IsF2Feasible xStar ∧ ∀ x, IsF2Feasible x → f2Cost c xStar ≤ f2Cost c x

/-- Definitional unfolding of `IsF2Optimal`. -/
lemma isF2Optimal_def [Fintype V₁] [Fintype V₂]
    (c : EditCost G₁ G₂) (xStar : F2Assignment G₁ G₂) :
    IsF2Optimal c xStar =
      (IsF2Feasible xStar ∧ ∀ x, IsF2Feasible x → f2Cost c xStar ≤ f2Cost c x) :=
  rfl

/-- Equivalence characterization of `IsF2Optimal`. -/
@[grind =]
theorem isF2Optimal_iff [Fintype V₁] [Fintype V₂]
    (c : EditCost G₁ G₂) (xStar : F2Assignment G₁ G₂) :
    IsF2Optimal c xStar ↔
      IsF2Feasible xStar ∧ ∀ x, IsF2Feasible x → f2Cost c xStar ≤ f2Cost c x := by
  rw [isF2Optimal_def c xStar]

/-- Minimum achievable objective value of Model F2 over all F2-feasible assignments on finite
graphs `G₁` and `G₂`. -/
@[expose] noncomputable def minF2Cost [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) : ℝ :=
  sInf (f2Cost c '' {x | IsF2Feasible x})

/-- Definitional unfolding of `minF2Cost`. -/
lemma minF2Cost_def [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    minF2Cost c = sInf (f2Cost c '' {x | IsF2Feasible x}) := rfl

/-- The set of F2 objective values over feasible assignments is nonempty (witnessed by `0`). -/
theorem f2Cost_image_nonempty [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    (f2Cost c '' {x | IsF2Feasible x}).Nonempty :=
  ⟨f2Cost c 0, 0, zero_isF2Feasible, rfl⟩

/-- The set of F2 objective values over feasible assignments on finite graphs is bounded below. -/
theorem f2Cost_image_bddBelow [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    BddBelow (f2Cost c '' {x | IsF2Feasible x}) :=
  ((finite_isF2Feasible G₁ G₂).image (f2Cost c)).bddBelow

/-- Every finite pair of attributed graphs admits an F2-optimal assignment under any `EditCost`. -/
theorem exists_isF2Optimal [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    ∃ xStar, IsF2Optimal c xStar := by
  have hfin := finite_isF2Feasible G₁ G₂
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr ⟨0, zero_isF2Feasible⟩
  obtain ⟨xStar, hxStar, hmin⟩ := Finset.exists_min_image hfin.toFinset (f2Cost c) hne
  exact ⟨xStar, hfin.mem_toFinset.mp hxStar, fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx)⟩

/-- `minF2Cost c` is at most the F2 objective of any F2-feasible assignment. -/
theorem minF2Cost_le [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂)
    {x : F2Assignment G₁ G₂} (hx : IsF2Feasible x) :
    minF2Cost c ≤ f2Cost c x := by
  rw [minF2Cost_def]; exact csInf_le (f2Cost_image_bddBelow c) ⟨x, hx, rfl⟩

/-- Any lower bound on `f2Cost c x` over all F2-feasible assignments bounds `minF2Cost c` from
below. -/
theorem le_minF2Cost [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) {r : ℝ}
    (hr : ∀ x, IsF2Feasible x → r ≤ f2Cost c x) :
    r ≤ minF2Cost c := by
  rw [minF2Cost_def]; refine le_csInf (f2Cost_image_nonempty c) ?_
  rintro _ ⟨x, hx, rfl⟩; exact hr x hx

/-- An assignment `xStar` is F2-optimal if and only if it is F2-feasible and its cost equals
`minF2Cost c`. -/
theorem isF2Optimal_iff_f2Cost_eq_minF2Cost [Fintype V₁] [Fintype V₂]
    (c : EditCost G₁ G₂) (xStar : F2Assignment G₁ G₂) :
    IsF2Optimal c xStar ↔ IsF2Feasible xStar ∧ f2Cost c xStar = minF2Cost c := by
  rw [isF2Optimal_iff]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, le_antisymm (le_minF2Cost c hmin) (minF2Cost_le c hfeas)⟩,
    fun ⟨hfeas, heq⟩ ↦ ⟨hfeas, fun x hx ↦ heq ▸ minF2Cost_le c hx⟩⟩

/-- There exists an F2-feasible assignment achieving `minF2Cost c`. -/
theorem exists_f2Cost_eq_minF2Cost [Fintype V₁] [Fintype V₂] (c : EditCost G₁ G₂) :
    ∃ xStar, IsF2Feasible xStar ∧ f2Cost c xStar = minF2Cost c := by
  obtain ⟨xStar, hopt⟩ := exists_isF2Optimal c
  exact ⟨xStar, (isF2Optimal_iff_f2Cost_eq_minF2Cost c xStar).mp hopt⟩

end ModelF2

/-! ### Equivalence between Model F1, Model F2, and complete edit paths -/

section F1F2Equiv

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

private lemma f1_filter_z_sum_le_y [Fintype V₁] [Fintype V₂]
    {x : F1Assignment G₁ G₂} (hx : IsF1Feasible x) (e₁ : G₁.digraph.arcSet)
    (f : G₂.digraph.arcSet → V₂) (v : V₂) (yval : ℝ) (hy0 : 0 ≤ yval)
    (hle : ∀ e₂, f e₂ = v → x.z e₁ e₂ ≤ yval) :
    (by classical exact ∑ e₂ ∈ G₂.arcFinset with f e₂ = v, x.z e₁ e₂) ≤ yval := by
  classical
  let S := G₂.arcFinset.filter fun e₂ ↦ f e₂ = v
  have hsum : (∑ e₂ ∈ S, x.z e₁ e₂) ≤ yval := by
    by_cases hex : ∃ e₂₀ ∈ S, x.z e₁ e₂₀ = 1
    · obtain ⟨e₂₀, he₂₀, hz1⟩ := hex
      have hS_eq : (∑ e₂ ∈ S, x.z e₁ e₂) = x.z e₁ e₂₀ := by
        rw [Finset.sum_eq_single e₂₀]
        · intro e₂ he₂ hne
          exact (hx.z_binary e₁ e₂).resolve_right fun hz1' ↦ hne <|
            unique_of_binary_sum_le_one (fun e₂' _ ↦ hx.z_binary e₁ e₂')
              (hx.z_rightSum_le_one e₁) (Finset.mem_filter.mp he₂).1
              (Finset.mem_filter.mp he₂₀).1 hz1' hz1
        · intro hnot; exact False.elim (hnot he₂₀)
      exact hS_eq ▸ hle e₂₀ (Finset.mem_filter.mp he₂₀).2
    · push Not at hex
      have h0 : (∑ e₂ ∈ S, x.z e₁ e₂) = 0 :=
        Finset.sum_eq_zero fun e₂ he₂ ↦ (hx.z_binary e₁ e₂).resolve_right (hex e₂ he₂)
      linarith
  have heq : (by classical exact ∑ e₂ ∈ G₂.arcFinset with f e₂ = v, x.z e₁ e₂) =
      ∑ e₂ ∈ S, x.z e₁ e₂ := by
    simp only [S, Finset.sum_filter]
  linarith

private lemma binary_sum_zero_or_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) (hsum : ∑ a ∈ s, f a ≤ 1) :
    ∑ a ∈ s, f a = 0 ∨ ∑ a ∈ s, f a = 1 := by
  by_cases hex : ∃ a₀ ∈ s, f a₀ = 1
  · obtain ⟨a₀, ha₀, hfa₀⟩ := hex
    have hnonneg : ∀ a ∈ s, 0 ≤ f a := fun a ha ↦ by rcases hf a ha with h0 | h1 <;> linarith
    have hle : f a₀ ≤ ∑ a ∈ s, f a := Finset.single_le_sum (fun a ha ↦ hnonneg a ha) ha₀
    right; linarith
  · push Not at hex
    left; exact Finset.sum_eq_zero fun a ha ↦ (hf a ha).resolve_right (hex a ha)

/-- Projection `x.toF2Assignment` of an F1-feasible assignment `x` is F2-feasible. -/
theorem toF2Assignment_isF2Feasible [Fintype V₁] [Fintype V₂]
    {x : F1Assignment G₁ G₂} (hx : IsF1Feasible x) :
    IsF2Feasible x.toF2Assignment := by
  rw [isF2Feasible_iff]
  refine ⟨hx.isMatchingFeasible, hx.z_binary, fun e₁ k ↦ ?_, fun e₁ l ↦ ?_⟩
  · exact f1_filter_z_sum_le_y hx e₁ (fun e₂ ↦ e₂.1.1) k (x.y e₁.1.1 k)
      (hx.isMatchingFeasible.nonneg _ _) fun e₂ h ↦ by simpa [h] using hx.z_le_y_head e₁ e₂
  · exact f1_filter_z_sum_le_y hx e₁ (fun e₂ ↦ e₂.1.2) l (x.y e₁.1.2 l)
      (hx.isMatchingFeasible.nonneg _ _) fun e₂ h ↦ by simpa [h] using hx.z_le_y_tail e₁ e₂

/-- Feasibility of the F1 assignment lifted from an F2-feasible assignment `x`. -/
theorem isF1Feasible_of_isF2Feasible [Fintype V₁] [Fintype V₂]
    {x : F2Assignment G₁ G₂} (hx : IsF2Feasible x) :
    IsF1Feasible
      ({ y := x.y
         z := x.z
         a := fun i ↦ 1 - ∑ k : V₂, x.y i k
         b := fun e₁ ↦ 1 - ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂
         g := fun k ↦ 1 - ∑ i : V₁, x.y i k
         h := fun e₂ ↦ 1 - ∑ e₁ ∈ G₁.arcFinset, x.z e₁ e₂ } :
        F1Assignment G₁ G₂) := by
  have hy := hx.isMatchingFeasible
  rw [isF1Feasible_iff]
  refine ⟨hy.isBinaryMatrix, hx.z_binary, fun i ↦ ?_, fun e₁ ↦ ?_, fun k ↦ ?_, fun e₂ ↦ ?_,
    fun i ↦ by dsimp; ring, fun k ↦ by dsimp; ring,
    fun e₁ ↦ by dsimp; ring, fun e₂ ↦ by dsimp; ring,
    hx.z_le_y_head, hx.z_le_y_tail⟩
  · dsimp; rcases binary_sum_zero_or_one (fun k _ ↦ hy.isBinaryMatrix i k)
      (by simpa [UnitCommitment.rowSum_apply] using hy.rowSum_le_one i) with h | h <;>
      [right; left] <;> linarith
  · dsimp; rcases binary_sum_zero_or_one (fun e₂ _ ↦ hx.z_binary e₁ e₂)
      (hx.sum_z_right_le_one e₁) with h | h <;> [right; left] <;> linarith
  · dsimp; rcases binary_sum_zero_or_one (fun i _ ↦ hy.isBinaryMatrix i k)
      (by simpa [UnitCommitment.colSum_apply] using hy.colSum_le_one k) with h | h <;>
      [right; left] <;> linarith
  · dsimp; rcases binary_sum_zero_or_one (fun e₁ _ ↦ hx.z_binary e₁ e₂)
      (hx.sum_z_left_le_one e₂) with h | h <;> [right; left] <;> linarith

/-- Canonical bijection between feasible assignments of Model F1 and Model F2. -/
@[expose] noncomputable def f1EquivF2 (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) [Fintype V₁] [Fintype V₂] :
    {x : F1Assignment G₁ G₂ // IsF1Feasible x} ≃
      {x : F2Assignment G₁ G₂ // IsF2Feasible x} where
  toFun x := ⟨x.1.toF2Assignment, toF2Assignment_isF2Feasible x.2⟩
  invFun x :=
    ⟨{ y := x.1.y
       z := x.1.z
       a := fun i ↦ 1 - ∑ k : V₂, x.1.y i k
       b := fun e₁ ↦ 1 - ∑ e₂ ∈ G₂.arcFinset, x.1.z e₁ e₂
       g := fun k ↦ 1 - ∑ i : V₁, x.1.y i k
       h := fun e₂ ↦ 1 - ∑ e₁ ∈ G₁.arcFinset, x.1.z e₁ e₂ },
      isF1Feasible_of_isF2Feasible x.2⟩
  left_inv x := by
    apply Subtype.ext; ext i k
    · rfl
    · rfl
    · exact (x.2.a_eq i).symm
    · exact (x.2.b_eq i).symm
    · exact (x.2.g_eq i).symm
    · exact (x.2.h_eq i).symm
  right_inv x := by apply Subtype.ext; ext <;> rfl

section F1F2Lemmas

variable [Fintype V₁] [Fintype V₂]

@[simp]
theorem f1EquivF2_apply_y (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) :
    (f1EquivF2 G₁ G₂ x).1.y = x.1.y := rfl

@[simp]
theorem f1EquivF2_apply_z (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) :
    (f1EquivF2 G₁ G₂ x).1.z = x.1.z := rfl

@[simp]
theorem f1EquivF2_symm_y (x : {x : F2Assignment G₁ G₂ // IsF2Feasible x}) :
    ((f1EquivF2 G₁ G₂).symm x).1.y = x.1.y := rfl

@[simp]
theorem f1EquivF2_symm_z (x : {x : F2Assignment G₁ G₂ // IsF2Feasible x}) :
    ((f1EquivF2 G₁ G₂).symm x).1.z = x.1.z := rfl

@[simp]
theorem toF2Assignment_f1EquivF2_symm (x : {x : F2Assignment G₁ G₂ // IsF2Feasible x}) :
    ((f1EquivF2 G₁ G₂).symm x).1.toF2Assignment = x.1 := by
  ext <;> rfl

/-- `f1EquivF2` preserves objective values: `f2Cost c (f1EquivF2 G₁ G₂ x).1 = f1Cost c x.1`. -/
@[simp]
theorem f2Cost_f1EquivF2 (c : EditCost G₁ G₂)
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) :
    f2Cost c (f1EquivF2 G₁ G₂ x).1 = f1Cost c x.1 :=
  (f1Cost_eq_f2Cost_toF2Assignment c x.2).symm

/-- `(f1EquivF2 G₁ G₂).symm` preserves objective values:
`f1Cost c ((f1EquivF2 G₁ G₂).symm x).1 = f2Cost c x.1`. -/
@[simp]
theorem f1Cost_f1EquivF2_symm (c : EditCost G₁ G₂)
    (x : {x : F2Assignment G₁ G₂ // IsF2Feasible x}) :
    f1Cost c ((f1EquivF2 G₁ G₂).symm x).1 = f2Cost c x.1 := by
  simpa using f1Cost_eq_f2Cost_toF2Assignment c ((f1EquivF2 G₁ G₂).symm x).2

/-- The minimum objective value of Model F2 equals the minimum objective value of Model F1. -/
theorem minF2Cost_eq_minF1Cost (c : EditCost G₁ G₂) :
    minF2Cost c = minF1Cost c := by
  refine le_antisymm ?_ ?_
  · exact le_minF1Cost c fun x hx ↦
      (minF2Cost_le c (f1EquivF2 G₁ G₂ ⟨x, hx⟩).2).trans_eq (f2Cost_f1EquivF2 c ⟨x, hx⟩)
  · exact le_minF2Cost c fun x hx ↦
      (minF1Cost_le c ((f1EquivF2 G₁ G₂).symm ⟨x, hx⟩).2).trans_eq
        (f1Cost_f1EquivF2_symm c ⟨x, hx⟩)

/-- The minimum objective value of Model F2 equals the Graph Edit Distance `graphEditDistance c`.
-/
theorem minF2Cost_eq_graphEditDistance (c : EditCost G₁ G₂) :
    minF2Cost c = graphEditDistance c :=
  (minF2Cost_eq_minF1Cost c).trans (minF1Cost_eq_graphEditDistance c)

/-- An F1-feasible assignment `x` is F1-optimal if and only if `(f1EquivF2 G₁ G₂ x).1` is
F2-optimal. -/
theorem isF2Optimal_f1EquivF2_iff (c : EditCost G₁ G₂)
    (x : {x : F1Assignment G₁ G₂ // IsF1Feasible x}) :
    IsF2Optimal c (f1EquivF2 G₁ G₂ x).1 ↔ IsF1Optimal c x.1 := by
  rw [isF2Optimal_iff_f2Cost_eq_minF2Cost, isF1Optimal_iff_f1Cost_eq_minF1Cost,
    f2Cost_f1EquivF2, minF2Cost_eq_minF1Cost]
  exact ⟨fun h ↦ ⟨x.2, h.2⟩, fun h ↦ ⟨(f1EquivF2 G₁ G₂ x).2, h.2⟩⟩

/-- An F2-feasible assignment `x` is F2-optimal if and only if `((f1EquivF2 G₁ G₂).symm x).1` is
F1-optimal. -/
theorem isF1Optimal_f1EquivF2_symm_iff (c : EditCost G₁ G₂)
    (x : {x : F2Assignment G₁ G₂ // IsF2Feasible x}) :
    IsF1Optimal c ((f1EquivF2 G₁ G₂).symm x).1 ↔ IsF2Optimal c x.1 := by
  rw [isF1Optimal_iff_f1Cost_eq_minF1Cost, isF2Optimal_iff_f2Cost_eq_minF2Cost,
    f1Cost_f1EquivF2_symm, minF2Cost_eq_minF1Cost]
  exact ⟨fun h ↦ ⟨x.2, h.2⟩, fun h ↦ ⟨((f1EquivF2 G₁ G₂).symm x).2, h.2⟩⟩

end F1F2Lemmas

end F1F2Equiv

/-! ### Equivalence between complete edit paths and Model F2 -/

section EditPathF2Equiv

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Canonical bijection between complete edit paths `IsEditPath G₁ G₂` and feasible assignments of
Model F2 (`IsF2Feasible`), obtained by composing `editPathEquivF1` with `f1EquivF2`. -/
@[expose] noncomputable def editPathEquivF2 (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) [Fintype V₁] [Fintype V₂] :
    {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam} ≃
      {x : F2Assignment G₁ G₂ // IsF2Feasible x} :=
  (editPathEquivF1 G₁ G₂).trans (f1EquivF2 G₁ G₂)

variable [Fintype V₁] [Fintype V₂]

@[simp]
theorem y_editPathEquivF2_eq_one_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) (i : V₁) (k : V₂) :
    (editPathEquivF2 G₁ G₂ lam).1.y i k = 1 ↔ EditOp.substVertex i k ∈ lam.1 := by
  change (f1EquivF2 G₁ G₂ (editPathEquivF1 G₁ G₂ lam)).1.y i k = 1 ↔ _; simp

@[simp]
theorem y_editPathEquivF2_eq_zero_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) (i : V₁) (k : V₂) :
    (editPathEquivF2 G₁ G₂ lam).1.y i k = 0 ↔ EditOp.substVertex i k ∉ lam.1 := by
  change (f1EquivF2 G₁ G₂ (editPathEquivF1 G₁ G₂ lam)).1.y i k = 0 ↔ _; simp

@[simp]
theorem z_editPathEquivF2_eq_one_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam})
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    (editPathEquivF2 G₁ G₂ lam).1.z e₁ e₂ = 1 ↔ EditOp.substEdge e₁ e₂ ∈ lam.1 := by
  change (f1EquivF2 G₁ G₂ (editPathEquivF1 G₁ G₂ lam)).1.z e₁ e₂ = 1 ↔ _; simp

@[simp]
theorem z_editPathEquivF2_eq_zero_iff
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam})
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    (editPathEquivF2 G₁ G₂ lam).1.z e₁ e₂ = 0 ↔ EditOp.substEdge e₁ e₂ ∉ lam.1 := by
  change (f1EquivF2 G₁ G₂ (editPathEquivF1 G₁ G₂ lam)).1.z e₁ e₂ = 0 ↔ _; simp

@[simp]
theorem substVertex_mem_editPathEquivF2_symm
    (x : {x : F2Assignment G₁ G₂ // IsF2Feasible x}) (i : V₁) (k : V₂) :
    EditOp.substVertex i k ∈ ((editPathEquivF2 G₁ G₂).symm x).1 ↔ x.1.y i k = 1 := by
  change EditOp.substVertex i k ∈
    ((editPathEquivF1 G₁ G₂).symm ((f1EquivF2 G₁ G₂).symm x)).1 ↔ _; simp

@[simp]
theorem substEdge_mem_editPathEquivF2_symm
    (x : {x : F2Assignment G₁ G₂ // IsF2Feasible x})
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    EditOp.substEdge e₁ e₂ ∈ ((editPathEquivF2 G₁ G₂).symm x).1 ↔ x.1.z e₁ e₂ = 1 := by
  change EditOp.substEdge e₁ e₂ ∈
    ((editPathEquivF1 G₁ G₂).symm ((f1EquivF2 G₁ G₂).symm x)).1 ↔ _; simp

/-- `editPathEquivF2` preserves objective values: `f2Cost c (editPathEquivF2 G₁ G₂ lam).1 =
editPathCost c lam.1`. -/
@[simp]
theorem f2Cost_editPathEquivF2 (c : EditCost G₁ G₂)
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) :
    f2Cost c (editPathEquivF2 G₁ G₂ lam).1 = editPathCost c lam.1 := by
  change f2Cost c (f1EquivF2 G₁ G₂ (editPathEquivF1 G₁ G₂ lam)).1 = editPathCost c lam.1; simp

/-- `(editPathEquivF2 G₁ G₂).symm` preserves objective values:
`editPathCost c ((editPathEquivF2 G₁ G₂).symm x).1 = f2Cost c x.1`. -/
@[simp]
theorem editPathCost_editPathEquivF2_symm (c : EditCost G₁ G₂)
    (x : {x : F2Assignment G₁ G₂ // IsF2Feasible x}) :
    editPathCost c ((editPathEquivF2 G₁ G₂).symm x).1 = f2Cost c x.1 := by
  change editPathCost c ((editPathEquivF1 G₁ G₂).symm ((f1EquivF2 G₁ G₂).symm x)).1 =
    f2Cost c x.1; simp

/-- A complete edit path `lam` is optimal if and only if `(editPathEquivF2 G₁ G₂ lam).1` is
F2-optimal. -/
theorem isF2Optimal_editPathEquivF2_iff (c : EditCost G₁ G₂)
    (lam : {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) :
    IsF2Optimal c (editPathEquivF2 G₁ G₂ lam).1 ↔ IsOptimalEditPath c lam.1 := by
  change IsF2Optimal c (f1EquivF2 G₁ G₂ (editPathEquivF1 G₁ G₂ lam)).1 ↔ _
  rw [isF2Optimal_f1EquivF2_iff, isF1Optimal_editPathEquivF1_iff]

/-- An F2-feasible assignment `x` is F2-optimal if and only if
`((editPathEquivF2 G₁ G₂).symm x).1` is an optimal edit path. -/
theorem isOptimalEditPath_editPathEquivF2_symm_iff (c : EditCost G₁ G₂)
    (x : {x : F2Assignment G₁ G₂ // IsF2Feasible x}) :
    IsOptimalEditPath c ((editPathEquivF2 G₁ G₂).symm x).1 ↔ IsF2Optimal c x.1 := by
  change IsOptimalEditPath c ((editPathEquivF1 G₁ G₂).symm ((f1EquivF2 G₁ G₂).symm x)).1 ↔ _
  rw [isOptimalEditPath_editPathEquivF1_symm_iff, isF1Optimal_f1EquivF2_symm_iff]

end EditPathF2Equiv

end AttributedGraph

end Papers.arxiv_2104_06186
