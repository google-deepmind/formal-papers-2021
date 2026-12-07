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

public import Papers.arxiv_2104_06186.ModelF2

/-!
# Source Counterexamples for Graph Matching and Edit Distance Unification

Concrete finite-digraph counterexamples (satisfying all standing assumptions including
nonnegativity of `EditCost` on finite directed graphs) for three statement discrepancies in
`arXiv:2104.06186v2`, including sharpness of strict edge subadditivity for optimal-solution
bijections.

## Main declarations

All declarations live under `Papers.arxiv_2104_06186.AttributedGraph`:

- **Shared digraphs**: `ceGraph₁`, `ceGraph₂`, `ceArc₁`, `ceArc₂`, `ceGraph₁_arcSet_eq`,
  `ceGraph₂_arcSet_eq`, `ceGraph₁_arcFinset_eq`, `ceGraph₂_arcFinset_eq`,
  `sum_ceGraph₁_arcFinset`, `sum_ceGraph₂_arcFinset`.
- **Discrepancy 1 (Case 1)**: `ceCostCase1`, `cePathDelIns`, `cePathSubst`,
  `ceCostCase1_graphEditDistance`, `erratum1_optimal_not_substEdge`.
- **Discrepancy 2 (Model F2)**: `IsLiteralPaperF2Feasible`, `isLiteralPaperF2Feasible_z_eq_zero`,
  `ceCostSubadd`, `erratum2_literalPaperF2_ge_two`, `erratum2_literalPaperF2_gap`.
- **Discrepancy 3(a) (GM vs GED without edge subadditivity)**: `ceCostProp1`, `ceYSingle`,
  `erratum3_value_mismatch`, `erratum3_ged_optimal_not_gm_optimal`,
  `erratum3_gm_optimal_not_lift_to_f2_optimal`, `ceCostOfSimNeg_isNonneg`,
  `ceCostOfSimNeg_gedGamma`, `ceCostOfSimNeg_graphEditDistance`,
  `erratum3_ofSimilarity_value_mismatch`.
- **Discrepancy 3(b) (sharpness of strict edge subadditivity)**: `ceCostWeakSubadd`,
  `ceCostWeakSubadd_isNonneg`, `ceCostWeakSubadd_isEdgeSubadditive`,
  `ceCostWeakSubadd_not_isStrictEdgeSubadditive`, `ceCostWeakSubadd_isF2Optimal_zero`,
  `ceCostWeakSubadd_isF2Optimal_one`, `ceCostWeakSubadd_minF2Cost`,
  `ceCostWeakSubadd_graphEditDistance`, `ceCostWeakSubadd_maxMatchingScore`,
  `ceCostWeakSubadd_isMatchingOptimal_iff`, `erratum3_weak_subadditive_no_bijection`,
  `erratum3_weak_subadditive_no_editPath_bijection`.

## Source correspondence

- `elsarticle-template-1-num.tex`:
  - Section 2.2 (Property 1, Case 1): `ceGraph₁`, `ceGraph₂`, `ceCostCase1`,
    `cePathDelIns`, `cePathSubst`, `ceCostCase1_graphEditDistance`,
    `erratum1_optimal_not_substEdge`.
  - Section 4 (Model 2, `(13d)`–`(13e)`): `IsLiteralPaperF2Feasible`,
    `isLiteralPaperF2Feasible_z_eq_zero`, `ceCostSubadd`, `erratum2_literalPaperF2_ge_two`,
    `erratum2_literalPaperF2_gap`.
  - Section 5 (Proposition 1): `ceCostProp1`, `ceYSingle`,
    `erratum3_value_mismatch`, `erratum3_ged_optimal_not_gm_optimal`,
    `erratum3_gm_optimal_not_lift_to_f2_optimal`, `ceCostOfSimNeg_isNonneg`,
    `ceCostOfSimNeg_gedGamma`, `ceCostOfSimNeg_graphEditDistance`,
    `erratum3_ofSimilarity_value_mismatch`, `ceCostWeakSubadd`,
    `erratum3_weak_subadditive_no_bijection`, `erratum3_weak_subadditive_no_editPath_bijection`.

## Formalization notes

- **Section 2.2 (Property 1, Case 1)**: Without edge subadditivity, matching arc
  endpoints does not force substituting the arcs, even at optimality; under `ceCostCase1`, every
  optimal edit path deletes `ceArc₁` and inserts `ceArc₂` (`cost = 2 < 5`).
- **Section 4 (Model 2, `(13d)`–`(13e)`)**: Omitting endpoint filters
  `e₂.1.1 = k` and `e₂.1.2 = l` forces `z e₁ e₂ = 0` whenever `|V₂| ≥ 2`, yielding a strict gap
  `0 < 2 ≤ sInf ...` under `ceCostSubadd`.
- **Section 5 (Proposition 1)**: Replacing `z` by `y * y` removes edge
  deletion/insertion when `edgeSubst > edgeDel + edgeIns` (`ceCostProp1`). Moreover, under weak
  edge subadditivity with equality (`edgeSubst = edgeDel + edgeIns`, `ceCostWeakSubadd`), the
  optimal matching matrix `1` is unique while two distinct F2 assignments (`z = 0` and `z = 1`)
  and two distinct edit paths (`cePathDelIns` and `cePathSubst`) are optimal, so no bijection
  exists without strict edge subadditivity.
-/

public section

namespace Papers.arxiv_2104_06186

open Finset PaperLib

namespace AttributedGraph

open scoped F2Assignment

/-! ### Shared two-vertex single-arc digraphs -/

section SharedGraphs

/-- First two-vertex attributed digraph with a single directed arc `(0, 1)` and unit labels. -/
@[expose] def ceGraph₁ : AttributedGraph (Fin 2) Unit Unit where
  digraph := ⟨fun i j ↦ i = 0 ∧ j = 1⟩; vertexLabel _ := (); edgeLabel _ := ()

/-- Second two-vertex attributed digraph with a single directed arc `(0, 1)` and unit labels. -/
@[expose] def ceGraph₂ : AttributedGraph (Fin 2) Unit Unit where
  digraph := ⟨fun i j ↦ i = 0 ∧ j = 1⟩; vertexLabel _ := (); edgeLabel _ := ()

@[simp] private lemma ceGraph₁_digraph_adj (i j : Fin 2) :
    ceGraph₁.digraph.Adj i j ↔ i = 0 ∧ j = 1 := .rfl
@[simp] private lemma ceGraph₂_digraph_adj (i j : Fin 2) :
    ceGraph₂.digraph.Adj i j ↔ i = 0 ∧ j = 1 := .rfl

/-- Unique directed arc `(0, 1)` of `ceGraph₁`. -/
@[expose] def ceArc₁ : ceGraph₁.digraph.arcSet := ⟨(0, 1), ⟨rfl, rfl⟩⟩

/-- Unique directed arc `(0, 1)` of `ceGraph₂`. -/
@[expose] def ceArc₂ : ceGraph₂.digraph.arcSet := ⟨(0, 1), ⟨rfl, rfl⟩⟩

@[simp] theorem ceArc₁_fst : ceArc₁.1 = (0, 1) := rfl
@[simp] theorem ceArc₂_fst : ceArc₂.1 = (0, 1) := rfl

/-- Every directed arc of `ceGraph₁` equals `ceArc₁`. -/
theorem ceGraph₁_arcSet_eq (e : ceGraph₁.digraph.arcSet) : e = ceArc₁ := by
  have h : ceGraph₁.digraph.Adj e.1.1 e.1.2 := Digraph.mem_arcSet_iff.mp e.2
  rw [ceGraph₁_digraph_adj] at h; exact Subtype.ext (Prod.ext h.1 h.2)

/-- Every directed arc of `ceGraph₂` equals `ceArc₂`. -/
theorem ceGraph₂_arcSet_eq (e : ceGraph₂.digraph.arcSet) : e = ceArc₂ := by
  have h : ceGraph₂.digraph.Adj e.1.1 e.1.2 := Digraph.mem_arcSet_iff.mp e.2
  rw [ceGraph₂_digraph_adj] at h; exact Subtype.ext (Prod.ext h.1 h.2)

/-- The finite arc set of `ceGraph₁` is `{ceArc₁}`. -/
theorem ceGraph₁_arcFinset_eq : ceGraph₁.arcFinset = {ceArc₁} := by
  ext e; simp [ceGraph₁_arcSet_eq e]

/-- The finite arc set of `ceGraph₂` is `{ceArc₂}`. -/
theorem ceGraph₂_arcFinset_eq : ceGraph₂.arcFinset = {ceArc₂} := by
  ext e; simp [ceGraph₂_arcSet_eq e]

@[simp] theorem sum_ceGraph₁_arcFinset {M : Type*} [AddCommMonoid M]
    (f : ceGraph₁.digraph.arcSet → M) : ∑ e ∈ ceGraph₁.arcFinset, f e = f ceArc₁ := by
  rw [ceGraph₁_arcFinset_eq, Finset.sum_singleton]

@[simp] theorem sum_ceGraph₂_arcFinset {M : Type*} [AddCommMonoid M]
    (f : ceGraph₂.digraph.arcSet → M) : ∑ e ∈ ceGraph₂.arcFinset, f e = f ceArc₂ := by
  rw [ceGraph₂_arcFinset_eq, Finset.sum_singleton]

end SharedGraphs

private lemma f1_ag_nonneg {x : F1Assignment ceGraph₁ ceGraph₂} (hx : IsF1Feasible x) :
    0 ≤ x.a 0 ∧ 0 ≤ x.a 1 ∧ 0 ≤ x.g 0 ∧ 0 ≤ x.g 1 := by
  have hx' := (isF1Feasible_iff x).mp hx
  exact ⟨((UnitCommitment.isUnitBoxVec_iff _).mp hx'.2.2.1.isUnitBoxVec 0).1,
    ((UnitCommitment.isUnitBoxVec_iff _).mp hx'.2.2.1.isUnitBoxVec 1).1,
    ((UnitCommitment.isUnitBoxVec_iff _).mp hx'.2.2.2.2.1.isUnitBoxVec 0).1,
    ((UnitCommitment.isUnitBoxVec_iff _).mp hx'.2.2.2.2.1.isUnitBoxVec 1).1⟩

private lemma f1_a01_eq {x : F1Assignment ceGraph₁ ceGraph₂} (hx : IsF1Feasible x) :
    x.a 0 + (x.y 0 0 + x.y 0 1) = 1 ∧ x.a 1 + (x.y 1 0 + x.y 1 1) = 1 :=
  ⟨by have h := hx.a_eq 0; rw [Fin.sum_univ_two] at h; linarith,
   by have h := hx.a_eq 1; rw [Fin.sum_univ_two] at h; linarith⟩

/-! ### Discrepancy 1: edge-matching property (Case 1) without edge subadditivity -/

section Erratum1

/-- Nonnegative edit cost between `ceGraph₁` and `ceGraph₂` violating edge subadditivity:
substituting `ceArc₁` with `ceArc₂` costs `5`, whereas deleting and inserting costs `1 + 1 = 2`. -/
@[expose] def ceCostCase1 : EditCost ceGraph₁ ceGraph₂ where
  vertexSubst i k := if i = k then 0 else 10
  vertexDel _ := 10; vertexIns _ := 10
  edgeSubst _ _ := 5; edgeDel _ := 1; edgeIns _ := 1

@[simp] theorem ceCostCase1_vertexSubst (i k : Fin 2) :
    ceCostCase1.vertexSubst i k = if i = k then 0 else 10 := rfl
@[simp] theorem ceCostCase1_vertexDel (i : Fin 2) : ceCostCase1.vertexDel i = 10 := rfl
@[simp] theorem ceCostCase1_vertexIns (k : Fin 2) : ceCostCase1.vertexIns k = 10 := rfl
@[simp] theorem ceCostCase1_edgeSubst (e₁ : ceGraph₁.digraph.arcSet)
    (e₂ : ceGraph₂.digraph.arcSet) : ceCostCase1.edgeSubst e₁ e₂ = 5 := rfl
@[simp] theorem ceCostCase1_edgeDel (e₁ : ceGraph₁.digraph.arcSet) :
    ceCostCase1.edgeDel e₁ = 1 := rfl
@[simp] theorem ceCostCase1_edgeIns (e₂ : ceGraph₂.digraph.arcSet) :
    ceCostCase1.edgeIns e₂ = 1 := rfl

/-- All components of `ceCostCase1` are nonnegative. -/
theorem ceCostCase1_isNonneg : ceCostCase1.IsNonneg :=
  (EditCost.isNonneg_iff _).mpr ⟨fun i k ↦ by simp; split_ifs <;> norm_num,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Complete edit path matching `0 ↦ 0` and `1 ↦ 1` while deleting `ceArc₁` and inserting
`ceArc₂`. -/
noncomputable def cePathDelIns : Finset (EditOp ceGraph₁ ceGraph₂) := by
  classical exact {.substVertex 0 0, .substVertex 1 1, .delEdge ceArc₁, .insEdge ceArc₂}

/-- Complete edit path matching `0 ↦ 0` and `1 ↦ 1` and substituting `ceArc₁` with `ceArc₂`. -/
noncomputable def cePathSubst : Finset (EditOp ceGraph₁ ceGraph₂) := by
  classical exact {.substVertex 0 0, .substVertex 1 1, .substEdge ceArc₁ ceArc₂}

@[simp] theorem mem_cePathDelIns (o : EditOp ceGraph₁ ceGraph₂) :
    o ∈ cePathDelIns ↔ o = .substVertex 0 0 ∨ o = .substVertex 1 1 ∨
      o = .delEdge ceArc₁ ∨ o = .insEdge ceArc₂ := by simp [cePathDelIns]

@[simp] theorem mem_cePathSubst (o : EditOp ceGraph₁ ceGraph₂) :
    o ∈ cePathSubst ↔
      o = .substVertex 0 0 ∨ o = .substVertex 1 1 ∨ o = .substEdge ceArc₁ ceArc₂ := by
  simp [cePathSubst]

/-- `cePathDelIns` is a valid complete edit path between `ceGraph₁` and `ceGraph₂`. -/
theorem cePathDelIns_isEditPath : IsEditPath ceGraph₁ ceGraph₂ cePathDelIns := by
  rw [isEditPath_iff]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_, fun e₁ ↦ ?_, fun e₂ ↦ ?_, fun _ _ h ↦ by simp at h⟩
  · refine Or.inr ⟨by fin_cases u <;> simp, u, by fin_cases u <;> simp, fun v hv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all
  · refine Or.inr ⟨by fin_cases v <;> simp, v, by fin_cases v <;> simp, fun u hu ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all
  · rw [ceGraph₁_arcSet_eq e₁]; exact Or.inl ⟨by simp, fun _ h ↦ by simp at h⟩
  · rw [ceGraph₂_arcSet_eq e₂]; exact Or.inl ⟨by simp, fun _ h ↦ by simp at h⟩

/-- `cePathSubst` is a valid complete edit path between `ceGraph₁` and `ceGraph₂`. -/
theorem cePathSubst_isEditPath : IsEditPath ceGraph₁ ceGraph₂ cePathSubst := by
  rw [isEditPath_iff]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_, fun e₁ ↦ ?_, fun e₂ ↦ ?_, fun e₁ e₂ _ ↦ ?_⟩
  · refine Or.inr ⟨by fin_cases u <;> simp, u, by fin_cases u <;> simp, fun v hv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all
  · refine Or.inr ⟨by fin_cases v <;> simp, v, by fin_cases v <;> simp, fun u hu ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all
  · rw [ceGraph₁_arcSet_eq e₁]
    exact Or.inr ⟨by simp, ceArc₂, by simp, fun e₂ _ ↦ ceGraph₂_arcSet_eq e₂⟩
  · rw [ceGraph₂_arcSet_eq e₂]
    exact Or.inr ⟨by simp, ceArc₁, by simp, fun e₁ _ ↦ ceGraph₁_arcSet_eq e₁⟩
  · rw [ceGraph₁_arcSet_eq e₁, ceGraph₂_arcSet_eq e₂]; simp

/-- `cePathDelIns` matches source vertex `0` to target vertex `0`. -/
theorem cePathDelIns_mem_substVertex_zero : EditOp.substVertex 0 0 ∈ cePathDelIns := by simp

/-- `cePathDelIns` matches source vertex `1` to target vertex `1`. -/
theorem cePathDelIns_mem_substVertex_one : EditOp.substVertex 1 1 ∈ cePathDelIns := by simp

/-- `cePathDelIns` does not substitute `ceArc₁` with `ceArc₂`. -/
theorem substEdge_not_mem_cePathDelIns : EditOp.substEdge ceArc₁ ceArc₂ ∉ cePathDelIns := by simp

@[simp] theorem editPathCost_cePathDelIns (c : EditCost ceGraph₁ ceGraph₂) :
    editPathCost c cePathDelIns =
      c.vertexSubst 0 0 + c.vertexSubst 1 1 + c.edgeDel ceArc₁ + c.edgeIns ceArc₂ := by
  classical
  rw [editPathCost_def c]; dsimp only [cePathDelIns]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [EditCost.eval_substVertex, EditCost.eval_delEdge, EditCost.eval_insEdge]; ring

@[simp] theorem editPathCost_cePathSubst (c : EditCost ceGraph₁ ceGraph₂) :
    editPathCost c cePathSubst =
      c.vertexSubst 0 0 + c.vertexSubst 1 1 + c.edgeSubst ceArc₁ ceArc₂ := by
  classical
  rw [editPathCost_def c]; dsimp only [cePathSubst]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [EditCost.eval_substVertex, EditCost.eval_substEdge]; ring

/-- The cost of `cePathDelIns` under `ceCostCase1` is `2`. -/
theorem ceCostCase1_editPathCost_cePathDelIns :
    editPathCost ceCostCase1 cePathDelIns = 2 := by simp; norm_num

/-- The cost of `cePathSubst` under `ceCostCase1` is `5`. -/
theorem ceCostCase1_editPathCost_cePathSubst :
    editPathCost ceCostCase1 cePathSubst = 5 := by simp

private lemma ceCostCase1_f1Cost_eq {x : F1Assignment ceGraph₁ ceGraph₂} (hx : IsF1Feasible x) :
    f1Cost ceCostCase1 x = 10 * x.y 0 1 + 10 * x.y 1 0 + 10 * x.a 0 + 10 * x.a 1 +
      10 * x.g 0 + 10 * x.g 1 + 3 * x.z ceArc₁ ceArc₂ + 2 := by
  have hb : x.b ceArc₁ = 1 - x.z ceArc₁ ceArc₂ := by simpa using hx.b_eq ceArc₁
  have hh : x.h ceArc₂ = 1 - x.z ceArc₁ ceArc₂ := by simpa using hx.h_eq ceArc₂
  rw [f1Cost_def]
  simp only [Fin.sum_univ_two, sum_ceGraph₁_arcFinset, sum_ceGraph₂_arcFinset,
    ceCostCase1_vertexSubst, ceCostCase1_vertexDel, ceCostCase1_vertexIns,
    ceCostCase1_edgeSubst, ceCostCase1_edgeDel, ceCostCase1_edgeIns, hb, hh]
  norm_num; ring

/-- Every valid edit path between `ceGraph₁` and `ceGraph₂` has cost at least `2` under
`ceCostCase1`. -/
theorem ceCostCase1_le_editPathCost :
    ∀ lam, IsEditPath ceGraph₁ ceGraph₂ lam → (2 : ℝ) ≤ editPathCost ceCostCase1 lam := by
  intro lam hlam
  have hx := (editPathEquivF1 ceGraph₁ ceGraph₂ ⟨lam, hlam⟩).2
  rw [← f1Cost_editPathEquivF1 ceCostCase1 ⟨lam, hlam⟩, ceCostCase1_f1Cost_eq hx]
  obtain ⟨ha0, ha1, hg0, hg1⟩ := f1_ag_nonneg hx; have hy := hx.isMatchingFeasible
  linarith [hy.nonneg 0 1, hy.nonneg 1 0, hx.z_nonneg ceArc₁ ceArc₂]

/-- The graph edit distance of `ceCostCase1` is `2`. -/
theorem ceCostCase1_graphEditDistance : graphEditDistance ceCostCase1 = 2 :=
  le_antisymm ((graphEditDistance_le _ cePathDelIns_isEditPath).trans_eq
    ceCostCase1_editPathCost_cePathDelIns) (le_graphEditDistance _ ceCostCase1_le_editPathCost)

/-- Every optimal edit path under `ceCostCase1` matches both pairs of endpoints `0 ↦ 0` and
`1 ↦ 1`, yet omits edge substitution `ceArc₁ ↦ ceArc₂`. -/
theorem erratum1_optimal_not_substEdge :
    ∀ lam, IsOptimalEditPath ceCostCase1 lam → EditOp.substVertex 0 0 ∈ lam ∧
      EditOp.substVertex 1 1 ∈ lam ∧ EditOp.substEdge ceArc₁ ceArc₂ ∉ lam := by
  intro lam hopt
  obtain ⟨hlam, hcost⟩ := (isOptimalEditPath_iff_cost_eq_ged ceCostCase1 lam).mp hopt
  rw [ceCostCase1_graphEditDistance] at hcost
  have hx := (editPathEquivF1 ceGraph₁ ceGraph₂ ⟨lam, hlam⟩).2
  have hf1 := (f1Cost_editPathEquivF1 ceCostCase1 ⟨lam, hlam⟩).trans hcost
  rw [ceCostCase1_f1Cost_eq hx] at hf1
  obtain ⟨ha0, ha1, hg0, hg1⟩ := f1_ag_nonneg hx; obtain ⟨ha0_eq, ha1_eq⟩ := f1_a01_eq hx
  have hy := hx.isMatchingFeasible
  refine ⟨(y_editPathEquivF1_eq_one_iff ⟨lam, hlam⟩ 0 0).mp ?_,
    (y_editPathEquivF1_eq_one_iff ⟨lam, hlam⟩ 1 1).mp ?_,
    (z_editPathEquivF1_eq_zero_iff ⟨lam, hlam⟩ ceArc₁ ceArc₂).mp ?_⟩ <;>
    linarith [hy.nonneg 0 1, hy.nonneg 1 0, hx.z_nonneg ceArc₁ ceArc₂]

end Erratum1

/-! ### Discrepancy 2: literal Model F2 constraints without endpoint filters -/

section Erratum2

section GeneralLiteralF2

variable {V₁ V₂ L_V L_E : Type*}
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Literal transcription of the Model F2 feasibility constraints in which the left-hand sums over
`E₂` lack the endpoint filters `e₂.1.1 = k` and `e₂.1.2 = l`. -/
@[expose] def IsLiteralPaperF2Feasible [Fintype V₁] [Fintype V₂] (x : F2Assignment G₁ G₂) : Prop :=
  IsMatchingFeasible x.y ∧ (∀ e₁ e₂, x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1) ∧
    (∀ (e₁ : G₁.digraph.arcSet) (k : V₂), ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ x.y e₁.1.1 k) ∧
    (∀ (e₁ : G₁.digraph.arcSet) (l : V₂), ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ x.y e₁.1.2 l)

lemma isLiteralPaperF2Feasible_def [Fintype V₁] [Fintype V₂] (x : F2Assignment G₁ G₂) :
    IsLiteralPaperF2Feasible x = (IsMatchingFeasible x.y ∧
      (∀ e₁ e₂, x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1) ∧
      (∀ (e₁ : G₁.digraph.arcSet) (k : V₂), ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ x.y e₁.1.1 k) ∧
      (∀ (e₁ : G₁.digraph.arcSet) (l : V₂), ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ x.y e₁.1.2 l)) := rfl

@[grind =]
theorem isLiteralPaperF2Feasible_iff [Fintype V₁] [Fintype V₂] (x : F2Assignment G₁ G₂) :
    IsLiteralPaperF2Feasible x ↔ IsMatchingFeasible x.y ∧
      (∀ e₁ e₂, x.z e₁ e₂ = 0 ∨ x.z e₁ e₂ = 1) ∧
      (∀ (e₁ : G₁.digraph.arcSet) (k : V₂), ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ x.y e₁.1.1 k) ∧
      (∀ (e₁ : G₁.digraph.arcSet) (l : V₂), ∑ e₂ ∈ G₂.arcFinset, x.z e₁ e₂ ≤ x.y e₁.1.2 l) := by
  rw [isLiteralPaperF2Feasible_def x]

/-- The zero assignment `(0, 0)` satisfies `IsLiteralPaperF2Feasible`. -/
theorem zero_isLiteralPaperF2Feasible [Fintype V₁] [Fintype V₂] :
    IsLiteralPaperF2Feasible (0 : F2Assignment G₁ G₂) :=
  (isLiteralPaperF2Feasible_iff _).mpr ⟨zero_isMatchingFeasible, fun _ _ ↦ Or.inl rfl,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Whenever `|V₂| ≥ 2`, the unfiltered Model F2 constraints force every edge substitution variable
`x.z e₁ e₂` to vanish. -/
theorem isLiteralPaperF2Feasible_z_eq_zero [Fintype V₁] [Fintype V₂]
    (hcard : 2 ≤ Fintype.card V₂) {x : F2Assignment G₁ G₂} (hx : IsLiteralPaperF2Feasible x)
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) : x.z e₁ e₂ = 0 := by
  classical
  obtain ⟨hy, hz, hhead, _⟩ := (isLiteralPaperF2Feasible_iff x).mp hx
  obtain ⟨k₁, k₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V₂)
  have hrow : ∑ k : V₂, x.y e₁.1.1 k ≤ 1 := by
    simpa [UnitCommitment.rowSum_apply] using hy.rowSum_le_one e₁.1.1
  obtain ⟨k, hk⟩ : ∃ k : V₂, x.y e₁.1.1 k = 0 := by
    rcases hy.isBinaryMatrix e₁.1.1 k₁ with h0 | _
    · exact ⟨k₁, h0⟩
    · rcases hy.isBinaryMatrix e₁.1.1 k₂ with h0 | _
      · exact ⟨k₂, h0⟩
      · have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({k₁, k₂} : Finset V₂)) fun k _ _ ↦ hy.nonneg e₁.1.1 k
        rw [Finset.sum_pair hne] at hle; exfalso; linarith
  have hz_nonneg : ∀ e₂' : G₂.digraph.arcSet, 0 ≤ x.z e₁ e₂' := fun e₂' ↦ by
    rcases hz e₁ e₂' with h0 | h1 <;> linarith
  have hle_sum : x.z e₁ e₂ ≤ ∑ e₂' ∈ G₂.arcFinset, x.z e₁ e₂' :=
    Finset.single_le_sum (fun e₂' _ ↦ hz_nonneg e₂') (mem_arcFinset G₂ e₂)
  linarith [hz_nonneg e₂, hhead e₁ k]

end GeneralLiteralF2

/-- Nonnegative, strictly edge-subadditive edit cost between `ceGraph₁` and `ceGraph₂` with zero
cost on identical vertex and edge substitutions and cost `1` on edge deletion/insertion. -/
@[expose] def ceCostSubadd : EditCost ceGraph₁ ceGraph₂ where
  vertexSubst i k := if i = k then 0 else 10
  vertexDel _ := 10; vertexIns _ := 10
  edgeSubst _ _ := 0; edgeDel _ := 1; edgeIns _ := 1

@[simp] theorem ceCostSubadd_vertexSubst (i k : Fin 2) :
    ceCostSubadd.vertexSubst i k = if i = k then 0 else 10 := rfl
@[simp] theorem ceCostSubadd_vertexDel (i : Fin 2) : ceCostSubadd.vertexDel i = 10 := rfl
@[simp] theorem ceCostSubadd_vertexIns (k : Fin 2) : ceCostSubadd.vertexIns k = 10 := rfl
@[simp] theorem ceCostSubadd_edgeSubst (e₁ : ceGraph₁.digraph.arcSet)
    (e₂ : ceGraph₂.digraph.arcSet) : ceCostSubadd.edgeSubst e₁ e₂ = 0 := rfl
@[simp] theorem ceCostSubadd_edgeDel (e₁ : ceGraph₁.digraph.arcSet) :
    ceCostSubadd.edgeDel e₁ = 1 := rfl
@[simp] theorem ceCostSubadd_edgeIns (e₂ : ceGraph₂.digraph.arcSet) :
    ceCostSubadd.edgeIns e₂ = 1 := rfl

/-- All components of `ceCostSubadd` are nonnegative. -/
theorem ceCostSubadd_isNonneg : ceCostSubadd.IsNonneg :=
  (EditCost.isNonneg_iff _).mpr ⟨fun i k ↦ by simp; split_ifs <;> norm_num,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- `ceCostSubadd` is strictly edge subadditive (`0 < 1 + 1`). -/
theorem ceCostSubadd_isStrictEdgeSubadditive : ceCostSubadd.IsStrictEdgeSubadditive := by
  rw [EditCost.isStrictEdgeSubadditive_iff]; intro _ _; simp

/-- The graph edit distance of `ceCostSubadd` is `0` (attained by `cePathSubst`). -/
theorem ceCostSubadd_graphEditDistance : graphEditDistance ceCostSubadd = 0 :=
  le_antisymm (by simpa using graphEditDistance_le ceCostSubadd cePathSubst_isEditPath)
    (graphEditDistance_nonneg ceCostSubadd_isNonneg)

/-- The minimum F2 cost of `ceCostSubadd` is `0`. -/
theorem ceCostSubadd_minF2Cost : minF2Cost ceCostSubadd = 0 :=
  (minF2Cost_eq_graphEditDistance ceCostSubadd).trans ceCostSubadd_graphEditDistance

/-- Every literally F2-feasible assignment has `f2Cost ceCostSubadd x ≥ 2`. -/
theorem erratum2_literalPaperF2_ge_two : ∀ x : F2Assignment ceGraph₁ ceGraph₂,
    IsLiteralPaperF2Feasible x → (2 : ℝ) ≤ f2Cost ceCostSubadd x := by
  intro x hx
  have hz : x.z ceArc₁ ceArc₂ = 0 := isLiteralPaperF2Feasible_z_eq_zero (by simp) hx ceArc₁ ceArc₂
  have hy := ((isLiteralPaperF2Feasible_iff x).mp hx).1
  have hr0 : x.y 0 0 + x.y 0 1 ≤ 1 := by
    simpa [UnitCommitment.rowSum_apply, Fin.sum_univ_two] using hy.rowSum_le_one 0
  have hr1 : x.y 1 0 + x.y 1 1 ≤ 1 := by
    simpa [UnitCommitment.rowSum_apply, Fin.sum_univ_two] using hy.rowSum_le_one 1
  rw [f2Cost_def, gedGamma_def]
  simp only [Fin.sum_univ_two, sum_ceGraph₁_arcFinset, sum_ceGraph₂_arcFinset,
    ceCostSubadd_vertexSubst, ceCostSubadd_vertexDel, ceCostSubadd_vertexIns,
    ceCostSubadd_edgeSubst, ceCostSubadd_edgeDel, ceCostSubadd_edgeIns, hz]
  norm_num; linarith [hy.nonneg 0 1, hy.nonneg 1 0]

/-- The unfiltered literal Model F2 minimum strictly exceeds the true graph edit distance `0`. -/
theorem erratum2_literalPaperF2_gap : graphEditDistance ceCostSubadd <
    sInf (f2Cost ceCostSubadd '' {x | IsLiteralPaperF2Feasible x}) := by
  rw [ceCostSubadd_graphEditDistance]
  have hne : (f2Cost ceCostSubadd '' {x | IsLiteralPaperF2Feasible x}).Nonempty :=
    ⟨f2Cost ceCostSubadd 0, 0, zero_isLiteralPaperF2Feasible, rfl⟩
  exact lt_of_lt_of_le (zero_lt_two : (0 : ℝ) < 2) (le_csInf hne (by
    rintro _ ⟨x, hx, rfl⟩; exact erratum2_literalPaperF2_ge_two x hx))

end Erratum2

/-! ### Discrepancy 3: GM vs GED equivalence without edge subadditivity -/

section Erratum3

/-- Nonnegative edit cost between `ceGraph₁` and `ceGraph₂` separating Model F2 (GED) from
Model GMM under `inducedSimilarity`. -/
@[expose] def ceCostProp1 : EditCost ceGraph₁ ceGraph₂ where
  vertexSubst i k := if i = k then 0 else 10
  vertexDel _ := 1; vertexIns _ := 1
  edgeSubst _ _ := 5; edgeDel _ := 1; edgeIns _ := 1

@[simp] theorem ceCostProp1_vertexSubst (i k : Fin 2) :
    ceCostProp1.vertexSubst i k = if i = k then 0 else 10 := rfl
@[simp] theorem ceCostProp1_vertexDel (i : Fin 2) : ceCostProp1.vertexDel i = 1 := rfl
@[simp] theorem ceCostProp1_vertexIns (k : Fin 2) : ceCostProp1.vertexIns k = 1 := rfl
@[simp] theorem ceCostProp1_edgeSubst (e₁ : ceGraph₁.digraph.arcSet)
    (e₂ : ceGraph₂.digraph.arcSet) : ceCostProp1.edgeSubst e₁ e₂ = 5 := rfl
@[simp] theorem ceCostProp1_edgeDel (e₁ : ceGraph₁.digraph.arcSet) :
    ceCostProp1.edgeDel e₁ = 1 := rfl
@[simp] theorem ceCostProp1_edgeIns (e₂ : ceGraph₂.digraph.arcSet) :
    ceCostProp1.edgeIns e₂ = 1 := rfl

/-- All components of `ceCostProp1` are nonnegative. -/
theorem ceCostProp1_isNonneg : ceCostProp1.IsNonneg :=
  (EditCost.isNonneg_iff _).mpr ⟨fun i k ↦ by simp; split_ifs <;> norm_num,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- The constant offset `gedGamma ceCostProp1` equals `6`. -/
theorem ceCostProp1_gedGamma : gedGamma ceCostProp1 = 6 := by
  rw [gedGamma_def]
  simp only [Fin.sum_univ_two, sum_ceGraph₁_arcFinset, sum_ceGraph₂_arcFinset,
    ceCostProp1_vertexDel, ceCostProp1_vertexIns, ceCostProp1_edgeDel, ceCostProp1_edgeIns]
  norm_num

private lemma ceCostProp1_f2Cost_eq (x : F2Assignment ceGraph₁ ceGraph₂) :
    f2Cost ceCostProp1 x =
      6 - 2 * x.y 0 0 + 8 * x.y 0 1 + 8 * x.y 1 0 - 2 * x.y 1 1 + 3 * x.z ceArc₁ ceArc₂ := by
  rw [f2Cost_def, ceCostProp1_gedGamma]
  simp only [Fin.sum_univ_two, sum_ceGraph₁_arcFinset, sum_ceGraph₂_arcFinset,
    ceCostProp1_vertexSubst, ceCostProp1_vertexDel, ceCostProp1_vertexIns,
    ceCostProp1_edgeSubst, ceCostProp1_edgeDel, ceCostProp1_edgeIns]
  norm_num; ring

private lemma one_isMatchingFeasible : IsMatchingFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isMatchingFeasible_iff, UnitCommitment.isBinaryMatrix_iff]
  refine ⟨fun i k ↦ by by_cases h : i = k <;> simp [Matrix.one_apply, h], fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [UnitCommitment.colSum_apply, Fin.sum_univ_two]; fin_cases k <;> simp [Matrix.one_apply]
  · rw [UnitCommitment.rowSum_apply, Fin.sum_univ_two]; fin_cases i <;> simp [Matrix.one_apply]

private lemma f2Id_isF2Feasible :
    IsF2Feasible (⟨1, fun _ _ ↦ 0⟩ : F2Assignment ceGraph₁ ceGraph₂) :=
  (isF2Feasible_iff _).mpr ⟨one_isMatchingFeasible, fun _ _ ↦ Or.inl rfl,
    fun e₁ k ↦ by simpa using one_isMatchingFeasible.nonneg e₁.1.1 k,
    fun e₁ l ↦ by simpa using one_isMatchingFeasible.nonneg e₁.1.2 l⟩

/-- The identity vertex assignment `(1, 0)` is F2-optimal under `ceCostProp1`. -/
theorem ceCostProp1_isF2Optimal_id :
    IsF2Optimal ceCostProp1 (⟨1, fun _ _ ↦ 0⟩ : F2Assignment ceGraph₁ ceGraph₂) := by
  refine (isF2Optimal_iff _ _).mpr ⟨f2Id_isF2Feasible, fun x hx ↦ ?_⟩
  rw [ceCostProp1_f2Cost_eq, ceCostProp1_f2Cost_eq]; have hy := hx.isMatchingFeasible; norm_num
  linarith [hy.le_one 0 0, hy.le_one 1 1, hy.nonneg 0 1, hy.nonneg 1 0, hx.z_nonneg ceArc₁ ceArc₂]

/-- The minimum F2 objective of `ceCostProp1` is `2`. -/
theorem ceCostProp1_minF2Cost : minF2Cost ceCostProp1 = 2 := by
  have h := ((isF2Optimal_iff_f2Cost_eq_minF2Cost ceCostProp1
    (⟨1, fun _ _ ↦ 0⟩ : F2Assignment ceGraph₁ ceGraph₂)).mp ceCostProp1_isF2Optimal_id).2
  rw [ceCostProp1_f2Cost_eq] at h; norm_num at h; exact h.symm

/-- The graph edit distance of `ceCostProp1` is `2`. -/
theorem ceCostProp1_graphEditDistance : graphEditDistance ceCostProp1 = 2 :=
  (minF2Cost_eq_graphEditDistance ceCostProp1).symm.trans ceCostProp1_minF2Cost

/-- Every F2-optimal assignment under `ceCostProp1` has vertex assignment matrix `1`. -/
theorem ceCostProp1_y_eq_one_of_isF2Optimal : ∀ x, IsF2Optimal ceCostProp1 x → x.y = 1 := by
  intro x hopt
  obtain ⟨hx, hcost⟩ := (isF2Optimal_iff_f2Cost_eq_minF2Cost ceCostProp1 x).mp hopt
  rw [ceCostProp1_minF2Cost, ceCostProp1_f2Cost_eq] at hcost
  have hy := hx.isMatchingFeasible; have hz := hx.z_nonneg ceArc₁ ceArc₂
  ext i k; fin_cases i <;> fin_cases k <;> simp <;>
    linarith [hy.le_one 0 0, hy.le_one 1 1, hy.nonneg 0 1, hy.nonneg 1 0]

/-- Single-pair partial matching matrix mapping only vertex `0` to `0`. -/
@[expose] def ceYSingle : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k ↦ if i = 0 ∧ k = 0 then 1 else 0

@[simp] theorem ceYSingle_apply (i k : Fin 2) :
    ceYSingle i k = if i = 0 ∧ k = 0 then 1 else 0 := rfl

/-- `ceYSingle` is matching feasible. -/
theorem ceYSingle_isMatchingFeasible : IsMatchingFeasible ceYSingle := by
  rw [isMatchingFeasible_iff, UnitCommitment.isBinaryMatrix_iff]
  refine ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> simp, fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [UnitCommitment.colSum_apply, Fin.sum_univ_two]; fin_cases k <;> simp
  · rw [UnitCommitment.rowSum_apply, Fin.sum_univ_two]; fin_cases i <;> simp

private lemma ceCostProp1_matchingScore_eq (Y : Matrix (Fin 2) (Fin 2) ℝ) :
    matchingScore (inducedSimilarity ceCostProp1) Y =
      2 * Y 0 0 - 8 * Y 0 1 - 8 * Y 1 0 + 2 * Y 1 1 - 3 * Y 0 0 * Y 1 1 := by
  rw [matchingScore_def]
  simp only [Fin.sum_univ_two, sum_ceGraph₁_arcFinset, sum_ceGraph₂_arcFinset,
    inducedSimilarity_vertexSim, inducedSimilarity_edgeSim,
    ceCostProp1_vertexSubst, ceCostProp1_vertexDel, ceCostProp1_vertexIns,
    ceCostProp1_edgeSubst, ceCostProp1_edgeDel, ceCostProp1_edgeIns, ceArc₁_fst, ceArc₂_fst]
  norm_num; ring

/-- The matching score of `ceYSingle` under `inducedSimilarity ceCostProp1` is `2`. -/
theorem ceCostProp1_matchingScore_ceYSingle :
    matchingScore (inducedSimilarity ceCostProp1) ceYSingle = 2 := by
  rw [ceCostProp1_matchingScore_eq]; norm_num

/-- The matching score of `1` under `inducedSimilarity ceCostProp1` is `1`. -/
theorem ceCostProp1_matchingScore_id :
    matchingScore (inducedSimilarity ceCostProp1) 1 = 1 := by
  rw [ceCostProp1_matchingScore_eq]; norm_num

/-- The maximum matching score under `inducedSimilarity ceCostProp1` is `2`. -/
theorem ceCostProp1_maxMatchingScore : maxMatchingScore (inducedSimilarity ceCostProp1) = 2 := by
  refine le_antisymm (maxMatchingScore_le _ fun Y hY ↦ ?_)
    (le_maxMatchingScore _ ceYSingle_isMatchingFeasible ceCostProp1_matchingScore_ceYSingle.ge)
  rw [ceCostProp1_matchingScore_eq]
  have h01 := hY.nonneg 0 1; have h10 := hY.nonneg 1 0
  rcases hY.isBinaryMatrix 0 0 with h00 | h00 <;>
    rcases hY.isBinaryMatrix 1 1 with h11 | h11 <;> nlinarith

/-- `ceYSingle` is an optimal matching matrix for `inducedSimilarity ceCostProp1`. -/
theorem ceCostProp1_isMatchingOptimal_ceYSingle :
    IsMatchingOptimal (inducedSimilarity ceCostProp1) ceYSingle :=
  (isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore _ _).mpr ⟨ceYSingle_isMatchingFeasible,
    ceCostProp1_matchingScore_ceYSingle.trans ceCostProp1_maxMatchingScore.symm⟩

/-- Under `ceCostProp1`, `maxMatchingScore (inducedSimilarity ceCostProp1) = 2` differs from
`gedGamma ceCostProp1 - graphEditDistance ceCostProp1 = 4`. -/
theorem erratum3_value_mismatch : maxMatchingScore (inducedSimilarity ceCostProp1) ≠
    gedGamma ceCostProp1 - graphEditDistance ceCostProp1 := by
  rw [ceCostProp1_maxMatchingScore, ceCostProp1_gedGamma, ceCostProp1_graphEditDistance]; norm_num

/-- Under `ceCostProp1`, the F2-optimal assignment `⟨1, fun _ _ ↦ 0⟩` does not project to a
matching-optimal matrix for `inducedSimilarity ceCostProp1`. -/
theorem erratum3_ged_optimal_not_gm_optimal :
    ∃ xStar, IsF2Optimal ceCostProp1 xStar ∧
      ¬ IsMatchingOptimal (inducedSimilarity ceCostProp1) xStar.y :=
  ⟨⟨1, fun _ _ ↦ 0⟩, ceCostProp1_isF2Optimal_id, fun hopt ↦ by
    have hs := ((isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore _ _).mp hopt).2
    rw [ceCostProp1_matchingScore_id, ceCostProp1_maxMatchingScore] at hs; norm_num at hs⟩

/-- Under `ceCostProp1`, the matching-optimal matrix `ceYSingle` does not lift to any F2-optimal
assignment. -/
theorem erratum3_gm_optimal_not_lift_to_f2_optimal :
    ∃ YStar, IsMatchingOptimal (inducedSimilarity ceCostProp1) YStar ∧
      ∀ x : F2Assignment ceGraph₁ ceGraph₂, x.y = YStar → ¬ IsF2Optimal ceCostProp1 x :=
  ⟨ceYSingle, ceCostProp1_isMatchingOptimal_ceYSingle, fun x hxy hopt ↦ by
    have h11 : ceYSingle 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      rw [← hxy, ceCostProp1_y_eq_one_of_isF2Optimal x hopt]
    simp at h11⟩

/-- The similarity-realizing edit cost `EditCost.ofSimilarity (inducedSimilarity ceCostProp1)` is
nonnegative. -/
theorem ceCostOfSimNeg_isNonneg :
    (EditCost.ofSimilarity (inducedSimilarity ceCostProp1)).IsNonneg := isNonneg_ofSimilarity _

private lemma vertexShift_ceCostProp1 : vertexShift (inducedSimilarity ceCostProp1) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [vertexShift_def]; refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨⟨i, k⟩, rfl⟩)
    · norm_num
    · fin_cases i <;> fin_cases k <;> simp <;> norm_num
  · have h := vertexSim_le_vertexShift (inducedSimilarity ceCostProp1) 0 0; simp at h; linarith

private lemma edgeShift_ceCostProp1 : edgeShift (inducedSimilarity ceCostProp1) = 0 := by
  refine le_antisymm ?_ (zero_le_edgeShift _)
  rw [edgeShift_def]; refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨⟨e₁, e₂⟩, rfl⟩)
  · exact le_rfl
  · dsimp only; rw [ceGraph₁_arcSet_eq e₁, ceGraph₂_arcSet_eq e₂]; simp; norm_num

/-- The constant offset `gedGamma` of `EditCost.ofSimilarity (inducedSimilarity ceCostProp1)` is
`8`. -/
theorem ceCostOfSimNeg_gedGamma :
    gedGamma (EditCost.ofSimilarity (inducedSimilarity ceCostProp1)) = 8 := by
  rw [gedGamma_def]
  simp only [Fin.sum_univ_two, sum_ceGraph₁_arcFinset, sum_ceGraph₂_arcFinset,
    EditCost.ofSimilarity_vertexDel, EditCost.ofSimilarity_vertexIns,
    EditCost.ofSimilarity_edgeDel, EditCost.ofSimilarity_edgeIns,
    vertexShift_ceCostProp1, edgeShift_ceCostProp1]; norm_num

/-- The graph edit distance of `EditCost.ofSimilarity (inducedSimilarity ceCostProp1)` is `4`. -/
theorem ceCostOfSimNeg_graphEditDistance :
    graphEditDistance (EditCost.ofSimilarity (inducedSimilarity ceCostProp1)) = 4 := by
  let c := EditCost.ofSimilarity (inducedSimilarity ceCostProp1)
  refine le_antisymm ((graphEditDistance_le c cePathDelIns_isEditPath).trans_eq
    (by simp [c, vertexShift_ceCostProp1, edgeShift_ceCostProp1]; norm_num))
    (le_graphEditDistance c fun lam hlam ↦ ?_)
  let x := (editPathEquivF1 ceGraph₁ ceGraph₂ ⟨lam, hlam⟩).1
  have hx := (editPathEquivF1 ceGraph₁ ceGraph₂ ⟨lam, hlam⟩).2
  rw [← f1Cost_editPathEquivF1 c ⟨lam, hlam⟩, f1Cost_def]
  simp only [c, Fin.sum_univ_two, sum_ceGraph₁_arcFinset, sum_ceGraph₂_arcFinset,
    EditCost.ofSimilarity_vertexSubst, EditCost.ofSimilarity_vertexDel,
    EditCost.ofSimilarity_vertexIns, EditCost.ofSimilarity_edgeSubst,
    EditCost.ofSimilarity_edgeDel, EditCost.ofSimilarity_edgeIns,
    inducedSimilarity_vertexSim, inducedSimilarity_edgeSim,
    ceCostProp1_vertexSubst, ceCostProp1_vertexDel, ceCostProp1_vertexIns,
    ceCostProp1_edgeSubst, ceCostProp1_edgeDel, ceCostProp1_edgeIns,
    vertexShift_ceCostProp1, edgeShift_ceCostProp1]; norm_num
  obtain ⟨ha0_eq, ha1_eq⟩ := f1_a01_eq hx; obtain ⟨_, _, hg0, hg1⟩ := f1_ag_nonneg hx
  have hy := hx.isMatchingFeasible
  linarith [hy.nonneg 0 1, hy.nonneg 1 0, hx.z_nonneg ceArc₁ ceArc₂]

/-- Even after passing to the nonnegative similarity-realizing cost
`EditCost.ofSimilarity (inducedSimilarity ceCostProp1)`, `maxMatchingScore = 2` differs from
`gedGamma - graphEditDistance = 8 - 4`. -/
theorem erratum3_ofSimilarity_value_mismatch : maxMatchingScore (inducedSimilarity ceCostProp1) ≠
    gedGamma (EditCost.ofSimilarity (inducedSimilarity ceCostProp1)) -
      graphEditDistance (EditCost.ofSimilarity (inducedSimilarity ceCostProp1)) := by
  rw [ceCostProp1_maxMatchingScore, ceCostOfSimNeg_gedGamma, ceCostOfSimNeg_graphEditDistance]
  norm_num

/-! #### Discrepancy 3(b): sharpness of strict edge subadditivity -/

/-- Nonnegative, weakly (not strictly) edge-subadditive edit cost with `edgeSubst = 2 = 1 + 1`. -/
@[expose] def ceCostWeakSubadd : EditCost ceGraph₁ ceGraph₂ where
  vertexSubst i k := if i = k then 0 else 10
  vertexDel _ := 10; vertexIns _ := 10
  edgeSubst _ _ := 2; edgeDel _ := 1; edgeIns _ := 1

@[simp] theorem ceCostWeakSubadd_vertexSubst (i k : Fin 2) :
    ceCostWeakSubadd.vertexSubst i k = if i = k then 0 else 10 := rfl
@[simp] theorem ceCostWeakSubadd_vertexDel (i : Fin 2) : ceCostWeakSubadd.vertexDel i = 10 := rfl
@[simp] theorem ceCostWeakSubadd_vertexIns (k : Fin 2) : ceCostWeakSubadd.vertexIns k = 10 := rfl
@[simp] theorem ceCostWeakSubadd_edgeSubst (e₁ : ceGraph₁.digraph.arcSet)
    (e₂ : ceGraph₂.digraph.arcSet) : ceCostWeakSubadd.edgeSubst e₁ e₂ = 2 := rfl
@[simp] theorem ceCostWeakSubadd_edgeDel (e₁ : ceGraph₁.digraph.arcSet) :
    ceCostWeakSubadd.edgeDel e₁ = 1 := rfl
@[simp] theorem ceCostWeakSubadd_edgeIns (e₂ : ceGraph₂.digraph.arcSet) :
    ceCostWeakSubadd.edgeIns e₂ = 1 := rfl

/-- All components of `ceCostWeakSubadd` are nonnegative. -/
theorem ceCostWeakSubadd_isNonneg : ceCostWeakSubadd.IsNonneg :=
  (EditCost.isNonneg_iff _).mpr ⟨fun i k ↦ by simp; split_ifs <;> norm_num,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- `ceCostWeakSubadd` satisfies weak edge subadditivity (`2 ≤ 1 + 1`). -/
theorem ceCostWeakSubadd_isEdgeSubadditive : ceCostWeakSubadd.IsEdgeSubadditive :=
  (EditCost.isEdgeSubadditive_iff _).mpr fun _ _ ↦ by simp; norm_num

/-- `ceCostWeakSubadd` fails strict edge subadditivity (`¬ (2 < 1 + 1)`). -/
theorem ceCostWeakSubadd_not_isStrictEdgeSubadditive :
    ¬ ceCostWeakSubadd.IsStrictEdgeSubadditive := fun h ↦ by
  have hlt := (EditCost.isStrictEdgeSubadditive_iff _).mp h ceArc₁ ceArc₂; simp at hlt; linarith

private lemma ceCostWeakSubadd_f2Cost_eq (x : F2Assignment ceGraph₁ ceGraph₂) :
    f2Cost ceCostWeakSubadd x =
      42 - 20 * x.y 0 0 - 10 * x.y 0 1 - 10 * x.y 1 0 - 20 * x.y 1 1 := by
  rw [f2Cost_def, gedGamma_def]
  simp only [Fin.sum_univ_two, sum_ceGraph₁_arcFinset, sum_ceGraph₂_arcFinset,
    ceCostWeakSubadd_vertexSubst, ceCostWeakSubadd_vertexDel, ceCostWeakSubadd_vertexIns,
    ceCostWeakSubadd_edgeSubst, ceCostWeakSubadd_edgeDel, ceCostWeakSubadd_edgeIns]
  norm_num; ring

private lemma ceRow_le_one {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : IsMatchingFeasible Y) :
    Y 0 0 + Y 0 1 ≤ 1 ∧ Y 1 0 + Y 1 1 ≤ 1 :=
  ⟨by simpa [UnitCommitment.rowSum_apply, Fin.sum_univ_two] using hY.rowSum_le_one 0,
   by simpa [UnitCommitment.rowSum_apply, Fin.sum_univ_two] using hY.rowSum_le_one 1⟩

private lemma f2IdOne_isF2Feasible :
    IsF2Feasible (⟨1, fun _ _ ↦ 1⟩ : F2Assignment ceGraph₁ ceGraph₂) := by
  refine (isF2Feasible_iff _).mpr ⟨one_isMatchingFeasible, fun _ _ ↦ Or.inr rfl, ?_, ?_⟩
  · intro e₁ k; rw [ceGraph₁_arcSet_eq e₁, ceGraph₂_arcFinset_eq]
    fin_cases k <;> simp [Matrix.one_apply, Finset.filter_singleton]
  · intro e₁ l; rw [ceGraph₁_arcSet_eq e₁, ceGraph₂_arcFinset_eq]
    fin_cases l <;> simp [Matrix.one_apply, Finset.filter_singleton]

private lemma ceCostWeakSubadd_two_le_f2Cost {x : F2Assignment ceGraph₁ ceGraph₂}
    (hx : IsF2Feasible x) : (2 : ℝ) ≤ f2Cost ceCostWeakSubadd x := by
  rw [ceCostWeakSubadd_f2Cost_eq]
  have hy := hx.isMatchingFeasible; obtain ⟨hr0, hr1⟩ := ceRow_le_one hy
  linarith [hy.le_one 0 0, hy.le_one 1 1]

/-- The assignment `(1, 0)` is F2-optimal under `ceCostWeakSubadd`. -/
theorem ceCostWeakSubadd_isF2Optimal_zero :
    IsF2Optimal ceCostWeakSubadd (⟨1, fun _ _ ↦ 0⟩ : F2Assignment ceGraph₁ ceGraph₂) :=
  (isF2Optimal_iff _ _).mpr ⟨f2Id_isF2Feasible, fun _ hx ↦ by
    rw [ceCostWeakSubadd_f2Cost_eq]; norm_num; exact ceCostWeakSubadd_two_le_f2Cost hx⟩

/-- The assignment `(1, 1)` is also F2-optimal under `ceCostWeakSubadd`. -/
theorem ceCostWeakSubadd_isF2Optimal_one :
    IsF2Optimal ceCostWeakSubadd (⟨1, fun _ _ ↦ 1⟩ : F2Assignment ceGraph₁ ceGraph₂) :=
  (isF2Optimal_iff _ _).mpr ⟨f2IdOne_isF2Feasible, fun _ hx ↦ by
    rw [ceCostWeakSubadd_f2Cost_eq]; norm_num; exact ceCostWeakSubadd_two_le_f2Cost hx⟩

/-- The minimum F2 objective of `ceCostWeakSubadd` is `2`. -/
theorem ceCostWeakSubadd_minF2Cost : minF2Cost ceCostWeakSubadd = 2 := by
  have h := ((isF2Optimal_iff_f2Cost_eq_minF2Cost ceCostWeakSubadd
    (⟨1, fun _ _ ↦ 0⟩ : F2Assignment ceGraph₁ ceGraph₂)).mp ceCostWeakSubadd_isF2Optimal_zero).2
  rw [ceCostWeakSubadd_f2Cost_eq] at h; norm_num at h; exact h.symm

/-- The graph edit distance of `ceCostWeakSubadd` is `2`. -/
theorem ceCostWeakSubadd_graphEditDistance : graphEditDistance ceCostWeakSubadd = 2 :=
  (minF2Cost_eq_graphEditDistance ceCostWeakSubadd).symm.trans ceCostWeakSubadd_minF2Cost

private lemma ceCostWeakSubadd_matchingScore_eq (Y : Matrix (Fin 2) (Fin 2) ℝ) :
    matchingScore (inducedSimilarity ceCostWeakSubadd) Y =
      20 * Y 0 0 + 10 * Y 0 1 + 10 * Y 1 0 + 20 * Y 1 1 := by
  rw [matchingScore_def]
  simp only [Fin.sum_univ_two, sum_ceGraph₁_arcFinset, sum_ceGraph₂_arcFinset,
    inducedSimilarity_vertexSim, inducedSimilarity_edgeSim, ceCostWeakSubadd_vertexSubst,
    ceCostWeakSubadd_vertexDel, ceCostWeakSubadd_vertexIns, ceCostWeakSubadd_edgeSubst,
    ceCostWeakSubadd_edgeDel, ceCostWeakSubadd_edgeIns, ceArc₁_fst, ceArc₂_fst]
  norm_num; ring

/-- The maximum matching score under `inducedSimilarity ceCostWeakSubadd` is `40`. -/
theorem ceCostWeakSubadd_maxMatchingScore :
    maxMatchingScore (inducedSimilarity ceCostWeakSubadd) = 40 := by
  refine le_antisymm (maxMatchingScore_le _ fun Y hY ↦ ?_)
    (le_maxMatchingScore _ one_isMatchingFeasible
      (by rw [ceCostWeakSubadd_matchingScore_eq]; norm_num))
  rw [ceCostWeakSubadd_matchingScore_eq]; obtain ⟨hr0, hr1⟩ := ceRow_le_one hY
  linarith [hY.le_one 0 0, hY.le_one 1 1]

/-- The identity matrix `1` is the unique optimal matching for
`inducedSimilarity ceCostWeakSubadd`. -/
theorem ceCostWeakSubadd_isMatchingOptimal_iff (Y : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMatchingOptimal (inducedSimilarity ceCostWeakSubadd) Y ↔ Y = 1 := by
  rw [isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore,
    ceCostWeakSubadd_maxMatchingScore, ceCostWeakSubadd_matchingScore_eq]
  refine ⟨fun ⟨hY, hscore⟩ ↦ ?_, fun h ↦ h ▸ ⟨one_isMatchingFeasible, by norm_num⟩⟩
  obtain ⟨hr0, hr1⟩ := ceRow_le_one hY
  ext i k; fin_cases i <;> fin_cases k <;> simp <;>
    linarith [hY.le_one 0 0, hY.le_one 1 1, hY.nonneg 0 1, hY.nonneg 1 0]

private lemma isEmpty_equiv_of_unique_gm {α : Type*} (a b : α) (hne : a ≠ b) :
    IsEmpty ({Y : Matrix (Fin 2) (Fin 2) ℝ //
      IsMatchingOptimal (inducedSimilarity ceCostWeakSubadd) Y} ≃ α) :=
  ⟨fun e ↦ hne (e.symm.injective (Subtype.ext (by
    rw [(ceCostWeakSubadd_isMatchingOptimal_iff _).mp (e.symm a).2,
      (ceCostWeakSubadd_isMatchingOptimal_iff _).mp (e.symm b).2])))⟩

/-- Under weak edge subadditivity (`ceCostWeakSubadd`), no bijection exists between optimal GM
matrices and optimal F2 assignments (unique GM optimum `1` vs two distinct F2 optima). -/
theorem erratum3_weak_subadditive_no_bijection :
    IsEmpty ({Y : Matrix (Fin 2) (Fin 2) ℝ //
        IsMatchingOptimal (inducedSimilarity ceCostWeakSubadd) Y} ≃
      {x : F2Assignment ceGraph₁ ceGraph₂ // IsF2Optimal ceCostWeakSubadd x}) :=
  isEmpty_equiv_of_unique_gm
    ⟨⟨1, fun _ _ ↦ 0⟩, ceCostWeakSubadd_isF2Optimal_zero⟩
    ⟨⟨1, fun _ _ ↦ 1⟩, ceCostWeakSubadd_isF2Optimal_one⟩
    fun h ↦ by
      have h01 : (0 : ℝ) = 1 := congrFun (congrFun (congrArg (fun a ↦ a.1.z) h) ceArc₁) ceArc₂
      norm_num at h01

/-- Under weak edge subadditivity (`ceCostWeakSubadd`), no bijection exists between optimal GM
matrices and optimal complete edit paths (unique GM optimum `1` vs `cePathDelIns ≠ cePathSubst`). -/
theorem erratum3_weak_subadditive_no_editPath_bijection :
    IsEmpty ({Y : Matrix (Fin 2) (Fin 2) ℝ //
        IsMatchingOptimal (inducedSimilarity ceCostWeakSubadd) Y} ≃
      {lam : Finset (EditOp ceGraph₁ ceGraph₂) // IsOptimalEditPath ceCostWeakSubadd lam}) :=
  isEmpty_equiv_of_unique_gm
    ⟨cePathDelIns, (isOptimalEditPath_iff_cost_eq_ged _ _).mpr
      ⟨cePathDelIns_isEditPath, by rw [ceCostWeakSubadd_graphEditDistance]; simp; norm_num⟩⟩
    ⟨cePathSubst, (isOptimalEditPath_iff_cost_eq_ged _ _).mpr
      ⟨cePathSubst_isEditPath, by rw [ceCostWeakSubadd_graphEditDistance]; simp⟩⟩
    fun h ↦ substEdge_not_mem_cePathDelIns ((Subtype.mk.inj h).symm ▸ by simp)

end Erratum3

end AttributedGraph

end Papers.arxiv_2104_06186
