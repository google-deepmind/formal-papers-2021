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

public import Papers.arxiv_2104_06186.BenchmarkDefs
public import Papers.arxiv_2104_06186.UnificationEquiv

/-!
# Concrete Benchmarks for Graph Matching and Edit Distance Unification

Concrete finite-digraph benchmarks and intended-domain non-vacuity witnesses for the
unification of Graph Matching (GM) and Graph Edit Distance (GED) (`arXiv:2104.06186v2`).

## Main declarations

All declarations live in `Papers.arxiv_2104_06186.AttributedGraph`:

- **Figure 2 illustration (`fig2Graph₁`, `fig2Graph₂`, `fig2Cost`)**:
  `fig2Cost_isStrictEdgeSubadditive`, `fig2_gedGamma`, `fig2_editPathCost_trivialEditPath`,
  `fig2OptY`, `fig2OptY_isMatchingFeasible`, `fig2AltY`, `fig2AltY_isMatchingFeasible`,
  `fig2_matchingScore_eq`, `fig2_matchingScore_fig2OptY`, `fig2_matchingScore_fig2AltY`,
  `fig2_maxMatchingScore`, `fig2OptY_isMatchingOptimal`, `fig2_isMatchingOptimal_unique`,
  `fig2_graphEditDistance`, `fig2_minF2Cost`, `fig2_maxF2PrimeScore`, `fig2OptEditPath`,
  `fig2OptEditPath_isOptimal`, `fig2OptEditPath_cost`,
  `fig2OptEditPath_mem_substVertex_zero_one`, `fig2OptEditPath_not_mem_substVertex_zero_zero`,
  `fig2_f2Cost_liftF2_fig2AltY`.
- **GREC-style 2D Euclidean benchmark (`eucGraph₁`, `eucGraph₂`, `eucCost`)**:
  canonical directed-arc handles `eucArc101`, `eucArc112`, `eucArc202`, `eucArc221`,
  `eucArc210`, `euc_gedGamma`, `eucOptEquiv`, `eucOptY`, `eucOptY_isMatchingFeasible`,
  `euc_matchingScore_eucOptY`, `euc_f2Cost_liftF2_eucOptY`, `euc_five_le_f1Cost`,
  `euc_minF1Cost`, `euc_minF2Cost`, `euc_graphEditDistance`, `euc_maxMatchingScore`,
  `euc_maxF2PrimeScore`, `eucOptY_isMatchingOptimal`, `eucOptEditPath`,
  `eucOptEditPath_isOptimal`, `eucOptEditPath_cost`, `eucOptEditPathDigraphIso`,
  `eucOptEditPath_vertexLabel_eq`, `eucOptEditPath_edgeLabel_eq`, and explicit vertex/arc
  substitution membership lemmas.
- **Joint intended-domain unification and converse witnesses**:
  `euc_inducedSimilarity_edgeSim_pos`, `euc_inducedSimilarity_isEdgeNonneg`,
  `euc_converse_ofSimilarity_ged`, `euc_converse_ofSimilarity_isOptimalEditPath`.

## Source correspondence

- `elsarticle-template-1-num.tex`:
  - Section 5 (Figure 2 / compiled Figure 1, `gmandsubgmproposition3v3.PNG`): Figure 2 GED/GM
    comparison (`fig2OptY`, `fig2AltY`, `fig2_gedGamma`, `fig2_editPathCost_trivialEditPath`
    [Solution 3], `fig2_maxMatchingScore`, `fig2_graphEditDistance`,
    `fig2_isMatchingOptimal_unique`, `fig2OptEditPath`, `fig2_f2Cost_liftF2_fig2AltY`).
  - Section 5 (Proposition 1) and Section 6 (GREC 2D Euclidean benchmark):
    3-vertex 2D Euclidean attributed digraphs `eucGraph₁`, `eucGraph₂`, edit cost `eucCost`,
    optimal correspondence `eucOptEquiv` / `eucOptY` / `eucOptEditPath` and its induced digraph
    isomorphism `eucOptEditPathDigraphIso`, pigeonhole lower bound `euc_five_le_f1Cost`, and
    converse `EditCost.ofSimilarity` witnesses.

## Formalization notes

None. The concrete instances satisfy strict edge subadditivity (`fig2Cost` vacuously; `eucCost`
strictly) and positive induced edge similarities, so all forward and converse unification
theorems apply without discrepancy.
-/

public section

namespace Papers.arxiv_2104_06186

open Finset PaperLib

namespace AttributedGraph

/-! ### Part 1: Figure 2 benchmark (`fig2Graph₁`, `fig2Graph₂`, `fig2Cost`) -/

section Figure2Benchmark

/-- `fig2Cost` is vacuously strictly edge subadditive since `fig2Graph₁` has no arcs. -/
theorem fig2Cost_isStrictEdgeSubadditive : fig2Cost.IsStrictEdgeSubadditive :=
  (EditCost.isStrictEdgeSubadditive_iff fig2Cost).mpr fun e₁ _ ↦ False.elim e₁.2

/-- The constant offset `gedGamma fig2Cost` equals `50`. -/
theorem fig2_gedGamma : gedGamma fig2Cost = 50 := by
  rw [gedGamma_def, Fin.sum_univ_one, Fin.sum_univ_two,
    fig2Graph₁_arcFinset, fig2Graph₂_arcFinset]
  simp only [Finset.sum_empty, fig2Cost_vertexDel_zero, fig2Cost_vertexIns_zero,
    fig2Cost_vertexIns_one]
  norm_num

/-- The trivial delete-all/insert-all edit path between `fig2Graph₁` and `fig2Graph₂` has edit-path
cost `50 = gedGamma fig2Cost`. -/
theorem fig2_editPathCost_trivialEditPath :
    editPathCost fig2Cost (trivialEditPath fig2Graph₁ fig2Graph₂) = 50 := by
  rw [editPathCost_trivialEditPath, ← gedGamma_def, fig2_gedGamma]

/-- Optimal matching matrix on `fig2Graph₁` and `fig2Graph₂`, assigning vertex `0` of `fig2Graph₁`
to vertex `1` of `fig2Graph₂`. -/
@[expose] def fig2OptY : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ k ↦ if k = 1 then 1 else 0

@[simp]
theorem fig2OptY_apply (i : Fin 1) (k : Fin 2) :
    fig2OptY i k = if k = 1 then 1 else 0 := rfl

/-- Alternative matching matrix on `fig2Graph₁` and `fig2Graph₂`, assigning vertex `0` of
`fig2Graph₁` to vertex `0` of `fig2Graph₂`. -/
@[expose] def fig2AltY : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ k ↦ if k = 0 then 1 else 0

@[simp]
theorem fig2AltY_apply (i : Fin 1) (k : Fin 2) :
    fig2AltY i k = if k = 0 then 1 else 0 := rfl

private lemma isMatchingFeasible_fin1_fin2_ite (k₀ : Fin 2) :
    IsMatchingFeasible (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k = k₀ then (1 : ℝ) else 0) := by
  rw [isMatchingFeasible_iff, UnitCommitment.isBinaryMatrix_iff]
  refine ⟨fun _ k ↦ by dsimp; split_ifs <;> simp, fun k ↦ ?_, fun _ ↦ ?_⟩
  · rw [UnitCommitment.colSum_apply, Fin.sum_univ_one]
    dsimp
    split_ifs <;> norm_num
  · rw [UnitCommitment.rowSum_apply, Fin.sum_univ_two]
    fin_cases k₀ <;> simp

/-- `fig2OptY` is a feasible partial-assignment matrix. -/
theorem fig2OptY_isMatchingFeasible : IsMatchingFeasible fig2OptY :=
  isMatchingFeasible_fin1_fin2_ite 1

/-- `fig2AltY` is a feasible partial-assignment matrix. -/
theorem fig2AltY_isMatchingFeasible : IsMatchingFeasible fig2AltY :=
  isMatchingFeasible_fin1_fin2_ite 0

/-- Exact formula for the induced matching score on `fig2Graph₁` and `fig2Graph₂`:
`20 * Y 0 0 + 30 * Y 0 1`. -/
theorem fig2_matchingScore_eq (Y : Matrix (Fin 1) (Fin 2) ℝ) :
    matchingScore (inducedSimilarity fig2Cost) Y = 20 * Y 0 0 + 30 * Y 0 1 := by
  rw [matchingScore_def, Fin.sum_univ_one, Fin.sum_univ_two,
    fig2Graph₁_arcFinset, fig2Graph₂_arcFinset]
  simp only [Finset.sum_empty, add_zero, inducedSimilarity_vertexSim,
    fig2Cost_vertexSubst_zero_zero, fig2Cost_vertexSubst_zero_one,
    fig2Cost_vertexDel_zero, fig2Cost_vertexIns_zero, fig2Cost_vertexIns_one]
  ring

/-- The matching score of `fig2OptY` under `inducedSimilarity fig2Cost` equals `30`. -/
theorem fig2_matchingScore_fig2OptY :
    matchingScore (inducedSimilarity fig2Cost) fig2OptY = 30 := by
  rw [fig2_matchingScore_eq]
  simp only [fig2OptY_apply]
  norm_num

/-- The matching score of `fig2AltY` under `inducedSimilarity fig2Cost` equals `20`. -/
theorem fig2_matchingScore_fig2AltY :
    matchingScore (inducedSimilarity fig2Cost) fig2AltY = 20 := by
  rw [fig2_matchingScore_eq]
  simp only [fig2AltY_apply]
  norm_num

/-- The maximum matching score for `inducedSimilarity fig2Cost` equals `30`. -/
theorem fig2_maxMatchingScore :
    maxMatchingScore (inducedSimilarity fig2Cost) = 30 := by
  refine le_antisymm (maxMatchingScore_le _ fun Y hY ↦ ?_)
    (le_maxMatchingScore _ fig2OptY_isMatchingFeasible fig2_matchingScore_fig2OptY.ge)
  rw [fig2_matchingScore_eq]
  have hrow : Y 0 0 + Y 0 1 ≤ 1 := by
    simpa [UnitCommitment.rowSum_apply, Fin.sum_univ_two] using hY.rowSum_le_one 0
  linarith [hY.nonneg 0 0, hY.nonneg 0 1]

/-- `fig2OptY` is matching-optimal for `inducedSimilarity fig2Cost`. -/
theorem fig2OptY_isMatchingOptimal :
    IsMatchingOptimal (inducedSimilarity fig2Cost) fig2OptY :=
  (isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore _ _).mpr
    ⟨fig2OptY_isMatchingFeasible, fig2_matchingScore_fig2OptY.trans fig2_maxMatchingScore.symm⟩

/-- `fig2OptY` is the unique matching-optimal matrix for `inducedSimilarity fig2Cost`. -/
theorem fig2_isMatchingOptimal_unique :
    ∀ Y, IsMatchingOptimal (inducedSimilarity fig2Cost) Y → Y = fig2OptY := by
  intro Y hopt
  obtain ⟨hY, hscore⟩ := (isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore _ _).mp hopt
  rw [fig2_matchingScore_eq, fig2_maxMatchingScore] at hscore
  have hrow : Y 0 0 + Y 0 1 ≤ 1 := by
    simpa [UnitCommitment.rowSum_apply, Fin.sum_univ_two] using hY.rowSum_le_one 0
  have h00 : Y 0 0 = 0 := by linarith [hY.nonneg 0 0, hY.nonneg 0 1]
  have h01 : Y 0 1 = 1 := by linarith
  ext i k
  fin_cases i
  fin_cases k
  · simpa [fig2OptY_apply] using h00
  · simpa [fig2OptY_apply] using h01

/-- The graph edit distance under `fig2Cost` equals `20`. -/
theorem fig2_graphEditDistance : graphEditDistance fig2Cost = 20 := by
  rw [graphEditDistance_eq_gedGamma_sub_maxMatchingScore fig2Cost_isEdgeSubadditive,
    fig2_gedGamma, fig2_maxMatchingScore]
  norm_num

/-- The minimum F2 objective value under `fig2Cost` equals `20`. -/
theorem fig2_minF2Cost : minF2Cost fig2Cost = 20 :=
  (minF2Cost_eq_graphEditDistance fig2Cost).trans fig2_graphEditDistance

/-- The maximum F2' score under `fig2Cost` equals `30`. -/
theorem fig2_maxF2PrimeScore : maxF2PrimeScore fig2Cost = 30 :=
  (maxF2PrimeScore_eq_maxMatchingScore fig2Cost_isEdgeSubadditive).trans fig2_maxMatchingScore

/-- Canonical optimal complete edit path for `fig2Cost` corresponding to `fig2OptY`. -/
noncomputable def fig2OptEditPath : Finset (EditOp fig2Graph₁ fig2Graph₂) :=
  (optimalMatchingEquivOptimalEditPath fig2Graph₁ fig2Graph₂ fig2Cost
    fig2Cost_isStrictEdgeSubadditive ⟨fig2OptY, fig2OptY_isMatchingOptimal⟩).1

/-- `fig2OptEditPath` is an optimal complete edit path under `fig2Cost`. -/
theorem fig2OptEditPath_isOptimal : IsOptimalEditPath fig2Cost fig2OptEditPath :=
  (optimalMatchingEquivOptimalEditPath fig2Graph₁ fig2Graph₂ fig2Cost
    fig2Cost_isStrictEdgeSubadditive ⟨fig2OptY, fig2OptY_isMatchingOptimal⟩).2

/-- The edit-path cost of `fig2OptEditPath` under `fig2Cost` equals `20`. -/
theorem fig2OptEditPath_cost : editPathCost fig2Cost fig2OptEditPath = 20 :=
  ((isOptimalEditPath_iff_cost_eq_ged fig2Cost fig2OptEditPath).mp
    fig2OptEditPath_isOptimal).2.trans fig2_graphEditDistance

/-- `fig2OptEditPath` substitutes vertex `0` of `fig2Graph₁` with vertex `1` of `fig2Graph₂`. -/
theorem fig2OptEditPath_mem_substVertex_zero_one :
    EditOp.substVertex 0 1 ∈ fig2OptEditPath :=
  (optimalMatchingEquivOptimalEditPath_apply_mem_substVertex_iff fig2Graph₁ fig2Graph₂ fig2Cost
    fig2Cost_isStrictEdgeSubadditive ⟨fig2OptY, fig2OptY_isMatchingOptimal⟩ 0 1).mpr
    (by simp only [fig2OptY_apply]; norm_num)

/-- `fig2OptEditPath` does not substitute vertex `0` of `fig2Graph₁` with vertex `0` of
`fig2Graph₂`. -/
theorem fig2OptEditPath_not_mem_substVertex_zero_zero :
    EditOp.substVertex 0 0 ∉ fig2OptEditPath :=
  (optimalMatchingEquivOptimalEditPath_apply_mem_substVertex_iff fig2Graph₁ fig2Graph₂ fig2Cost
    fig2Cost_isStrictEdgeSubadditive ⟨fig2OptY, fig2OptY_isMatchingOptimal⟩ 0 0).not.mpr
    (by simp only [fig2OptY_apply]; norm_num)

/-- Lifting the alternative matching `fig2AltY` gives an F2 assignment of cost `30`. -/
theorem fig2_f2Cost_liftF2_fig2AltY :
    f2Cost fig2Cost (liftF2 fig2Graph₁ fig2Graph₂ fig2AltY) = 30 := by
  rw [f2Cost_liftF2, fig2_gedGamma, fig2_matchingScore_fig2AltY]
  norm_num

end Figure2Benchmark

/-! ### Part 2: GREC-style 2D Euclidean benchmark (`eucGraph₁`, `eucGraph₂`, `eucCost`) -/

section EuclideanBenchmark

/-- Directed arc `(0, 1)` of `eucGraph₁` (with Euclidean edge length `3`). -/
@[expose] def eucArc101 : eucGraph₁.digraph.arcSet := ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩

/-- Directed arc `(1, 2)` of `eucGraph₁` (with Euclidean edge length `5`). -/
@[expose] def eucArc112 : eucGraph₁.digraph.arcSet := ⟨(1, 2), Or.inr ⟨rfl, rfl⟩⟩

/-- Directed arc `(0, 2)` of `eucGraph₂` (with Euclidean edge length `3`). -/
@[expose] def eucArc202 : eucGraph₂.digraph.arcSet := ⟨(0, 2), Or.inl ⟨rfl, rfl⟩⟩

/-- Directed arc `(2, 1)` of `eucGraph₂` (with Euclidean edge length `5`). -/
@[expose] def eucArc221 : eucGraph₂.digraph.arcSet := ⟨(2, 1), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Directed arc `(1, 0)` of `eucGraph₂` (with Euclidean edge length `4`). -/
@[expose] def eucArc210 : eucGraph₂.digraph.arcSet := ⟨(1, 0), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

@[simp]
theorem eucArc101_fst : eucArc101.1 = (0, 1) := rfl

@[simp]
theorem eucArc112_fst : eucArc112.1 = (1, 2) := rfl

@[simp]
theorem eucArc202_fst : eucArc202.1 = (0, 2) := rfl

@[simp]
theorem eucArc221_fst : eucArc221.1 = (2, 1) := rfl

@[simp]
theorem eucArc210_fst : eucArc210.1 = (1, 0) := rfl

@[simp]
theorem eucGraph₁_edgeLabel_101 : eucGraph₁.edgeLabel eucArc101 = 3 :=
  eucGraph₁_edgeLabel_zero_one (Or.inl ⟨rfl, rfl⟩)

@[simp]
theorem eucGraph₁_edgeLabel_112 : eucGraph₁.edgeLabel eucArc112 = 5 :=
  eucGraph₁_edgeLabel_one_two (Or.inr ⟨rfl, rfl⟩)

@[simp]
theorem eucGraph₂_edgeLabel_202 : eucGraph₂.edgeLabel eucArc202 = 3 :=
  eucGraph₂_edgeLabel_zero_two (Or.inl ⟨rfl, rfl⟩)

@[simp]
theorem eucGraph₂_edgeLabel_221 : eucGraph₂.edgeLabel eucArc221 = 5 :=
  eucGraph₂_edgeLabel_two_one (Or.inr (Or.inl ⟨rfl, rfl⟩))

@[simp]
theorem eucGraph₂_edgeLabel_210 : eucGraph₂.edgeLabel eucArc210 = 4 :=
  eucGraph₂_edgeLabel_one_zero (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- The two arcs `eucArc101` and `eucArc112` of `eucGraph₁` are distinct. -/
theorem eucArc101_ne_eucArc112 : eucArc101 ≠ eucArc112 := by
  intro h
  have h1 := congrArg (fun e : eucGraph₁.digraph.arcSet ↦ e.1.1) h
  simp only [eucArc101_fst, eucArc112_fst] at h1
  norm_num at h1

/-- `eucArc202` and `eucArc221` are distinct arcs of `eucGraph₂`. -/
theorem eucArc202_ne_eucArc221 : eucArc202 ≠ eucArc221 := by
  intro h
  have h1 := congrArg (fun e : eucGraph₂.digraph.arcSet ↦ e.1.1) h
  simp only [eucArc202_fst, eucArc221_fst] at h1
  norm_num at h1

/-- `eucArc202` and `eucArc210` are distinct arcs of `eucGraph₂`. -/
theorem eucArc202_ne_eucArc210 : eucArc202 ≠ eucArc210 := by
  intro h
  have h1 := congrArg (fun e : eucGraph₂.digraph.arcSet ↦ e.1.1) h
  simp only [eucArc202_fst, eucArc210_fst] at h1
  norm_num at h1

/-- `eucArc221` and `eucArc210` are distinct arcs of `eucGraph₂`. -/
theorem eucArc221_ne_eucArc210 : eucArc221 ≠ eucArc210 := by
  intro h
  have h1 := congrArg (fun e : eucGraph₂.digraph.arcSet ↦ e.1.1) h
  simp only [eucArc221_fst, eucArc210_fst] at h1
  norm_num at h1

@[simp]
theorem sum_eucGraph₁_arcFinset {M : Type*} [AddCommMonoid M]
    (f : eucGraph₁.digraph.arcSet → M) :
    ∑ e ∈ eucGraph₁.arcFinset, f e = f eucArc101 + f eucArc112 := by
  rw [eucGraph₁_arcFinset_eq]
  exact Finset.sum_pair eucArc101_ne_eucArc112

@[simp]
theorem sum_eucGraph₂_arcFinset {M : Type*} [AddCommMonoid M]
    (f : eucGraph₂.digraph.arcSet → M) :
    ∑ e ∈ eucGraph₂.arcFinset, f e = f eucArc202 + f eucArc221 + f eucArc210 := by
  rw [eucGraph₂_arcFinset_eq]
  have hnot : eucArc202 ∉ ({eucArc221, eucArc210} : Finset eucGraph₂.digraph.arcSet) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨eucArc202_ne_eucArc221, eucArc202_ne_eucArc210⟩
  exact (Finset.sum_insert hnot).trans
    ((congrArg (f eucArc202 + ·) (Finset.sum_pair eucArc221_ne_eucArc210)).trans
      (add_assoc _ _ _).symm)

/-- The constant offset `gedGamma eucCost` equals `85`. -/
theorem euc_gedGamma : gedGamma eucCost = 85 := by
  rw [gedGamma_def, Fin.sum_univ_three, Fin.sum_univ_three,
    sum_eucGraph₁_arcFinset, sum_eucGraph₂_arcFinset]
  simp only [eucCost_vertexDel, eucCost_vertexIns, eucCost_edgeDel, eucCost_edgeIns]
  norm_num

/-- Isometry-preserving vertex bijection `Fin 3 ≃ Fin 3` mapping `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 1`
between `eucGraph₁` and `eucGraph₂`. -/
@[expose] def eucOptEquiv : Fin 3 ≃ Fin 3 where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
  invFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

@[simp]
theorem eucOptEquiv_zero : eucOptEquiv 0 = 0 := rfl

@[simp]
theorem eucOptEquiv_one : eucOptEquiv 1 = 2 := rfl

@[simp]
theorem eucOptEquiv_two : eucOptEquiv 2 = 1 := rfl

/-- Optimal permutation matching matrix induced by `eucOptEquiv`. -/
@[expose] noncomputable def eucOptY : Matrix (Fin 3) (Fin 3) ℝ :=
  equivToMatchingMatrix eucOptEquiv

/-- Definitional unfolding of `eucOptY`. -/
lemma eucOptY_def : eucOptY = equivToMatchingMatrix eucOptEquiv := rfl

/-- `eucOptY` is a feasible partial-assignment matrix. -/
theorem eucOptY_isMatchingFeasible : IsMatchingFeasible eucOptY :=
  equivToMatchingMatrix_isMatchingFeasible eucOptEquiv

@[simp]
theorem eucOptY_apply (i k : Fin 3) :
    eucOptY i k = if eucOptEquiv i = k then 1 else 0 := by
  classical
  rw [eucOptY_def, equivToMatchingMatrix_apply]
  split_ifs <;> simp_all

/-- Entry `(0, 0)` of `eucOptY` equals `1`. -/
theorem eucOptY_zero_zero : eucOptY 0 0 = 1 := by
  simp only [eucOptY_apply, eucOptEquiv_zero, ↓reduceIte]

/-- Entry `(1, 2)` of `eucOptY` equals `1`. -/
theorem eucOptY_one_two : eucOptY 1 2 = 1 := by
  simp only [eucOptY_apply, eucOptEquiv_one, ↓reduceIte]

/-- Entry `(2, 1)` of `eucOptY` equals `1`. -/
theorem eucOptY_two_one : eucOptY 2 1 = 1 := by
  simp only [eucOptY_apply, eucOptEquiv_two, ↓reduceIte]

/-- The matching score of `eucOptY` under `inducedSimilarity eucCost` equals `80`. -/
theorem euc_matchingScore_eucOptY :
    matchingScore (inducedSimilarity eucCost) eucOptY = 80 := by
  rw [matchingScore_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, sum_eucGraph₁_arcFinset, sum_eucGraph₂_arcFinset,
    inducedSimilarity_vertexSim, inducedSimilarity_edgeSim,
    eucArc101_fst, eucArc112_fst, eucArc202_fst, eucArc221_fst, eucArc210_fst,
    eucOptY_apply, eucOptEquiv_zero, eucOptEquiv_one, eucOptEquiv_two,
    eucCost_vertexDel, eucCost_vertexIns, eucCost_edgeSubst, eucCost_edgeDel, eucCost_edgeIns,
    eucGraph₁_edgeLabel_101, eucGraph₁_edgeLabel_112,
    eucGraph₂_edgeLabel_202, eucGraph₂_edgeLabel_221, eucGraph₂_edgeLabel_210,
    eucCost_vertexSubst_zero_zero, eucCost_vertexSubst_zero_one, eucCost_vertexSubst_zero_two,
    eucCost_vertexSubst_one_zero, eucCost_vertexSubst_one_one, eucCost_vertexSubst_one_two,
    eucCost_vertexSubst_two_zero, eucCost_vertexSubst_two_one, eucCost_vertexSubst_two_two]
  norm_num

/-- The F2 objective value of `liftF2 eucGraph₁ eucGraph₂ eucOptY` under `eucCost` equals `5`. -/
theorem euc_f2Cost_liftF2_eucOptY :
    f2Cost eucCost (liftF2 eucGraph₁ eucGraph₂ eucOptY) = 5 := by
  rw [f2Cost_liftF2, euc_gedGamma, euc_matchingScore_eucOptY]
  norm_num

/-- Pigeonhole lower bound: every F1-feasible assignment between `eucGraph₁` (`2` arcs) and
`eucGraph₂` (`3` arcs) must insert at least one arc of `eucGraph₂`, incurring cost at least `5`.
-/
theorem euc_five_le_f1Cost :
    ∀ x : F1Assignment eucGraph₁ eucGraph₂, IsF1Feasible x → (5 : ℝ) ≤ f1Cost eucCost x := by
  intro x hx
  have hx' := (isF1Feasible_iff x).mp hx
  have hy := hx.isMatchingFeasible
  obtain ⟨hvs, hvd, hvi, hes, hed, hei⟩ := (EditCost.isNonneg_iff eucCost).mp eucCost_isNonneg
  have h1 : 0 ≤ ∑ i : Fin 3, ∑ k : Fin 3, eucCost.vertexSubst i k * x.y i k :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hvs i k) (hy.nonneg i k)
  have h2 : 0 ≤ ∑ e₁ ∈ eucGraph₁.arcFinset, ∑ e₂ ∈ eucGraph₂.arcFinset,
      eucCost.edgeSubst e₁ e₂ * x.z e₁ e₂ :=
    Finset.sum_nonneg fun e₁ _ ↦ Finset.sum_nonneg fun e₂ _ ↦
      mul_nonneg (hes e₁ e₂) (hx.z_nonneg e₁ e₂)
  have h3 : 0 ≤ ∑ i : Fin 3, eucCost.vertexDel i * x.a i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvd i) (hx'.2.2.1.isUnitBoxVec i).1
  have h4 : 0 ≤ ∑ k : Fin 3, eucCost.vertexIns k * x.g k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hvi k) (hx'.2.2.2.2.1.isUnitBoxVec k).1
  have h5 : 0 ≤ ∑ e₁ ∈ eucGraph₁.arcFinset, eucCost.edgeDel e₁ * x.b e₁ :=
    Finset.sum_nonneg fun e₁ _ ↦ mul_nonneg (hed e₁) <| by
      rcases hx'.2.2.2.1 e₁ with hb | hb <;> linarith
  have h6 : ∑ e₂ ∈ eucGraph₂.arcFinset, eucCost.edgeIns e₂ * x.h e₂ =
      5 * ∑ e₂ ∈ eucGraph₂.arcFinset, x.h e₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [eucCost_edgeIns]
  have hf1 : 5 * ∑ e₂ ∈ eucGraph₂.arcFinset, x.h e₂ ≤ f1Cost eucCost x := by
    rw [f1Cost_def, h6]
    linarith
  have hsum_h : (1 : ℝ) ≤ ∑ e₂ ∈ eucGraph₂.arcFinset, x.h e₂ := by
    have heq : ∑ e₂ ∈ eucGraph₂.arcFinset, x.h e₂ =
        (eucGraph₂.arcFinset.card : ℝ) -
          ∑ e₁ ∈ eucGraph₁.arcFinset, ∑ e₂ ∈ eucGraph₂.arcFinset, x.z e₁ e₂ := by
      calc
        ∑ e₂ ∈ eucGraph₂.arcFinset, x.h e₂
            = ∑ e₂ ∈ eucGraph₂.arcFinset, (1 - ∑ e₁ ∈ eucGraph₁.arcFinset, x.z e₁ e₂) :=
              Finset.sum_congr rfl fun e₂ _ ↦ hx.h_eq e₂
        _ = (∑ _e₂ ∈ eucGraph₂.arcFinset, (1 : ℝ)) -
              ∑ e₂ ∈ eucGraph₂.arcFinset, ∑ e₁ ∈ eucGraph₁.arcFinset, x.z e₁ e₂ := by
              rw [Finset.sum_sub_distrib]
        _ = (eucGraph₂.arcFinset.card : ℝ) -
              ∑ e₁ ∈ eucGraph₁.arcFinset, ∑ e₂ ∈ eucGraph₂.arcFinset, x.z e₁ e₂ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm]
    have hle : ∑ e₁ ∈ eucGraph₁.arcFinset, ∑ e₂ ∈ eucGraph₂.arcFinset, x.z e₁ e₂ ≤
        (eucGraph₁.arcFinset.card : ℝ) := by
      calc
        ∑ e₁ ∈ eucGraph₁.arcFinset, ∑ e₂ ∈ eucGraph₂.arcFinset, x.z e₁ e₂
            ≤ ∑ _e₁ ∈ eucGraph₁.arcFinset, (1 : ℝ) :=
              Finset.sum_le_sum fun e₁ _ ↦ hx.z_rightSum_le_one e₁
        _ = (eucGraph₁.arcFinset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [eucGraph₂_arcFinset_card] at heq
    rw [eucGraph₁_arcFinset_card] at hle
    simp only [Nat.cast_ofNat] at heq hle
    linarith
  linarith

/-- The minimum F1 objective value under `eucCost` equals `5`. -/
theorem euc_minF1Cost : minF1Cost eucCost = 5 := by
  refine le_antisymm ?_ (le_minF1Cost eucCost euc_five_le_f1Cost)
  rw [← minF2Cost_eq_minF1Cost]
  exact (minF2Cost_le eucCost (liftF2_isF2Feasible eucOptY_isMatchingFeasible)).trans_eq
    euc_f2Cost_liftF2_eucOptY

/-- The minimum F2 objective value under `eucCost` equals `5`. -/
theorem euc_minF2Cost : minF2Cost eucCost = 5 :=
  (minF2Cost_eq_minF1Cost eucCost).trans euc_minF1Cost

/-- The graph edit distance under `eucCost` equals `5`. -/
theorem euc_graphEditDistance : graphEditDistance eucCost = 5 :=
  (minF1Cost_eq_graphEditDistance eucCost).symm.trans euc_minF1Cost

/-- The maximum matching score for `inducedSimilarity eucCost` equals `80`. -/
theorem euc_maxMatchingScore :
    maxMatchingScore (inducedSimilarity eucCost) = 80 := by
  rw [maxMatchingScore_inducedSimilarity eucCost_isEdgeSubadditive,
    euc_gedGamma, euc_graphEditDistance]
  norm_num

/-- The maximum F2' score under `eucCost` equals `80`. -/
theorem euc_maxF2PrimeScore : maxF2PrimeScore eucCost = 80 :=
  (maxF2PrimeScore_eq_maxMatchingScore eucCost_isEdgeSubadditive).trans euc_maxMatchingScore

/-- `eucOptY` is matching-optimal for `inducedSimilarity eucCost`. -/
theorem eucOptY_isMatchingOptimal :
    IsMatchingOptimal (inducedSimilarity eucCost) eucOptY :=
  (isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore _ _).mpr
    ⟨eucOptY_isMatchingFeasible, euc_matchingScore_eucOptY.trans euc_maxMatchingScore.symm⟩

/-- Canonical optimal complete edit path for `eucCost` corresponding to `eucOptY`. -/
noncomputable def eucOptEditPath : Finset (EditOp eucGraph₁ eucGraph₂) :=
  (optimalMatchingEquivOptimalEditPath eucGraph₁ eucGraph₂ eucCost
    eucCost_isStrictEdgeSubadditive ⟨eucOptY, eucOptY_isMatchingOptimal⟩).1

/-- `eucOptEditPath` is an optimal complete edit path under `eucCost`. -/
theorem eucOptEditPath_isOptimal : IsOptimalEditPath eucCost eucOptEditPath :=
  (optimalMatchingEquivOptimalEditPath eucGraph₁ eucGraph₂ eucCost
    eucCost_isStrictEdgeSubadditive ⟨eucOptY, eucOptY_isMatchingOptimal⟩).2

/-- The edit-path cost of `eucOptEditPath` under `eucCost` equals `5`. -/
theorem eucOptEditPath_cost : editPathCost eucCost eucOptEditPath = 5 :=
  ((isOptimalEditPath_iff_cost_eq_ged eucCost eucOptEditPath).mp
    eucOptEditPath_isOptimal).2.trans euc_graphEditDistance

/-- Applying `eucOptEditPath` to `eucGraph₁` yields a digraph isomorphic to `eucGraph₂.digraph`. -/
noncomputable def eucOptEditPathDigraphIso :
    (applyEditPath eucGraph₁ eucGraph₂ eucOptEditPath
      eucOptEditPath_isOptimal.1).digraph.Iso eucGraph₂.digraph :=
  applyEditPathDigraphIso eucGraph₁ eucGraph₂ eucOptEditPath eucOptEditPath_isOptimal.1

/-- Vertex labels of the edited graph under `eucOptEditPath` match `eucGraph₂.vertexLabel` along
`eucOptEditPathDigraphIso`. -/
theorem eucOptEditPath_vertexLabel_eq
    (x : EditedVertex eucGraph₁ eucGraph₂ eucOptEditPath) :
    (applyEditPath eucGraph₁ eucGraph₂ eucOptEditPath
      eucOptEditPath_isOptimal.1).vertexLabel x =
      eucGraph₂.vertexLabel (eucOptEditPathDigraphIso x) :=
  applyEditPath_vertexLabel_eq eucGraph₁ eucGraph₂ eucOptEditPath eucOptEditPath_isOptimal.1 x

/-- Edge labels of the edited graph under `eucOptEditPath` match `eucGraph₂.edgeLabel` along
`eucOptEditPathDigraphIso`. -/
theorem eucOptEditPath_edgeLabel_eq
    (e : (applyEditPath eucGraph₁ eucGraph₂ eucOptEditPath
      eucOptEditPath_isOptimal.1).digraph.arcSet)
    (e₂ : eucGraph₂.digraph.arcSet)
    (he : e₂.1 = (eucOptEditPathDigraphIso e.1.1, eucOptEditPathDigraphIso e.1.2)) :
    (applyEditPath eucGraph₁ eucGraph₂ eucOptEditPath
      eucOptEditPath_isOptimal.1).edgeLabel e = eucGraph₂.edgeLabel e₂ :=
  applyEditPath_edgeLabel_eq eucGraph₁ eucGraph₂ eucOptEditPath
    eucOptEditPath_isOptimal.1 e e₂ he

/-- `eucOptEditPath` substitutes vertex `0` of `eucGraph₁` with vertex `0` of `eucGraph₂`. -/
theorem eucOptEditPath_mem_substVertex_zero_zero :
    EditOp.substVertex 0 0 ∈ eucOptEditPath :=
  (optimalMatchingEquivOptimalEditPath_apply_mem_substVertex_iff eucGraph₁ eucGraph₂ eucCost
    eucCost_isStrictEdgeSubadditive ⟨eucOptY, eucOptY_isMatchingOptimal⟩ 0 0).mpr
    eucOptY_zero_zero

/-- `eucOptEditPath` substitutes vertex `1` of `eucGraph₁` with vertex `2` of `eucGraph₂`. -/
theorem eucOptEditPath_mem_substVertex_one_two :
    EditOp.substVertex 1 2 ∈ eucOptEditPath :=
  (optimalMatchingEquivOptimalEditPath_apply_mem_substVertex_iff eucGraph₁ eucGraph₂ eucCost
    eucCost_isStrictEdgeSubadditive ⟨eucOptY, eucOptY_isMatchingOptimal⟩ 1 2).mpr
    eucOptY_one_two

/-- `eucOptEditPath` substitutes vertex `2` of `eucGraph₁` with vertex `1` of `eucGraph₂`. -/
theorem eucOptEditPath_mem_substVertex_two_one :
    EditOp.substVertex 2 1 ∈ eucOptEditPath :=
  (optimalMatchingEquivOptimalEditPath_apply_mem_substVertex_iff eucGraph₁ eucGraph₂ eucCost
    eucCost_isStrictEdgeSubadditive ⟨eucOptY, eucOptY_isMatchingOptimal⟩ 2 1).mpr
    eucOptY_two_one

/-- `eucOptEditPath` substitutes arc `eucArc101` of `eucGraph₁` with `eucArc202` of `eucGraph₂`.
-/
theorem eucOptEditPath_mem_substEdge_101_202 :
    EditOp.substEdge eucArc101 eucArc202 ∈ eucOptEditPath :=
  (optimalMatchingEquivOptimalEditPath_apply_mem_substEdge_iff eucGraph₁ eucGraph₂ eucCost
    eucCost_isStrictEdgeSubadditive ⟨eucOptY, eucOptY_isMatchingOptimal⟩
    eucArc101 eucArc202).mpr
    ⟨by simpa only [eucArc101_fst, eucArc202_fst] using eucOptY_zero_zero,
     by simpa only [eucArc101_fst, eucArc202_fst] using eucOptY_one_two⟩

/-- `eucOptEditPath` substitutes arc `eucArc112` of `eucGraph₁` with `eucArc221` of `eucGraph₂`.
-/
theorem eucOptEditPath_mem_substEdge_112_221 :
    EditOp.substEdge eucArc112 eucArc221 ∈ eucOptEditPath :=
  (optimalMatchingEquivOptimalEditPath_apply_mem_substEdge_iff eucGraph₁ eucGraph₂ eucCost
    eucCost_isStrictEdgeSubadditive ⟨eucOptY, eucOptY_isMatchingOptimal⟩
    eucArc112 eucArc221).mpr
    ⟨by simpa only [eucArc112_fst, eucArc221_fst] using eucOptY_one_two,
     by simpa only [eucArc112_fst, eucArc221_fst] using eucOptY_two_one⟩

/-! ### Converse unification witnesses on `(eucGraph₁, eucGraph₂, eucCost)` -/

/-- Every edge similarity of `inducedSimilarity eucCost` is strictly positive. -/
theorem euc_inducedSimilarity_edgeSim_pos :
    ∀ e₁ e₂, 0 < (inducedSimilarity eucCost).edgeSim e₁ e₂ := by
  intro e₁ e₂
  rw [inducedSimilarity_edgeSim]
  linarith [(EditCost.isStrictEdgeSubadditive_iff eucCost).mp eucCost_isStrictEdgeSubadditive e₁ e₂]

/-- `inducedSimilarity eucCost` has nonnegative edge similarities everywhere. -/
theorem euc_inducedSimilarity_isEdgeNonneg :
    (inducedSimilarity eucCost).IsEdgeNonneg :=
  (isEdgeNonneg_inducedSimilarity_iff eucCost).mpr eucCost_isEdgeSubadditive

/-- Joint converse GED-value witness: `graphEditDistance` of the similarity-realizing edit cost
`EditCost.ofSimilarity (inducedSimilarity eucCost)` equals `gedGamma - 80`. -/
theorem euc_converse_ofSimilarity_ged :
    graphEditDistance (EditCost.ofSimilarity (inducedSimilarity eucCost)) =
      gedGamma (EditCost.ofSimilarity (inducedSimilarity eucCost)) - 80 := by
  rw [graphEditDistance_ofSimilarity euc_inducedSimilarity_isEdgeNonneg, euc_maxMatchingScore]

/-- Joint converse optimal edit-path witness under `EditCost.ofSimilarity` on the 2D Euclidean
benchmark. -/
theorem euc_converse_ofSimilarity_isOptimalEditPath :
    IsOptimalEditPath (EditCost.ofSimilarity (inducedSimilarity eucCost))
      ((optimalMatchingEquivOptimalEditPathOfSimilarity eucGraph₁ eucGraph₂
        (inducedSimilarity eucCost) euc_inducedSimilarity_edgeSim_pos
        ⟨eucOptY, eucOptY_isMatchingOptimal⟩).1) :=
  (optimalMatchingEquivOptimalEditPathOfSimilarity eucGraph₁ eucGraph₂
    (inducedSimilarity eucCost) euc_inducedSimilarity_edgeSim_pos
    ⟨eucOptY, eucOptY_isMatchingOptimal⟩).2

end EuclideanBenchmark

end AttributedGraph

end Papers.arxiv_2104_06186
