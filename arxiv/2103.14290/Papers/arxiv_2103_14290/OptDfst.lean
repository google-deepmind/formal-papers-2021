module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Qing Xu, Mengchi Cai, Jiawei
   Wang, Biao Xu, Xiangbin Wu, Jianqiang Wang, Keqiang Li, Chunyu Qi, "A Graph-based
   Conflict-free Cooperation Method for Intelligent Electric Vehicles at Unsignalized
   Intersections", arXiv:2103.14290, https://arxiv.org/abs/2103.14290. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Qing Xu, Mengchi Cai,
Jiawei Wang, Biao Xu, Xiangbin Wu, Jianqiang Wang, Keqiang Li, and Chunyu Qi,
"A Graph-based Conflict-free Cooperation Method for Intelligent Electric Vehicles at
Unsignalized Intersections", arXiv:2103.14290 (v3), https://arxiv.org/abs/2103.14290.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2103_14290.Scenario

/-!
# Optimized Depth-First Spanning Tree Method for Unsignalized Intersections

This module formalizes the Optimized Depth-First Spanning Tree (`OPT-DFST`) algorithm, its
`FIND-OPT-PARENT` subroutine, and the baseline Depth-First Spanning Tree (`DFST`) method of
Xu et al. from Section III.A of Chaoyi Chen et al., *"A Graph-based Conflict-free Cooperation
Method for Intelligent Electric Vehicles at Unsignalized Intersections"* (`arXiv:2103.14290v3`).

Both spanning-tree algorithms are constructed computably via structural iteration across arriving
vehicles so that concrete scenarios evaluate directly in the kernel by `decide`. We prove
spanning-tree conflict feasibility (`IsConflictFeasibleTree`), trajectory disjointness in
`EuclideanSpace ℝ (Fin 2)` for equal-depth vehicles, universal depth and evacuation-depth
domination of `OPT-DFST` over baseline `DFST`, stepwise FIFO local optimality, exact benchmark
evaluations on `exampleOneScenario` (`evacuationDepth` equal to `4` under `OPT-DFST` versus `5`
under `DFST`), and the `O(N ^ 2)` worst-case conflict-check complexity bound.

## Main declarations

* `Papers.arxiv_2103_14290.parentCandidates`,
  `Papers.arxiv_2103_14290.mem_parentCandidates_iff_diverging_or_crossing`,
  `Papers.arxiv_2103_14290.parentCandidates_nonempty`
* `Papers.arxiv_2103_14290.findDfstParent`, `Papers.arxiv_2103_14290.maxDivergingDepth`,
  `Papers.arxiv_2103_14290.crossingDepthSet`, `Papers.arxiv_2103_14290.validOptParents`,
  `Papers.arxiv_2103_14290.validOptParents_nonempty`, `Papers.arxiv_2103_14290.findOptParent`
* `Papers.arxiv_2103_14290.optDfstDepth`, `Papers.arxiv_2103_14290.optDfstParent`,
  `Papers.arxiv_2103_14290.optDfstTree`, `Papers.arxiv_2103_14290.dfstDepth`,
  `Papers.arxiv_2103_14290.dfstParent`, `Papers.arxiv_2103_14290.dfstTree`
* `Papers.arxiv_2103_14290.treeDepth_optDfstTree_eq`,
  `Papers.arxiv_2103_14290.isConflictFeasibleTree_optDfstTree`,
  `Papers.arxiv_2103_14290.treeDepth_dfstTree_eq`,
  `Papers.arxiv_2103_14290.isConflictFeasibleTree_dfstTree`
* `Papers.arxiv_2103_14290.IsConflictFeasibleTree.no_conflict_of_treeDepth_eq`,
  `Papers.arxiv_2103_14290.optDfst_no_conflict_of_treeDepth_eq`,
  `Papers.arxiv_2103_14290.dfst_no_conflict_of_treeDepth_eq`
* `Papers.arxiv_2103_14290.optDfstDepth_le_dfstDepth`,
  `Papers.arxiv_2103_14290.evacuationDepth_optDfstTree_le_dfstTree`,
  `Papers.arxiv_2103_14290.optDfstDepth_le_of_valid_parent`,
  `Papers.arxiv_2103_14290.optDfstDepth_le_of_conflict_free_depth`
* `Papers.arxiv_2103_14290.optDfstDepth_exampleOneScenario`,
  `Papers.arxiv_2103_14290.evacuationDepth_optDfstTree_exampleOneScenario`,
  `Papers.arxiv_2103_14290.dfstDepth_exampleOneScenario`,
  `Papers.arxiv_2103_14290.evacuationDepth_dfstTree_exampleOneScenario`,
  `Papers.arxiv_2103_14290.evacuationDepth_optDfstTree_lt_dfstTree_exampleOneScenario`
* `Papers.arxiv_2103_14290.optDfstStepCount`, `Papers.arxiv_2103_14290.optDfstStepCount_le`,
  `Papers.arxiv_2103_14290.optDfstMaxStepCount_isBigO_sq`

## Source correspondence

Corresponds to `arXiv:2103.14290v3` (`root.tex`, Section III.A,
``, lines 178–262):
* Algorithm 1 (``, lines 200–213) and Algorithm 2 (``,
  lines 216–229): `parentCandidates`, `maxDivergingDepth`, `crossingDepthSet`, `validOptParents`,
  `validOptParents_nonempty`, `findOptParent`, `optDfstDepth`, `optDfstParent`, `optDfstTree`.
* Baseline `DFST` method (lines 188, 258): `findDfstParent`, `dfstDepth`, `dfstParent`, `dfstTree`,
  `optDfstDepth_le_dfstDepth`, `evacuationDepth_optDfstTree_le_dfstTree`.
* Lemma 2 (``, lines 233–236): `isConflictFeasibleTree_optDfstTree`,
  `isConflictFeasibleTree_dfstTree`, `IsConflictFeasibleTree.no_conflict_of_treeDepth_eq`,
  `optDfst_no_conflict_of_treeDepth_eq`, `dfst_no_conflict_of_treeDepth_eq`.
* Example 1 evaluations (``, ``, Fig. 4a–4b, lines 243, 258):
  `optDfstDepth_exampleOneScenario`, `evacuationDepth_optDfstTree_exampleOneScenario`,
  `dfstDepth_exampleOneScenario`, `evacuationDepth_dfstTree_exampleOneScenario`,
  `evacuationDepth_optDfstTree_lt_dfstTree_exampleOneScenario`.
* Remark 1 (lines 260–262): `optDfstDepth_le_of_valid_parent`,
  `optDfstDepth_le_of_conflict_free_depth`, `optDfstStepCount`, `optDfstStepCount_le`,
  `optDfstMaxStepCount_isBigO_sq`.

## Formalization Notes

* Formalization note on the inline prose trace of Example 1 (line 243): for vehicle 5, the
  candidate parent set in `conflictDigraph` is `P_5 = {0, 1, 4}` (as noted on line 258) with depths
  `(0, 1, 3)`, so Algorithm 2 selects parent vertex `1` (rather than `2`, which has no conflict arc
  to `5`) to achieve `d_5 = 2`. In the final sentence of line 243 (tracing vehicle 6), the
  subscripts in `\mathcal{D}_5 = \{0, 5\}`, "vehicle 5", and `d_5 = 4` refer to vehicle 6 with
  `\mathcal{D}_6 = \{5\}` (matching lines 158 and 180), and `P_6 = {1, 4, 5}` with depths
  `(1, 3, 2)`, `d_div = 2`, and `D_swap = {1, 3}` selects parent vertex `4` (`d_4 = 3`, rather than
  `0`) to achieve `d_6 = 4`, matching Fig. 4b and `d_all = 4`.
-/

@[expose] public section

namespace Papers.arxiv_2103_14290

open Finset Function

/-! ### 1. Candidate Parent Sets and Computable `OPT-DFST` / `DFST` Algorithms -/

section Algorithms

variable {N : ℕ}

/-- Characterization of conflict-digraph arcs out of virtual leading vertex `0`. -/
theorem conflictDigraph_adj_zero_succ {S : IntersectionScenario N} {j : Fin N} :
    (conflictDigraph S).Adj 0 j.succ ↔ IsLaneLeader S j := by
  rw [conflictDigraph_adj, unidirDigraph_adj, bidirDigraph_adj]; constructor
  · rintro (⟨k, hk, hmem⟩ | ⟨a, _, ha, -, -⟩)
    · cases Fin.succ_injective _ hk
      rcases mem_divergingSet_iff.mp hmem with ⟨m, -, hm0⟩ | ⟨hlead, -⟩
      · exact absurd hm0 (Fin.succ_ne_zero m)
      · exact hlead
    · exact absurd ha.symm (Fin.succ_ne_zero a)
  · exact fun hlead ↦ .inl ⟨j, rfl, mem_divergingSet_iff.mpr (.inr ⟨hlead, rfl⟩)⟩

/-- Fast computable decidability of adjacency in `conflictDigraph S` via `Fin.cases`. -/
instance instDecidableRelConflictDigraphAdj (S : IntersectionScenario N) :
    DecidableRel (conflictDigraph S).Adj := fun x y ↦
  Fin.cases (isFalse fun h ↦ isSource_zero_conflictDigraph S x h)
    (fun _ ↦ Fin.cases (decidable_of_iff' _ conflictDigraph_adj_zero_succ)
      (fun _ ↦ decidable_of_iff' _ conflictDigraph_adj_succ_succ) x) y

/-- Candidate parent vertices of vehicle `i` in `conflictDigraph S`: vertices `m < i.succ` with a
directed conflict arc `m → i.succ`. -/
def parentCandidates (S : IntersectionScenario N) (i : Fin N) : Finset (Fin (N + 1)) :=
  Finset.univ.filter (fun m ↦ m < i.succ ∧ (conflictDigraph S).Adj m i.succ)

lemma parentCandidates_def (S : IntersectionScenario N) (i : Fin N) :
    parentCandidates S i =
      Finset.univ.filter (fun m ↦ m < i.succ ∧ (conflictDigraph S).Adj m i.succ) := rfl

@[simp, grind =] theorem mem_parentCandidates_iff {S : IntersectionScenario N} {i : Fin N}
    {m : Fin (N + 1)} :
    m ∈ parentCandidates S i ↔ m < i.succ ∧ (conflictDigraph S).Adj m i.succ := by
  simp [parentCandidates_def]

/-- Every candidate parent `m ∈ parentCandidates S i` satisfies `m < i.succ`. -/
theorem lt_succ_of_mem_parentCandidates {S : IntersectionScenario N} {i : Fin N}
    {m : Fin (N + 1)} (hm : m ∈ parentCandidates S i) : m < i.succ :=
  (mem_parentCandidates_iff.mp hm).1

/-- Every candidate parent `m ∈ parentCandidates S i` has a conflict arc `m → i.succ`. -/
theorem conflictDigraph_adj_of_mem_parentCandidates {S : IntersectionScenario N} {i : Fin N}
    {m : Fin (N + 1)} (hm : m ∈ parentCandidates S i) : (conflictDigraph S).Adj m i.succ :=
  (mem_parentCandidates_iff.mp hm).2

/-- Decomposition of `parentCandidates S i` into diverging-conflict parents `divergingSet S i` and
earlier crossing-conflict vehicles `m'.succ` with `m' ∈ crossingSet S i`. -/
theorem mem_parentCandidates_iff_diverging_or_crossing {S : IntersectionScenario N} {i : Fin N}
    {m : Fin (N + 1)} :
    m ∈ parentCandidates S i ↔
      m ∈ divergingSet S i ∨ ∃ m' : Fin N, m = m'.succ ∧ m' ∈ crossingSet S i := by
  rw [mem_parentCandidates_iff]; constructor
  · rintro ⟨hlt, hadj⟩; refine Fin.cases ?_ (fun m' hlt' hadj' ↦ ?_) m hlt hadj
    · exact fun _ hadj0 ↦
        .inl (mem_divergingSet_iff.mpr (.inr ⟨conflictDigraph_adj_zero_succ.mp hadj0, rfl⟩))
    · have hm' : m' < i := Fin.succ_lt_succ_iff.mp hlt'
      exact (conflictDigraph_adj_succ_succ.mp hadj').elim
        (fun hdiv ↦ .inl (mem_divergingSet_iff.mpr (.inl ⟨m', ⟨hm', hdiv.2⟩, rfl⟩)))
        fun hcross ↦ .inr ⟨m', rfl, mem_crossingSet_iff.mpr ⟨hm', hcross⟩⟩
  · rintro (hdiv | ⟨m', rfl, hcross⟩)
    · exact ⟨lt_succ_of_mem_divergingSet hdiv, conflictDigraph_adj.mpr (.inl ⟨i, rfl, hdiv⟩)⟩
    · obtain ⟨hm', hcr⟩ := mem_crossingSet_iff.mp hcross
      exact ⟨Fin.succ_lt_succ_iff.mpr hm', conflictDigraph_adj.mpr (.inr ⟨m', i, rfl, rfl, hcr⟩)⟩

/-- Every diverging-conflict parent of vehicle `i` belongs to `parentCandidates S i`. -/
theorem divergingSet_subset_parentCandidates (S : IntersectionScenario N) (i : Fin N) :
    divergingSet S i ⊆ parentCandidates S i := fun _ hm ↦
  mem_parentCandidates_iff_diverging_or_crossing.mpr (.inl hm)

/-- Every earlier crossing-conflict vehicle `m' ∈ crossingSet S i` contributes `m'.succ` to
`parentCandidates S i`. -/
theorem succ_mem_parentCandidates_of_mem_crossingSet {S : IntersectionScenario N} {i m' : Fin N}
    (hm' : m' ∈ crossingSet S i) : m'.succ ∈ parentCandidates S i :=
  mem_parentCandidates_iff_diverging_or_crossing.mpr (.inr ⟨m', rfl, hm'⟩)

/-- Every real vehicle `i` has a nonempty augmented diverging set `divergingSet S i`. -/
theorem divergingSet_nonempty (S : IntersectionScenario N) (i : Fin N) :
    (divergingSet S i).Nonempty := by
  by_cases h : IsLaneLeader S i
  · exact ⟨0, mem_divergingSet_iff.mpr (.inr ⟨h, rfl⟩)⟩
  · obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr
      (isLaneLeader_iff_laneDivergingSet_eq_empty.not.mp h)
    exact ⟨m.succ, mem_divergingSet_iff.mpr (.inl ⟨m, mem_laneDivergingSet_iff.mp hm, rfl⟩)⟩

/-- Every real vehicle `i` has at least one candidate parent in `conflictDigraph S`. -/
theorem parentCandidates_nonempty (S : IntersectionScenario N) (i : Fin N) :
    (parentCandidates S i).Nonempty :=
  (divergingSet_nonempty S i).mono (divergingSet_subset_parentCandidates S i)

/-- Baseline `DFST` parent-selection rule for vehicle `i` wrt depth map `d`: chooses the candidate
`k ∈ parentCandidates S i` of maximum depth `d k`, breaking ties by smallest vertex index. -/
def findDfstParent (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) : Fin (N + 1) :=
  let P := parentCandidates S i; let hP : P.Nonempty := parentCandidates_nonempty S i
  let maxD : ℕ := (P.image d).max' (hP.image d)
  (P.filter (fun k ↦ d k = maxD)).min' (by
    obtain ⟨k, hk, hdk⟩ := Finset.mem_image.mp (Finset.max'_mem (P.image d) (hP.image d))
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hdk⟩⟩)

lemma findDfstParent_def (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) :
    findDfstParent S d i =
      let P := parentCandidates S i; let hP : P.Nonempty := parentCandidates_nonempty S i
      let maxD : ℕ := (P.image d).max' (hP.image d)
      (P.filter (fun k ↦ d k = maxD)).min' (by
        obtain ⟨k, hk, hdk⟩ := Finset.mem_image.mp (Finset.max'_mem (P.image d) (hP.image d))
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, hdk⟩⟩) := rfl

private lemma findDfstParent_mem_filter (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ)
    (i : Fin N) : findDfstParent S d i ∈ (parentCandidates S i).filter (fun k ↦ d k =
      ((parentCandidates S i).image d).max' ((parentCandidates_nonempty S i).image d)) :=
  Finset.min'_mem _ _

/-- `findDfstParent S d i` belongs to `parentCandidates S i`. -/
theorem findDfstParent_mem_parentCandidates (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ)
    (i : Fin N) : findDfstParent S d i ∈ parentCandidates S i :=
  (Finset.mem_filter.mp (findDfstParent_mem_filter S d i)).1

/-- `findDfstParent S d i` is strictly smaller than `i.succ`. -/
theorem findDfstParent_lt_succ (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) :
    findDfstParent S d i < i.succ :=
  lt_succ_of_mem_parentCandidates (findDfstParent_mem_parentCandidates S d i)

/-- `findDfstParent S d i` maximizes `d` across all `k ∈ parentCandidates S i`. -/
theorem le_depth_findDfstParent {S : IntersectionScenario N} {d : Fin (N + 1) → ℕ} {i : Fin N}
    {k : Fin (N + 1)} (hk : k ∈ parentCandidates S i) : d k ≤ d (findDfstParent S d i) := by
  rw [(Finset.mem_filter.mp (findDfstParent_mem_filter S d i)).2]
  exact Finset.le_max' _ (d k) (Finset.mem_image_of_mem d hk)

private lemma findDfstParent_congr {S : IntersectionScenario N} {d₁ d₂ : Fin (N + 1) → ℕ}
    {i : Fin N} (h : ∀ m < i.succ, d₁ m = d₂ m) :
    findDfstParent S d₁ i = findDfstParent S d₂ i := by
  have himg : (parentCandidates S i).image d₁ = (parentCandidates S i).image d₂ :=
    Finset.image_congr fun m hm ↦ h m (lt_succ_of_mem_parentCandidates hm)
  have hmax : ((parentCandidates S i).image d₁).max' ((parentCandidates_nonempty S i).image d₁) =
      ((parentCandidates S i).image d₂).max' ((parentCandidates_nonempty S i).image d₂) := by
    simp only [himg]
  have hfilt : (parentCandidates S i).filter (fun k ↦ d₁ k =
        ((parentCandidates S i).image d₁).max' ((parentCandidates_nonempty S i).image d₁)) =
      (parentCandidates S i).filter (fun k ↦ d₂ k =
        ((parentCandidates S i).image d₂).max' ((parentCandidates_nonempty S i).image d₂)) :=
    Finset.filter_congr fun k hk ↦ by rw [h k (lt_succ_of_mem_parentCandidates hk), hmax]
  simp only [findDfstParent_def, hfilt]

/-- Largest depth among diverging-conflict parents `divergingSet S i` wrt depth map `d`. -/
def maxDivergingDepth (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) : ℕ :=
  (divergingSet S i).sup d

lemma maxDivergingDepth_def (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) :
    maxDivergingDepth S d i = (divergingSet S i).sup d := rfl

/-- Set of depths `d m'.succ` of earlier crossing-conflict vehicles `m' ∈ crossingSet S i`. -/
def crossingDepthSet (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) : Finset ℕ :=
  (crossingSet S i).image (fun m' ↦ d m'.succ)

lemma crossingDepthSet_def (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) :
    crossingDepthSet S d i = (crossingSet S i).image (fun m' ↦ d m'.succ) := rfl

@[simp, grind =] theorem mem_crossingDepthSet_iff {S : IntersectionScenario N}
    {d : Fin (N + 1) → ℕ} {i : Fin N} {c : ℕ} :
    c ∈ crossingDepthSet S d i ↔ ∃ m' ∈ crossingSet S i, d m'.succ = c := by
  simp [crossingDepthSet_def]

/-- Valid candidate parents of vehicle `i` in `OPT-DFST` wrt depth map `d`: candidates
`k ∈ parentCandidates S i` whose child depth `d k + 1` exceeds `maxDivergingDepth S d i` and
avoids `crossingDepthSet S d i`. -/
def validOptParents (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) :
    Finset (Fin (N + 1)) :=
  (parentCandidates S i).filter (fun k ↦
    maxDivergingDepth S d i < d k + 1 ∧ d k + 1 ∉ crossingDepthSet S d i)

lemma validOptParents_def (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) :
    validOptParents S d i = (parentCandidates S i).filter (fun k ↦
      maxDivergingDepth S d i < d k + 1 ∧ d k + 1 ∉ crossingDepthSet S d i) := rfl

@[simp, grind =] theorem mem_validOptParents_iff {S : IntersectionScenario N}
    {d : Fin (N + 1) → ℕ} {i : Fin N} {k : Fin (N + 1)} :
    k ∈ validOptParents S d i ↔
      k ∈ parentCandidates S i ∧ maxDivergingDepth S d i < d k + 1 ∧
        d k + 1 ∉ crossingDepthSet S d i := by simp [validOptParents_def]

/-- Pointwise characterization of `validOptParents S d i` via diverging and crossing sets. -/
theorem mem_validOptParents_iff_forall {S : IntersectionScenario N} {d : Fin (N + 1) → ℕ}
    {i : Fin N} {k : Fin (N + 1)} :
    k ∈ validOptParents S d i ↔
      k ∈ parentCandidates S i ∧ (∀ m ∈ divergingSet S i, d m < d k + 1) ∧
        (∀ m' ∈ crossingSet S i, d m'.succ ≠ d k + 1) := by
  rw [mem_validOptParents_iff, maxDivergingDepth_def, Finset.sup_lt_iff (Nat.succ_pos (d k)),
    mem_crossingDepthSet_iff]; push Not; rfl

/-- A maximum-depth candidate parent `findDfstParent S d i` is always a valid `OPT-DFST` parent. -/
theorem findDfstParent_mem_validOptParents (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ)
    (i : Fin N) : findDfstParent S d i ∈ validOptParents S d i := by
  refine mem_validOptParents_iff_forall.mpr ⟨findDfstParent_mem_parentCandidates S d i,
    fun m hm ↦ Nat.lt_succ_of_le (le_depth_findDfstParent
      (divergingSet_subset_parentCandidates S i hm)), fun m' hm' ↦ ?_⟩
  have hle := le_depth_findDfstParent (d := d) (succ_mem_parentCandidates_of_mem_crossingSet hm')
  omega

/-- For every scenario `S`, depth map `d`, and vehicle `i`, `validOptParents S d i` is nonempty. -/
theorem validOptParents_nonempty (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) :
    (validOptParents S d i).Nonempty :=
  ⟨findDfstParent S d i, findDfstParent_mem_validOptParents S d i⟩

/-- Optimal parent-selection subroutine (`FIND-OPT-PARENT`) for vehicle `i` wrt depth map `d`:
chooses `k ∈ validOptParents S d i` minimizing `d k`, breaking ties by smallest vertex index. -/
def findOptParent (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) : Fin (N + 1) :=
  let V := validOptParents S d i; let hV : V.Nonempty := validOptParents_nonempty S d i
  let minD : ℕ := (V.image d).min' (hV.image d)
  (V.filter (fun k ↦ d k = minD)).min' (by
    obtain ⟨k, hk, hdk⟩ := Finset.mem_image.mp (Finset.min'_mem (V.image d) (hV.image d))
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hdk⟩⟩)

lemma findOptParent_def (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) :
    findOptParent S d i =
      let V := validOptParents S d i; let hV : V.Nonempty := validOptParents_nonempty S d i
      let minD : ℕ := (V.image d).min' (hV.image d)
      (V.filter (fun k ↦ d k = minD)).min' (by
        obtain ⟨k, hk, hdk⟩ := Finset.mem_image.mp (Finset.min'_mem (V.image d) (hV.image d))
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, hdk⟩⟩) := rfl

private lemma findOptParent_mem_filter (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ)
    (i : Fin N) : findOptParent S d i ∈ (validOptParents S d i).filter (fun k ↦ d k =
      ((validOptParents S d i).image d).min' ((validOptParents_nonempty S d i).image d)) :=
  Finset.min'_mem _ _

/-- `findOptParent S d i` belongs to `validOptParents S d i`. -/
theorem findOptParent_mem_validOptParents (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ)
    (i : Fin N) : findOptParent S d i ∈ validOptParents S d i :=
  (Finset.mem_filter.mp (findOptParent_mem_filter S d i)).1

/-- `findOptParent S d i` belongs to `parentCandidates S i`. -/
theorem findOptParent_mem_parentCandidates (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ)
    (i : Fin N) : findOptParent S d i ∈ parentCandidates S i :=
  (mem_validOptParents_iff.mp (findOptParent_mem_validOptParents S d i)).1

/-- `findOptParent S d i` is strictly smaller than `i.succ`. -/
theorem findOptParent_lt_succ (S : IntersectionScenario N) (d : Fin (N + 1) → ℕ) (i : Fin N) :
    findOptParent S d i < i.succ :=
  lt_succ_of_mem_parentCandidates (findOptParent_mem_parentCandidates S d i)

/-- `findOptParent S d i` minimizes `d` across all `k ∈ validOptParents S d i`. -/
theorem depth_findOptParent_le {S : IntersectionScenario N} {d : Fin (N + 1) → ℕ} {i : Fin N}
    {k : Fin (N + 1)} (hk : k ∈ validOptParents S d i) : d (findOptParent S d i) ≤ d k := by
  rw [(Finset.mem_filter.mp (findOptParent_mem_filter S d i)).2]
  exact Finset.min'_le _ (d k) (Finset.mem_image_of_mem d hk)

private lemma validOptParents_congr {S : IntersectionScenario N} {d₁ d₂ : Fin (N + 1) → ℕ}
    {i : Fin N} (h : ∀ m < i.succ, d₁ m = d₂ m) :
    validOptParents S d₁ i = validOptParents S d₂ i := by
  ext k; simp only [mem_validOptParents_iff_forall]; refine and_congr_right fun hk ↦ ?_
  have hk_eq : d₁ k = d₂ k := h k (lt_succ_of_mem_parentCandidates hk)
  exact and_congr
    (forall₂_congr fun m hm ↦ by rw [h m (lt_succ_of_mem_divergingSet hm), hk_eq])
    (forall₂_congr fun m' hm' ↦ by
      rw [h m'.succ (Fin.succ_lt_succ_iff.mpr (mem_crossingSet_iff.mp hm').1), hk_eq])

private lemma findOptParent_congr {S : IntersectionScenario N} {d₁ d₂ : Fin (N + 1) → ℕ}
    {i : Fin N} (h : ∀ m < i.succ, d₁ m = d₂ m) : findOptParent S d₁ i = findOptParent S d₂ i := by
  have hV : validOptParents S d₁ i = validOptParents S d₂ i := validOptParents_congr h
  have himg : (validOptParents S d₁ i).image d₁ = (validOptParents S d₂ i).image d₂ := by
    rw [← hV]
    exact Finset.image_congr fun k hk ↦
      h k (lt_succ_of_mem_parentCandidates (mem_validOptParents_iff.mp hk).1)
  have hmin : ((validOptParents S d₁ i).image d₁).min' ((validOptParents_nonempty S d₁ i).image d₁)
      = ((validOptParents S d₂ i).image d₂).min' ((validOptParents_nonempty S d₂ i).image d₂) := by
    simp only [himg]
  have hfilt : (validOptParents S d₁ i).filter (fun k ↦ d₁ k =
        ((validOptParents S d₁ i).image d₁).min' ((validOptParents_nonempty S d₁ i).image d₁)) =
      (validOptParents S d₂ i).filter (fun k ↦ d₂ k =
        ((validOptParents S d₂ i).image d₂).min' ((validOptParents_nonempty S d₂ i).image d₂)) := by
    ext k; simp only [Finset.mem_filter]; refine ⟨fun ⟨hk, hdk⟩ ↦ ?_, fun ⟨hk, hdk⟩ ↦ ?_⟩
    · exact ⟨hV ▸ hk, (h k (lt_succ_of_mem_parentCandidates (mem_validOptParents_iff.mp hk).1)).symm
        |>.trans (hdk.trans hmin)⟩
    · have hk' : k ∈ validOptParents S d₁ i := hV.symm ▸ hk
      exact ⟨hk', (h k (lt_succ_of_mem_parentCandidates (mem_validOptParents_iff.mp hk').1)).trans
        (hdk.trans hmin.symm)⟩
  simp only [findOptParent_def, hfilt]

/-- Iteratively computes vertex depths across the first `k ≤ N` real vehicles using a single-step
parent-selection rule `sel`. -/
def iterDepth (S : IntersectionScenario N)
    (sel : IntersectionScenario N → (Fin (N + 1) → ℕ) → Fin N → Fin (N + 1)) :
    ∀ k : ℕ, k ≤ N → Fin (N + 1) → ℕ
  | 0, _ => fun _ ↦ 0
  | k + 1, hk =>
    let d := iterDepth S sel k (Nat.le_of_succ_le hk); let i : Fin N := ⟨k, hk⟩
    fun m ↦ if m = i.succ then d (sel S d i) + 1 else d m

private lemma iterDepth_eq_of_le (S : IntersectionScenario N)
    (sel : IntersectionScenario N → (Fin (N + 1) → ℕ) → Fin N → Fin (N + 1))
    {k₁ k₂ : ℕ} (h₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) {m : Fin (N + 1)} (hm : m.val ≤ k₁) :
    iterDepth S sel k₂ hk₂ m = iterDepth S sel k₁ (h₁₂.trans hk₂) m := by
  induction k₂ with
  | zero => cases Nat.eq_zero_of_le_zero h₁₂; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h₁₂ with rfl | hlt
    · rfl
    · have hne : m ≠ (⟨k, hk₂⟩ : Fin N).succ := fun heq ↦ by
        have hv := congrArg Fin.val heq; simp only [Fin.val_succ] at hv; omega
      simp only [iterDepth, hne, ↓reduceIte]
      exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk₂)

private lemma iterDepth_zero_vertex (S : IntersectionScenario N)
    (sel : IntersectionScenario N → (Fin (N + 1) → ℕ) → Fin N → Fin (N + 1)) :
    iterDepth S sel N le_rfl 0 = 0 := iterDepth_eq_of_le S sel (Nat.zero_le N) le_rfl (by simp)

private lemma iterDepth_succ_vertex (S : IntersectionScenario N)
    (sel : IntersectionScenario N → (Fin (N + 1) → ℕ) → Fin N → Fin (N + 1))
    (hsel_lt : ∀ d i, sel S d i < i.succ)
    (hsel_congr : ∀ {d₁ d₂ : Fin (N + 1) → ℕ} (i : Fin N),
      (∀ m < i.succ, d₁ m = d₂ m) → sel S d₁ i = sel S d₂ i) (i : Fin N) :
    iterDepth S sel N le_rfl i.succ =
      iterDepth S sel N le_rfl (sel S (iterDepth S sel N le_rfl) i) + 1 := by
  rw [iterDepth_eq_of_le S sel i.isLt le_rfl (by simp)]
  let d := iterDepth S sel i.val (Nat.le_of_succ_le i.isLt)
  have heval : iterDepth S sel (i.val + 1) i.isLt i.succ = d (sel S d i) + 1 := by
    simp only [iterDepth, Fin.eta i i.isLt, ↓reduceIte]; rfl
  have hd : ∀ m < i.succ, d m = iterDepth S sel N le_rfl m := fun m hm ↦
    (iterDepth_eq_of_le S sel (Nat.le_of_succ_le i.isLt) le_rfl (Nat.lt_succ_iff.mp hm)).symm
  rw [heval, hsel_congr i hd, hd _ (hsel_lt _ i)]

/-- Depth assigned to vertex `x : Fin (N + 1)` by the optimized depth-first spanning tree
algorithm (`0` at virtual root `0`, and `d k + 1` at `i.succ` via `findOptParent`). -/
def optDfstDepth (S : IntersectionScenario N) (x : Fin (N + 1)) : ℕ :=
  iterDepth S findOptParent N le_rfl x

lemma optDfstDepth_def (S : IntersectionScenario N) (x : Fin (N + 1)) :
    optDfstDepth S x = iterDepth S findOptParent N le_rfl x := rfl

/-- Parent vertex assigned to `x : Fin (N + 1)` by the optimized depth-first spanning tree
algorithm (`0` at virtual root `0`, and `findOptParent S (optDfstDepth S) i` at `i.succ`). -/
def optDfstParent (S : IntersectionScenario N) (x : Fin (N + 1)) : Fin (N + 1) :=
  Fin.cases 0 (fun i ↦ findOptParent S (optDfstDepth S) i) x

lemma optDfstParent_def (S : IntersectionScenario N) (x : Fin (N + 1)) :
    optDfstParent S x = Fin.cases 0 (fun i ↦ findOptParent S (optDfstDepth S) i) x := rfl

@[simp, grind =] theorem optDfstParent_zero (S : IntersectionScenario N) :
    optDfstParent S 0 = 0 := rfl

@[simp, grind =] theorem optDfstParent_succ (S : IntersectionScenario N) (i : Fin N) :
    optDfstParent S i.succ = findOptParent S (optDfstDepth S) i := rfl

@[simp, grind =] theorem optDfstDepth_zero (S : IntersectionScenario N) :
    optDfstDepth S 0 = 0 := iterDepth_zero_vertex S findOptParent

/-- Step recurrence for `optDfstDepth` at real vehicle `i.succ`. -/
theorem optDfstDepth_succ (S : IntersectionScenario N) (i : Fin N) :
    optDfstDepth S i.succ = optDfstDepth S (optDfstParent S i.succ) + 1 :=
  iterDepth_succ_vertex S findOptParent (findOptParent_lt_succ S)
    (fun _ h ↦ findOptParent_congr h) i

/-- Spanning arborescence generated by the optimized depth-first spanning tree algorithm. -/
def optDfstTree (S : IntersectionScenario N) : Digraph (Fin (N + 1)) where
  Adj u v := v ≠ 0 ∧ optDfstParent S v = u

lemma optDfstTree_def (S : IntersectionScenario N) :
    optDfstTree S = ⟨fun u v ↦ v ≠ 0 ∧ optDfstParent S v = u⟩ := rfl

@[simp, grind =] theorem optDfstTree_adj {S : IntersectionScenario N} {u v : Fin (N + 1)} :
    (optDfstTree S).Adj u v ↔ v ≠ 0 ∧ optDfstParent S v = u := .rfl

/-- Computable decidability of adjacency in `optDfstTree S`. -/
instance instDecidableRelOptDfstTreeAdj (S : IntersectionScenario N) :
    DecidableRel (optDfstTree S).Adj := fun _ _ ↦ decidable_of_iff' _ optDfstTree_adj

/-- Depth assigned to vertex `x : Fin (N + 1)` by the baseline `DFST` method (`0` at virtual root
`0`, and `d k + 1` at `i.succ` via `findDfstParent`). -/
def dfstDepth (S : IntersectionScenario N) (x : Fin (N + 1)) : ℕ :=
  iterDepth S findDfstParent N le_rfl x

lemma dfstDepth_def (S : IntersectionScenario N) (x : Fin (N + 1)) :
    dfstDepth S x = iterDepth S findDfstParent N le_rfl x := rfl

/-- Parent vertex assigned to `x : Fin (N + 1)` by the baseline `DFST` method. -/
def dfstParent (S : IntersectionScenario N) (x : Fin (N + 1)) : Fin (N + 1) :=
  Fin.cases 0 (fun i ↦ findDfstParent S (dfstDepth S) i) x

lemma dfstParent_def (S : IntersectionScenario N) (x : Fin (N + 1)) :
    dfstParent S x = Fin.cases 0 (fun i ↦ findDfstParent S (dfstDepth S) i) x := rfl

@[simp, grind =] theorem dfstParent_zero (S : IntersectionScenario N) :
    dfstParent S 0 = 0 := rfl

@[simp, grind =] theorem dfstParent_succ (S : IntersectionScenario N) (i : Fin N) :
    dfstParent S i.succ = findDfstParent S (dfstDepth S) i := rfl

@[simp, grind =] theorem dfstDepth_zero (S : IntersectionScenario N) :
    dfstDepth S 0 = 0 := iterDepth_zero_vertex S findDfstParent

/-- Step recurrence for `dfstDepth` at real vehicle `i.succ`. -/
theorem dfstDepth_succ (S : IntersectionScenario N) (i : Fin N) :
    dfstDepth S i.succ = dfstDepth S (dfstParent S i.succ) + 1 :=
  iterDepth_succ_vertex S findDfstParent (findDfstParent_lt_succ S)
    (fun _ h ↦ findDfstParent_congr h) i

/-- Spanning arborescence generated by the baseline `DFST` method. -/
def dfstTree (S : IntersectionScenario N) : Digraph (Fin (N + 1)) where
  Adj u v := v ≠ 0 ∧ dfstParent S v = u

lemma dfstTree_def (S : IntersectionScenario N) :
    dfstTree S = ⟨fun u v ↦ v ≠ 0 ∧ dfstParent S v = u⟩ := rfl

@[simp, grind =] theorem dfstTree_adj {S : IntersectionScenario N} {u v : Fin (N + 1)} :
    (dfstTree S).Adj u v ↔ v ≠ 0 ∧ dfstParent S v = u := .rfl

/-- Computable decidability of adjacency in `dfstTree S`. -/
instance instDecidableRelDfstTreeAdj (S : IntersectionScenario N) :
    DecidableRel (dfstTree S).Adj := fun _ _ ↦ decidable_of_iff' _ dfstTree_adj

end Algorithms

/-! ### 2. Spanning-Tree Feasibility, Conflict-Free Trajectories, and Domination -/

section Feasibility

variable {N : ℕ}

private lemma treeDepth_eq_of_parent_recurrence {T : Digraph (Fin (N + 1))}
    {par : Fin (N + 1) → Fin (N + 1)} {d : Fin (N + 1) → ℕ}
    (hadj : ∀ u v, T.Adj u v ↔ v ≠ 0 ∧ par v = u) (hlt : ∀ i : Fin N, par i.succ < i.succ)
    (hd0 : d 0 = 0) (hds : ∀ i : Fin N, d i.succ = d (par i.succ) + 1) (x : Fin (N + 1)) :
    treeDepth T x = d x := by
  have hadj_rev : ∀ u v, T.reverse.Adj u v ↔ u ≠ 0 ∧ par u = v := fun u v ↦ by
    rw [Digraph.reverse_adj, hadj]
  have hrank : ∀ u : Fin (N + 1), u ≠ 0 → (par u).val < u.val := fun u hu0 ↦ by
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hu0; exact hlt i
  refine ((invImage Fin.val Nat.lt_wfRel).wf :
      WellFounded ((· < ·) : Fin (N + 1) → Fin (N + 1) → Prop)).induction
    (C := fun z ↦ treeDepth T z = d z) x fun y ih ↦ Fin.cases (fun _ ↦ ?_) (fun i ih' ↦ ?_) y ih
  · rw [treeDepth_zero, hd0]
  · rw [treeDepth_def, Digraph.inTreeDepth_of_parentMap_ne T.reverse 0 par Fin.val hadj_rev hrank
      i.succ (Fin.succ_ne_zero i), ← treeDepth_def, ih' (par i.succ) (hlt i), ← hds i]

/-- For every real vehicle `i`, `optDfstParent S i.succ` belongs to
`validOptParents S (optDfstDepth S) i`. -/
theorem optDfstParent_mem_validOptParents (S : IntersectionScenario N) (i : Fin N) :
    optDfstParent S i.succ ∈ validOptParents S (optDfstDepth S) i :=
  findOptParent_mem_validOptParents S (optDfstDepth S) i

/-- For every real vehicle `i`, `optDfstParent S i.succ` belongs to `parentCandidates S i`. -/
theorem optDfstParent_mem_parentCandidates (S : IntersectionScenario N) (i : Fin N) :
    optDfstParent S i.succ ∈ parentCandidates S i :=
  findOptParent_mem_parentCandidates S (optDfstDepth S) i

/-- For every real vehicle `i`, `optDfstParent S i.succ < i.succ`. -/
theorem optDfstParent_lt_succ (S : IntersectionScenario N) (i : Fin N) :
    optDfstParent S i.succ < i.succ := findOptParent_lt_succ S (optDfstDepth S) i

/-- Every diverging-conflict parent `m ∈ divergingSet S i` has strictly smaller `optDfstDepth`
than `i.succ`. -/
theorem lt_optDfstDepth_of_mem_divergingSet {S : IntersectionScenario N} {i : Fin N}
    {m : Fin (N + 1)} (hm : m ∈ divergingSet S i) : optDfstDepth S m < optDfstDepth S i.succ := by
  rw [optDfstDepth_succ]
  exact (mem_validOptParents_iff_forall.mp (optDfstParent_mem_validOptParents S i)).2.1 m hm

/-- Every earlier crossing-conflict vehicle `m' ∈ crossingSet S i` is assigned a different
`optDfstDepth` from `i.succ`. -/
theorem optDfstDepth_ne_of_mem_crossingSet {S : IntersectionScenario N} {i m' : Fin N}
    (hm' : m' ∈ crossingSet S i) : optDfstDepth S m'.succ ≠ optDfstDepth S i.succ := by
  rw [optDfstDepth_succ S i]
  exact (mem_validOptParents_iff_forall.mp (optDfstParent_mem_validOptParents S i)).2.2 m' hm'

/-- `optDfstTree S` is a spanning subdigraph of `conflictDigraph S`. -/
theorem optDfstTree_le_conflictDigraph (S : IntersectionScenario N) :
    optDfstTree S ≤ conflictDigraph S := by
  intro u v huv; obtain ⟨hv0, rfl⟩ := optDfstTree_adj.mp huv
  obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hv0
  exact conflictDigraph_adj_of_mem_parentCandidates (optDfstParent_mem_parentCandidates S i)

/-- Reversing the arcs of `optDfstTree S` yields a strict rooted in-tree at virtual root `0`. -/
theorem isStrictRootedInTree_reverse_optDfstTree (S : IntersectionScenario N) :
    (optDfstTree S).reverse.IsStrictRootedInTree 0 :=
  Digraph.isStrictRootedInTree_of_parentMap (optDfstTree S).reverse 0 (optDfstParent S) Fin.val
    (fun u v ↦ by rw [Digraph.reverse_adj, optDfstTree_adj])
    (fun u hu0 ↦ by obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hu0; exact optDfstParent_lt_succ S i)

/-- `optDfstTree S` is a rooted arborescence (`Digraph.IsRootedTree`). -/
theorem isRootedTree_optDfstTree (S : IntersectionScenario N) : (optDfstTree S).IsRootedTree := by
  simpa using (isStrictRootedInTree_reverse_optDfstTree S).isRootedTree_reverse

/-- The graph-theoretic `treeDepth` in `optDfstTree S` agrees everywhere with the computable
depth function `optDfstDepth S`. -/
@[simp, grind =] theorem treeDepth_optDfstTree_eq (S : IntersectionScenario N) (x : Fin (N + 1)) :
    treeDepth (optDfstTree S) x = optDfstDepth S x :=
  treeDepth_eq_of_parent_recurrence (fun _ _ ↦ optDfstTree_adj) (optDfstParent_lt_succ S)
    (optDfstDepth_zero S) (optDfstDepth_succ S) x

/-- Computable expression for `evacuationDepth (optDfstTree S)`. -/
theorem evacuationDepth_optDfstTree (S : IntersectionScenario N) :
    evacuationDepth (optDfstTree S) = Finset.univ.sup (fun i : Fin N ↦ optDfstDepth S i.succ) := by
  rw [evacuationDepth_def]; simp only [treeDepth_optDfstTree_eq]

/-- `optDfstDepth` strictly respects arrival order among vehicles occupying the same lane. -/
theorem optDfstDepth_strictMono_of_lane_eq {S : IntersectionScenario N} {i j : Fin N}
    (hlane : S.lane i = S.lane j) (hij : i < j) :
    optDfstDepth S i.succ < optDfstDepth S j.succ :=
  lt_optDfstDepth_of_mem_divergingSet (mem_divergingSet_iff.mpr (.inl ⟨i, ⟨hij, hlane⟩, rfl⟩))

private lemma coexistGraph_adj_of_optDfstDepth_eq {S : IntersectionScenario N} {i j : Fin N}
    (hd : optDfstDepth S i.succ = optDfstDepth S j.succ) (hne : i ≠ j) :
    (coexistGraph S).Adj i j := by
  have hlt : ∀ {a b : Fin N}, a < b → optDfstDepth S a.succ = optDfstDepth S b.succ →
      (coexistGraph S).Adj a b := fun hab heq ↦
    coexistGraph_adj.mpr ⟨fun hlane ↦ (ne_of_lt (optDfstDepth_strictMono_of_lane_eq hlane hab)) heq,
      fun hcross ↦ optDfstDepth_ne_of_mem_crossingSet (mem_crossingSet_iff.mpr ⟨hab, hcross⟩) heq⟩
  exact (lt_or_gt_of_ne hne).elim (fun hij ↦ hlt hij hd) fun hji ↦ (hlt hji hd.symm).symm

/-- The optimized depth-first spanning tree `optDfstTree S` is a conflict-feasible passing tree. -/
theorem isConflictFeasibleTree_optDfstTree (S : IntersectionScenario N) :
    IsConflictFeasibleTree S (optDfstTree S) := by
  refine isConflictFeasibleTree_iff.mpr
    ⟨optDfstTree_le_conflictDigraph S, isStrictRootedInTree_reverse_optDfstTree S, ?_, ?_⟩
  · intro i j hd hne; rw [treeDepth_optDfstTree_eq, treeDepth_optDfstTree_eq] at hd
    exact coexistGraph_adj_of_optDfstDepth_eq hd hne
  · intro i j hlane hij; rw [treeDepth_optDfstTree_eq, treeDepth_optDfstTree_eq]
    exact optDfstDepth_strictMono_of_lane_eq hlane hij

/-- For every real vehicle `i`, `dfstParent S i.succ` belongs to `parentCandidates S i`. -/
theorem dfstParent_mem_parentCandidates (S : IntersectionScenario N) (i : Fin N) :
    dfstParent S i.succ ∈ parentCandidates S i :=
  findDfstParent_mem_parentCandidates S (dfstDepth S) i

/-- For every real vehicle `i`, `dfstParent S i.succ < i.succ`. -/
theorem dfstParent_lt_succ (S : IntersectionScenario N) (i : Fin N) :
    dfstParent S i.succ < i.succ := findDfstParent_lt_succ S (dfstDepth S) i

/-- Every candidate parent `m ∈ parentCandidates S i` has strictly smaller `dfstDepth` than
`i.succ`. -/
theorem lt_dfstDepth_of_mem_parentCandidates {S : IntersectionScenario N} {i : Fin N}
    {m : Fin (N + 1)} (hm : m ∈ parentCandidates S i) : dfstDepth S m < dfstDepth S i.succ := by
  rw [dfstDepth_succ]; exact Nat.lt_succ_of_le (le_depth_findDfstParent hm)

/-- `dfstTree S` is a spanning subdigraph of `conflictDigraph S`. -/
theorem dfstTree_le_conflictDigraph (S : IntersectionScenario N) :
    dfstTree S ≤ conflictDigraph S := by
  intro u v huv; obtain ⟨hv0, rfl⟩ := dfstTree_adj.mp huv
  obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hv0
  exact conflictDigraph_adj_of_mem_parentCandidates (dfstParent_mem_parentCandidates S i)

/-- Reversing the arcs of `dfstTree S` yields a strict rooted in-tree at virtual root `0`. -/
theorem isStrictRootedInTree_reverse_dfstTree (S : IntersectionScenario N) :
    (dfstTree S).reverse.IsStrictRootedInTree 0 :=
  Digraph.isStrictRootedInTree_of_parentMap (dfstTree S).reverse 0 (dfstParent S) Fin.val
    (fun u v ↦ by rw [Digraph.reverse_adj, dfstTree_adj])
    (fun u hu0 ↦ by obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hu0; exact dfstParent_lt_succ S i)

/-- `dfstTree S` is a rooted arborescence (`Digraph.IsRootedTree`). -/
theorem isRootedTree_dfstTree (S : IntersectionScenario N) : (dfstTree S).IsRootedTree := by
  simpa using (isStrictRootedInTree_reverse_dfstTree S).isRootedTree_reverse

/-- The graph-theoretic `treeDepth` in `dfstTree S` agrees everywhere with the computable depth
function `dfstDepth S`. -/
@[simp, grind =] theorem treeDepth_dfstTree_eq (S : IntersectionScenario N) (x : Fin (N + 1)) :
    treeDepth (dfstTree S) x = dfstDepth S x :=
  treeDepth_eq_of_parent_recurrence (fun _ _ ↦ dfstTree_adj) (dfstParent_lt_succ S)
    (dfstDepth_zero S) (dfstDepth_succ S) x

/-- Computable expression for `evacuationDepth (dfstTree S)`. -/
theorem evacuationDepth_dfstTree (S : IntersectionScenario N) :
    evacuationDepth (dfstTree S) = Finset.univ.sup (fun i : Fin N ↦ dfstDepth S i.succ) := by
  rw [evacuationDepth_def]; simp only [treeDepth_dfstTree_eq]

/-- `dfstDepth` strictly respects arrival order among vehicles occupying the same lane. -/
theorem dfstDepth_strictMono_of_lane_eq {S : IntersectionScenario N} {i j : Fin N}
    (hlane : S.lane i = S.lane j) (hij : i < j) : dfstDepth S i.succ < dfstDepth S j.succ :=
  lt_dfstDepth_of_mem_parentCandidates (divergingSet_subset_parentCandidates S j
    (mem_divergingSet_iff.mpr (.inl ⟨i, ⟨hij, hlane⟩, rfl⟩)))

private lemma coexistGraph_adj_of_dfstDepth_eq {S : IntersectionScenario N} {i j : Fin N}
    (hd : dfstDepth S i.succ = dfstDepth S j.succ) (hne : i ≠ j) : (coexistGraph S).Adj i j := by
  have hlt : ∀ {a b : Fin N}, a < b → dfstDepth S a.succ = dfstDepth S b.succ →
      (coexistGraph S).Adj a b := fun hab heq ↦
    coexistGraph_adj.mpr ⟨fun hlane ↦ (ne_of_lt (dfstDepth_strictMono_of_lane_eq hlane hab)) heq,
      fun hcross ↦ (ne_of_lt (lt_dfstDepth_of_mem_parentCandidates
        (succ_mem_parentCandidates_of_mem_crossingSet (mem_crossingSet_iff.mpr ⟨hab, hcross⟩))))
        heq⟩
  exact (lt_or_gt_of_ne hne).elim (fun hij ↦ hlt hij hd) fun hji ↦ (hlt hji hd.symm).symm

/-- The baseline depth-first spanning tree `dfstTree S` is a conflict-feasible passing tree. -/
theorem isConflictFeasibleTree_dfstTree (S : IntersectionScenario N) :
    IsConflictFeasibleTree S (dfstTree S) := by
  refine isConflictFeasibleTree_iff.mpr
    ⟨dfstTree_le_conflictDigraph S, isStrictRootedInTree_reverse_dfstTree S, ?_, ?_⟩
  · intro i j hd hne; rw [treeDepth_dfstTree_eq, treeDepth_dfstTree_eq] at hd
    exact coexistGraph_adj_of_dfstDepth_eq hd hne
  · intro i j hlane hij; rw [treeDepth_dfstTree_eq, treeDepth_dfstTree_eq]
    exact dfstDepth_strictMono_of_lane_eq hlane hij

/-- In any conflict-feasible passing tree `T`, distinct vehicles of equal depth coexist in
`coexistGraph S`, occupy distinct incoming lanes, and follow disjoint Euclidean trajectory segments
in `EuclideanSpace ℝ (Fin 2)`. -/
theorem IsConflictFeasibleTree.no_conflict_of_treeDepth_eq {S : IntersectionScenario N}
    {T : Digraph (Fin (N + 1))} (hT : IsConflictFeasibleTree S T) {i j : Fin N} (hne : i ≠ j)
    (hd : treeDepth T i.succ = treeDepth T j.succ) :
    (coexistGraph S).Adj i j ∧ S.lane i ≠ S.lane j ∧
      Set.range (laneTrajectory (S.lane i)) ∩ Set.range (laneTrajectory (S.lane j)) = ∅ := by
  have hadj : (coexistGraph S).Adj i j := (isConflictFeasibleTree_iff.mp hT).2.2.1 i j hd hne
  obtain ⟨hlane, hncross⟩ := coexistGraph_adj.mp hadj
  refine ⟨hadj, hlane, Set.not_nonempty_iff_eq_empty.mp fun hint ↦ hncross ?_⟩
  rw [lanesCross_def]; exact ⟨hlane, hint⟩

/-- Distinct vehicles of equal depth in `optDfstTree S` coexist in `coexistGraph S`, occupy
distinct lanes, and have disjoint Euclidean trajectory segments in `EuclideanSpace ℝ (Fin 2)`. -/
theorem optDfst_no_conflict_of_treeDepth_eq {S : IntersectionScenario N} {i j : Fin N}
    (hne : i ≠ j) (hd : treeDepth (optDfstTree S) i.succ = treeDepth (optDfstTree S) j.succ) :
    (coexistGraph S).Adj i j ∧ S.lane i ≠ S.lane j ∧
      Set.range (laneTrajectory (S.lane i)) ∩ Set.range (laneTrajectory (S.lane j)) = ∅ :=
  (isConflictFeasibleTree_optDfstTree S).no_conflict_of_treeDepth_eq hne hd

/-- Distinct vehicles of equal depth in `dfstTree S` coexist in `coexistGraph S`, occupy distinct
lanes, and have disjoint Euclidean trajectory segments in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dfst_no_conflict_of_treeDepth_eq {S : IntersectionScenario N} {i j : Fin N}
    (hne : i ≠ j) (hd : treeDepth (dfstTree S) i.succ = treeDepth (dfstTree S) j.succ) :
    (coexistGraph S).Adj i j ∧ S.lane i ≠ S.lane j ∧
      Set.range (laneTrajectory (S.lane i)) ∩ Set.range (laneTrajectory (S.lane j)) = ∅ :=
  (isConflictFeasibleTree_dfstTree S).no_conflict_of_treeDepth_eq hne hd

/-- Pointwise depth domination: for every scenario `S` and vertex `x`, `OPT-DFST` assigns depth at
most that of baseline `DFST`. -/
theorem optDfstDepth_le_dfstDepth (S : IntersectionScenario N) (x : Fin (N + 1)) :
    optDfstDepth S x ≤ dfstDepth S x := by
  refine ((invImage Fin.val Nat.lt_wfRel).wf :
      WellFounded ((· < ·) : Fin (N + 1) → Fin (N + 1) → Prop)).induction
    (C := fun z ↦ optDfstDepth S z ≤ dfstDepth S z) x fun y ih ↦
      Fin.cases (fun _ ↦ ?_) (fun i ih' ↦ ?_) y ih
  · rw [optDfstDepth_zero, dfstDepth_zero]
  · let kStar := findDfstParent S (optDfstDepth S) i
    have h1 : optDfstDepth S (optDfstParent S i.succ) ≤ optDfstDepth S kStar :=
      depth_findOptParent_le (findDfstParent_mem_validOptParents S (optDfstDepth S) i)
    have h2 : optDfstDepth S kStar ≤ dfstDepth S kStar :=
      ih' kStar (findDfstParent_lt_succ S (optDfstDepth S) i)
    have h3 : dfstDepth S kStar ≤ dfstDepth S (dfstParent S i.succ) :=
      le_depth_findDfstParent (findDfstParent_mem_parentCandidates S (optDfstDepth S) i)
    rw [optDfstDepth_succ, dfstDepth_succ]; omega

/-- Pointwise `treeDepth` domination of `optDfstTree S` over `dfstTree S`. -/
theorem treeDepth_optDfstTree_le_dfstTree (S : IntersectionScenario N) (x : Fin (N + 1)) :
    treeDepth (optDfstTree S) x ≤ treeDepth (dfstTree S) x := by
  rw [treeDepth_optDfstTree_eq, treeDepth_dfstTree_eq]; exact optDfstDepth_le_dfstDepth S x

/-- Overall evacuation-depth domination: `OPT-DFST` never exceeds the evacuation depth of baseline
`DFST` on any intersection scenario `S`. -/
theorem evacuationDepth_optDfstTree_le_dfstTree (S : IntersectionScenario N) :
    evacuationDepth (optDfstTree S) ≤ evacuationDepth (dfstTree S) := by
  rw [evacuationDepth_optDfstTree, evacuationDepth_dfstTree]
  exact Finset.sup_mono_fun fun i _ ↦ optDfstDepth_le_dfstDepth S i.succ

end Feasibility

/-! ### 3. Stepwise FIFO Local Optimality, Benchmark Evaluations, and `O(N ^ 2)` Complexity -/

section OptimalityAndComplexity

variable {N : ℕ}

/-- Stepwise FIFO local optimality of `OPT-DFST`: for any `k ∈ parentCandidates S i` whose child
depth `d = optDfstDepth S k + 1` respects same-lane non-overtaking and avoids all earlier
crossing-conflict depths, `treeDepth (optDfstTree S) i.succ ≤ d`. -/
theorem optDfstDepth_le_of_valid_parent {S : IntersectionScenario N} {i : Fin N}
    {k : Fin (N + 1)} (hk : k ∈ parentCandidates S i)
    (hdiv : ∀ m ∈ divergingSet S i, optDfstDepth S m < optDfstDepth S k + 1)
    (hcross : ∀ m' ∈ crossingSet S i, optDfstDepth S m'.succ ≠ optDfstDepth S k + 1) :
    treeDepth (optDfstTree S) i.succ ≤ optDfstDepth S k + 1 := by
  rw [treeDepth_optDfstTree_eq, optDfstDepth_succ]
  exact Nat.add_le_add_right
    (depth_findOptParent_le (mem_validOptParents_iff_forall.mpr ⟨hk, hdiv, hcross⟩)) 1

/-- Strong stepwise FIFO local optimality of `OPT-DFST`: for any natural depth `d : ℕ` exceeding
all earlier same-lane diverging depths and avoiding all earlier crossing-conflict depths,
`treeDepth (optDfstTree S) i.succ ≤ d`. -/
theorem optDfstDepth_le_of_conflict_free_depth {S : IntersectionScenario N} {i : Fin N}
    {d : ℕ} (hdiv : ∀ m ∈ divergingSet S i, optDfstDepth S m < d)
    (hcross : ∀ m' ∈ crossingSet S i, optDfstDepth S m'.succ ≠ d) :
    treeDepth (optDfstTree S) i.succ ≤ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨m₀, hm₀⟩ := divergingSet_nonempty S i
    have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hdiv m₀ hm₀))
    by_cases heq : d - 1 = maxDivergingDepth S (optDfstDepth S) i
    · obtain ⟨m, hm, hdm⟩ := Finset.exists_mem_eq_sup (divergingSet S i)
        (divergingSet_nonempty S i) (optDfstDepth S)
      rw [maxDivergingDepth_def, hdm] at heq
      have hd_eq : d = optDfstDepth S m + 1 := by omega
      rw [hd_eq] at hdiv hcross ⊢
      exact optDfstDepth_le_of_valid_parent (divergingSet_subset_parentCandidates S i hm)
        hdiv hcross
    · have hlt : maxDivergingDepth S (optDfstDepth S) i < d := by
        rw [maxDivergingDepth_def, Finset.sup_lt_iff hd_pos]
        exact hdiv
      have hmax_lt : maxDivergingDepth S (optDfstDepth S) i < d - 1 := by omega
      by_cases hmem : d - 1 ∈ crossingDepthSet S (optDfstDepth S) i
      · obtain ⟨m', hm', hdm'⟩ := mem_crossingDepthSet_iff.mp hmem
        have hd_eq : d = optDfstDepth S m'.succ + 1 := by omega
        rw [hd_eq] at hdiv hcross ⊢
        exact optDfstDepth_le_of_valid_parent
          (succ_mem_parentCandidates_of_mem_crossingSet hm') hdiv hcross
      · have hdiv' : ∀ m ∈ divergingSet S i, optDfstDepth S m < d - 1 := by
          rw [← Finset.sup_lt_iff (Nat.zero_lt_of_lt hmax_lt), ← maxDivergingDepth_def]
          exact hmax_lt
        have hcross' : ∀ m' ∈ crossingSet S i, optDfstDepth S m'.succ ≠ d - 1 := by
          intro m' hm' heq'
          exact hmem (mem_crossingDepthSet_iff.mpr ⟨m', hm', heq'⟩)
        exact (ih (d - 1) (by omega) hdiv' hcross').trans (by omega)

/-- Parent vertices assigned to real vehicles `0..5` by `OPT-DFST` in `exampleOneScenario`. -/
theorem optDfstParent_exampleOneScenario :
    (fun i : Fin 6 ↦ optDfstParent exampleOneScenario i.succ) = ![0, 0, 1, 3, 1, 4] := by
  ext i; fin_cases i <;> decide

/-- Per-vehicle depths `![1, 1, 2, 3, 2, 4]` assigned by `OPT-DFST` in `exampleOneScenario`. -/
theorem optDfstDepth_exampleOneScenario :
    (fun i : Fin 6 ↦ optDfstDepth exampleOneScenario i.succ) = ![1, 1, 2, 3, 2, 4] := by
  ext i; fin_cases i <;> decide

/-- Per-vehicle `treeDepth` values `![1, 1, 2, 3, 2, 4]` in `optDfstTree exampleOneScenario`. -/
theorem treeDepth_optDfstTree_exampleOneScenario :
    (fun i : Fin 6 ↦ treeDepth (optDfstTree exampleOneScenario) i.succ) = ![1, 1, 2, 3, 2, 4] := by
  simp only [treeDepth_optDfstTree_eq, optDfstDepth_exampleOneScenario]

/-- On `exampleOneScenario`, `OPT-DFST` achieves overall evacuation depth `4`. -/
theorem evacuationDepth_optDfstTree_exampleOneScenario :
    evacuationDepth (optDfstTree exampleOneScenario) = 4 := by
  rw [evacuationDepth_optDfstTree]; decide

/-- Parent vertices assigned to real vehicles `0..5` by baseline `DFST` in `exampleOneScenario`. -/
theorem dfstParent_exampleOneScenario :
    (fun i : Fin 6 ↦ dfstParent exampleOneScenario i.succ) = ![0, 0, 1, 3, 4, 5] := by
  ext i; fin_cases i <;> decide

/-- Per-vehicle depths `![1, 1, 2, 3, 4, 5]` assigned by baseline `DFST` in `exampleOneScenario`.
-/
theorem dfstDepth_exampleOneScenario :
    (fun i : Fin 6 ↦ dfstDepth exampleOneScenario i.succ) = ![1, 1, 2, 3, 4, 5] := by
  ext i; fin_cases i <;> decide

/-- Per-vehicle `treeDepth` values `![1, 1, 2, 3, 4, 5]` in `dfstTree exampleOneScenario`. -/
theorem treeDepth_dfstTree_exampleOneScenario :
    (fun i : Fin 6 ↦ treeDepth (dfstTree exampleOneScenario) i.succ) = ![1, 1, 2, 3, 4, 5] := by
  simp only [treeDepth_dfstTree_eq, dfstDepth_exampleOneScenario]

/-- On `exampleOneScenario`, baseline `DFST` yields overall evacuation depth `5`. -/
theorem evacuationDepth_dfstTree_exampleOneScenario :
    evacuationDepth (dfstTree exampleOneScenario) = 5 := by
  rw [evacuationDepth_dfstTree]; decide

/-- Strict evacuation-depth improvement on `exampleOneScenario`: `OPT-DFST` reduces `d_all` from
`5` to `4`. -/
theorem evacuationDepth_optDfstTree_lt_dfstTree_exampleOneScenario :
    evacuationDepth (optDfstTree exampleOneScenario) <
      evacuationDepth (dfstTree exampleOneScenario) := by
  rw [evacuationDepth_optDfstTree_exampleOneScenario, evacuationDepth_dfstTree_exampleOneScenario]
  omega

/-- Total number of candidate-parent conflict evaluations across all `N` vehicles in `OPT-DFST`. -/
def optDfstStepCount (S : IntersectionScenario N) : ℕ :=
  ∑ i : Fin N, (parentCandidates S i).card

lemma optDfstStepCount_def (S : IntersectionScenario N) :
    optDfstStepCount S = ∑ i : Fin N, (parentCandidates S i).card := rfl

/-- Vehicle `i` has at most `i.val + 1` candidate parents in `conflictDigraph S`. -/
theorem card_parentCandidates_le (S : IntersectionScenario N) (i : Fin N) :
    (parentCandidates S i).card ≤ i.val + 1 := by
  have hsub : parentCandidates S i ⊆ Finset.Iic i.castSucc := fun m hm ↦
    Finset.mem_Iic.mpr (Fin.le_castSucc_iff.mpr (lt_succ_of_mem_parentCandidates hm))
  exact (Finset.card_le_card hsub).trans (by simp [Fin.val_castSucc])

private lemma sum_fin_val_add_one (n : ℕ) : ∑ i : Fin n, (i.val + 1) = n * (n + 1) / 2 := by
  have hdouble : 2 * ∑ i : Fin n, (i.val + 1) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [mul_add, ih]; ring
  omega

/-- Exact quadratic upper bound on candidate-parent evaluations:
`optDfstStepCount S ≤ N * (N + 1) / 2`. -/
theorem optDfstStepCount_le (S : IntersectionScenario N) :
    optDfstStepCount S ≤ N * (N + 1) / 2 := by
  rw [optDfstStepCount_def, ← sum_fin_val_add_one N]
  exact Finset.sum_le_sum fun i _ ↦ card_parentCandidates_le S i

/-- Default scenario with all `N` arriving vehicles on the east straight-through lane. -/
instance instInhabitedIntersectionScenario : Inhabited (IntersectionScenario N) :=
  ⟨⟨fun _ ↦ ⟨.east, .middle⟩⟩⟩

/-- Nonemptiness of the set of realized `OPT-DFST` step counts across `N`-vehicle scenarios. -/
theorem nonempty_optDfstStepCount_set (N : ℕ) :
    {c : ℕ | ∃ S : IntersectionScenario N, optDfstStepCount S = c}.Nonempty :=
  ⟨optDfstStepCount default, default, rfl⟩

/-- Boundedness above of the set of realized `OPT-DFST` step counts across `N`-vehicle scenarios. -/
theorem bddAbove_optDfstStepCount_set (N : ℕ) :
    BddAbove {c : ℕ | ∃ S : IntersectionScenario N, optDfstStepCount S = c} :=
  ⟨N * (N + 1) / 2, by rintro _ ⟨S, rfl⟩; exact optDfstStepCount_le S⟩

/-- Supremum of `optDfstStepCount S` over all `N`-vehicle scenarios is at most `N * (N + 1) / 2`. -/
theorem sSup_optDfstStepCount_le (N : ℕ) :
    sSup {c : ℕ | ∃ S : IntersectionScenario N, optDfstStepCount S = c} ≤ N * (N + 1) / 2 :=
  csSup_le (nonempty_optDfstStepCount_set N) (by rintro _ ⟨S, rfl⟩; exact optDfstStepCount_le S)

/-- Asymptotic `O(N ^ 2)` worst-case time complexity of `OPT-DFST` across all `N`-vehicle
intersection scenarios. -/
theorem optDfstMaxStepCount_isBigO_sq :
    (fun N : ℕ ↦ ((sSup {c : ℕ | ∃ S : IntersectionScenario N, optDfstStepCount S = c} : ℕ) : ℝ))
      =O[Filter.atTop] (fun N : ℕ ↦ (N ^ 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun N ↦ ?_)
  have hnat : sSup {c : ℕ | ∃ S : IntersectionScenario N, optDfstStepCount S = c} ≤ N ^ 2 := by
    refine (sSup_optDfstStepCount_le N).trans ?_
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp
    · have hmul : N * (N + 1) ≤ 2 * N ^ 2 := by nlinarith
      omega
  have hreal : ((sSup {c : ℕ | ∃ S : IntersectionScenario N, optDfstStepCount S = c} : ℕ) : ℝ) ≤
      (N ^ 2 : ℝ) := by exact_mod_cast hnat
  have hnonneg : (0 : ℝ) ≤ (N ^ 2 : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg, one_mul]
  exact hreal

end OptimalityAndComplexity

end Papers.arxiv_2103_14290
