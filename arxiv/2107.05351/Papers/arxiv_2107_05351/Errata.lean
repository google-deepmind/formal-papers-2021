module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee,
   "Optimality-Based Clustering: An Inverse Optimization Approach", arXiv:2107.05351 (v3),
   https://arxiv.org/abs/2107.05351, DOI: https://doi.org/10.1016/j.orl.2021.12.012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05351.MIPBounds

/-!
# Counterexamples for Compiled Source Statement Discrepancies

This module constructs concrete well-posed finite-dimensional counterexamples demonstrating the
necessity of each repair formalized in `Models`, `SolutionStructure`, `MIPFormulations`, and
`MIPBounds` relative to the literal compiled statements of Shahmoradi and Lee,
*Optimality-Based Clustering: An Inverse Optimization Approach* (`arXiv:2107.05351v3`). Every
instance satisfies `ClusteringProblem.IsWellPosed` (boundedness, irredundant half-space
representation with nonempty strict interior and uniquely active facets, and rowwise $L^1$ unit
normalization).

## Main declarations

All declarations live in `Papers.arxiv_2107_05351.OptimalityClustering`:
- `eqStabClustCEProblem`, `eqStabClustCEProblem_isWellPosed`,
  `eq_StabClust_literal_counterexample`: well-posed 2D single-DM unit-box instance showing that the
  literal joint minimization in Eq. (4) achieves optimal value `0` while
  `1 / 2 ≤ scOptVal`, confirming that minimax over `\bx^k \in \cX^{k*}(\bc^\ell)` is required
  (`scKKTWorstObj`).
- `corollary_same_constraints_literal_counterexample`: on `sameBoxProblem` (`[0, 1]^2`,
  `K = L = 2`), for every `1 ≤ p` no single cluster-independent active subset `I` of size `2` can
  contain both optimal cluster cost vectors in its strict conic hull (Corollary 3).
- `scLB_constraint_dim_mismatch`, `example1_constraint_dim_mismatch`: every well-posed clustering
  problem with nonempty decision space satisfies `Fintype.card (m k) ≠ Fintype.card n` (so the
  binary selector `v^k` in Eq. (7k) must be indexed by `m k` rather than
  `n`).
- `pooledAltDM`, `pooledConeCEProblem`, `pooledConeCEProblem_isWellPosed`,
  `prop4_pooled_cone_literal_counterexample`: well-posed 2D two-DM single-cluster instance where an
  optimal `SC-LB` solution satisfies per-`k` active-row linear independence and
  `IsPooledStrictConic` yet `mipLBOptVal = 0 < 1 ≤ scOptVal` for every sufficient `(M₁, M₂, M₃)`,
  disproving the pooled strict-conic sufficiency condition in Proposition 4(ii).
- `depPolytopeDM`, `depPolytopeProblem`, `depPolytopeProblem_isWellPosed`,
  `depPolytope_literal_counterexample`: well-posed 4D single-DM pyramid-product polytope where an
  optimal `SC-LB` solution satisfies both per-`k` strict conic membership and literal `SC-UB`
  feasibility for every `0 < α ≤ 1 / 2`, yet linear dependence of the four selected active rows
  yields `mipLBOptVal = mipUBLiteralOptVal = 0 < 1 / 2 ≤ scOptVal` for every sufficient
  `(M₁, M₂, M₃)`, disproving both Proposition 4(ii) and literal
  Proposition 5 without per-`k` active-row linear independence in dimension `n ≥ 4`.

## Source correspondence

Counterexamples correspond to Shahmoradi & Lee (`arXiv:2107.05351v3`):
- Eq. (4): `eq_StabClust_literal_counterexample`.
- Corollary 3: `corollary_same_constraints_literal_counterexample`.
- Eq. (7k): `scLB_constraint_dim_mismatch`.
- Proposition 4(ii): `prop4_pooled_cone_literal_counterexample`,
  `depPolytope_literal_counterexample`.
- Eq. (8) / Proposition 5:
  `depPolytope_literal_counterexample`.

## Formalization Notes

None (this module houses the Lean counterexamples backing `README.md#formalization-notes`).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2107_05351

namespace OptimalityClustering

/-! ### Private `boxDM 1 1` and `boxRowsFin2` coordinate helpers -/

section BoxHelpers

private lemma boxRowsFin2_apply (i : Fin 4) (j : Fin 2) :
    boxRowsFin2 i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 0 then 0 else 1)
      else if i = 2 then (if j = 0 then -1 else 0)
      else (if j = 0 then 0 else -1) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma boxDM_one_constraints_apply (i : Fin 4) (j : Fin 2) :
    (boxDM 1 1).constraints i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 0 then 0 else 1)
      else if i = 2 then (if j = 0 then -1 else 0)
      else (if j = 0 then 0 else -1) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma boxDM_one_rhs_apply (i : Fin 4) :
    (boxDM 1 1).rhs i = if i = 0 ∨ i = 1 then 0 else -1 := by
  fin_cases i <;> rfl

private lemma boxDM_one_mulVec (x : Fin 2 → ℝ) (i : Fin 4) :
    ((boxDM 1 1).constraints *ᵥ x) i =
      if i = 0 then x 0 else if i = 1 then x 1 else if i = 2 then -x 0 else -x 1 := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, boxDM_one_constraints_apply]

private lemma boxDM_one_transpose_mulVec (y : Fin 4 → ℝ) (j : Fin 2) :
    ((boxDM 1 1).constraintsᵀ *ᵥ y) j = if j = 0 then y 0 - y 2 else y 1 - y 3 := by
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boxDM_one_constraints_apply] <;> ring

private lemma boxDM_one_feasible_iff {x : Fin 2 → ℝ} :
    (boxDM 1 1).IsFeasible x ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 := by
  rw [DecisionProblem.isFeasible_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  norm_num [boxDM_one_mulVec, boxDM_one_rhs_apply]

private lemma boxDM_one_mem_strictConic_coords {I : Finset (Fin 4)} {c : Fin 2 → ℝ}
    (hc : c ∈ LinearProgramming.strictConicHull ℝ (fun i : I ↦ (boxDM 1 1).constraints i.1)) :
    (c 0 < 0 → (2 : Fin 4) ∈ I) ∧ (0 < c 0 → (0 : Fin 4) ∈ I) ∧
    (c 1 < 0 → (3 : Fin 4) ∈ I) ∧ (0 < c 1 → (1 : Fin 4) ∈ I) := by
  rw [LinearProgramming.mem_strictConicHull_iff] at hc
  obtain ⟨w, hw, hsum⟩ := hc
  let wExt : Fin 4 → ℝ := fun i ↦ if hi : i ∈ I then w ⟨i, hi⟩ else 0
  have hwExt_nn : ∀ i, 0 ≤ wExt i := fun i ↦ by
    dsimp [wExt]; split_ifs with hi
    · exact (hw ⟨i, hi⟩).le
    · exact le_rfl
  have hsum_all : ∑ i : Fin 4, wExt i • (boxDM 1 1).constraints i = c := by
    have hcoe : (∑ i ∈ I, wExt i • (boxDM 1 1).constraints i) =
        ∑ i : I, wExt i.1 • (boxDM 1 1).constraints i.1 :=
      (Finset.sum_coe_sort I (fun i ↦ wExt i • (boxDM 1 1).constraints i)).symm
    have heq1 : ∑ i : I, wExt i.1 • (boxDM 1 1).constraints i.1 =
        ∑ i : I, w i • (boxDM 1 1).constraints i.1 :=
      Fintype.sum_congr _ _ fun i ↦ by simp [wExt, i.2]
    have hsub : ∑ i ∈ I, wExt i • (boxDM 1 1).constraints i =
        ∑ i : Fin 4, wExt i • (boxDM 1 1).constraints i :=
      Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [wExt, hi]
    exact (hsub.symm.trans hcoe).trans (heq1.trans hsum)
  have hc0 : c 0 = wExt 0 - wExt 2 := by
    have h0 := congrFun hsum_all 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four] at h0
    norm_num [boxDM_one_constraints_apply] at h0
    exact h0.symm
  have hc1 : c 1 = wExt 1 - wExt 3 := by
    have h1 := congrFun hsum_all 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four] at h1
    norm_num [boxDM_one_constraints_apply] at h1
    exact h1.symm
  have hmem_pos (i : Fin 4) (hwi : 0 < wExt i) : i ∈ I := by
    by_contra hi
    simp [wExt, hi] at hwi
  refine ⟨fun hlt ↦ hmem_pos 2 ?_, fun hgt ↦ hmem_pos 0 ?_, fun hlt ↦ hmem_pos 3 ?_,
    fun hgt ↦ hmem_pos 1 ?_⟩
  · linarith [hwExt_nn 0]
  · linarith [hwExt_nn 2]
  · linarith [hwExt_nn 1]
  · linarith [hwExt_nn 3]

end BoxHelpers

/-! ### Counterexample to literal `\label{eq:StabClust}` (joint min vs minimax) -/

section EqStabClustCounterexample

/-- Well-posed single-DM clustering problem on `[0, 1]^2` with observed point `(1 / 2, 1)` used to
separate the literal single-minimization KKT value `scLiteralKKTOptVal` from `scOptVal`. -/
noncomputable def eqStabClustCEProblem :
    ClusteringProblem (Fin 1) (Fin 1) (fun _ ↦ Fin 4) (Fin 2) :=
  ⟨fun _ ↦ boxDM 1 1, fun _ ↦ ![1 / 2, 1]⟩

private lemma eqStabClustCEProblem_dm (k : Fin 1) :
    eqStabClustCEProblem.dm k = boxDM 1 1 := rfl

/-- Well-posedness of `eqStabClustCEProblem`. -/
theorem eqStabClustCEProblem_isWellPosed : eqStabClustCEProblem.IsWellPosed :=
  fun _ ↦ sameBoxProblem_isWellPosed.dm_isWellPosed 0

/-- Counterexample to the literal joint-minimization KKT reformulation Eq. (4):
`eqStabClustCEProblem` is well-posed, yet `scLiteralKKTOptVal eqStabClustCEProblem 1 = 0` while
`1 / 2 ≤ scOptVal eqStabClustCEProblem 1`. -/
theorem eq_StabClust_literal_counterexample :
    eqStabClustCEProblem.IsWellPosed ∧
      scLiteralKKTOptVal eqStabClustCEProblem 1 = 0 ∧
      (1 / 2 : ℝ) ≤ scOptVal eqStabClustCEProblem 1 ∧
      scLiteralKKTOptVal eqStabClustCEProblem 1 < scOptVal eqStabClustCEProblem 1 := by
  let G : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
  let c : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![0, -1]
  let x : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1 / 2, 1]
  let y : Fin 1 → (Fin 4 → ℝ) := fun _ ↦ ![0, 0, 0, 1]
  have hkkt : IsSCKKTFeasible eqStabClustCEProblem G c x y := by
    refine ⟨fun k ↦ ⟨0, by simp [G, Fin.eq_zero k], fun ℓ _ ↦ Subsingleton.elim _ _⟩,
      fun ℓ k _ ↦ ?_, fun k i ↦ ?_, fun k i ↦ ?_, fun ℓ k _ ↦ ?_, fun ℓ ↦ ?_⟩
    · ext j; rw [eqStabClustCEProblem_dm]; fin_cases j <;>
        norm_num [boxDM_one_transpose_mulVec, y, c]
    · fin_cases i <;> norm_num [y]
    · rw [eqStabClustCEProblem_dm]; fin_cases i <;>
        norm_num [boxDM_one_mulVec, boxDM_one_rhs_apply, x]
    · rw [eqStabClustCEProblem_dm]
      norm_num [dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, boxDM_one_rhs_apply, c, x, y]
    · rw [mem_unitSphereL1_iff, norm_toLp_one_eq_sum_abs, Fin.sum_univ_two]
      norm_num [c]
  have hobj_zero : scKKTObj 1 eqStabClustCEProblem G x = 0 := by
    rw [scKKTObj_def]
    have hinner : sSup ((fun k ↦ lpDist 1 (eqStabClustCEProblem.observed k) (x k)) ''
        (G 0 : Set (Fin 1))) = 0 := by
      have himg : (fun k ↦ lpDist 1 (eqStabClustCEProblem.observed k) (x k)) ''
          (G 0 : Set (Fin 1)) = {0} := by
        ext r; simp only [G, Finset.coe_singleton, Set.image_singleton, Set.mem_singleton_iff]
        constructor <;> rintro rfl <;> simp [eqStabClustCEProblem, x]
      rw [himg, csSup_singleton]
    have hrange : Set.range (fun ℓ ↦ sSup
        ((fun k ↦ lpDist 1 (eqStabClustCEProblem.observed k) (x k)) '' (G ℓ : Set (Fin 1)))) =
        {0} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨ℓ, hℓ⟩ ↦ by rw [Fin.eq_zero ℓ, hinner] at hℓ; exact hℓ.symm,
        fun h ↦ ⟨0, hinner.trans h.symm⟩⟩
    rw [hrange, csSup_singleton]
  have hlit_zero : scLiteralKKTOptVal eqStabClustCEProblem 1 = 0 := by
    rw [scLiteralKKTOptVal_def]
    have hleast : IsLeast
        {v | ∃ G' c' x' y', IsSCKKTFeasible eqStabClustCEProblem G' c' x' y' ∧
          scKKTObj 1 eqStabClustCEProblem G' x' = v} 0 :=
      ⟨⟨G, c, x, y, hkkt, hobj_zero⟩,
        by rintro _ ⟨G', _, x', _, _, rfl⟩; exact scKKTObj_nonneg 1 eqStabClustCEProblem G' x'⟩
    exact hleast.csInf_eq
  have hsc_lb : (1 / 2 : ℝ) ≤ scOptVal eqStabClustCEProblem 1 := by
    rw [scOptVal_def]
    refine le_csInf ⟨scObj eqStabClustCEProblem 1 (fun _ ↦ {0}) (fun _ ↦ ![0, -1]),
      fun _ ↦ {0}, fun _ ↦ ![0, -1], isSCFeasible_iff.mpr ⟨fun k ↦ ⟨0, by simp [Fin.eq_zero k],
        fun ℓ _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ by
        rw [mem_unitSphereL1_iff, norm_toLp_one_eq_sum_abs, Fin.sum_univ_two]; norm_num⟩, rfl⟩ ?_
    rintro _ ⟨G', c', hfeas', rfl⟩
    let v : Fin 2 → ℝ := ![if 0 ≤ c' 0 0 then 0 else 1, if 0 ≤ c' 0 1 then 0 else 1]
    have hv_opt : v ∈ (boxDM 1 1).optSet (c' 0) := by
      rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
      refine ⟨boxDM_one_feasible_iff.mpr ?_, fun x' hx' ↦ ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [v] <;> split_ifs <;> norm_num
      · obtain ⟨hx0, hx1, hx01, hx11⟩ := boxDM_one_feasible_iff.mp hx'
        rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
        have ht0 : c' 0 0 * v 0 ≤ c' 0 0 * x' 0 := by
          dsimp [v]; split_ifs with h0
          · rw [mul_zero]; exact mul_nonneg h0 hx0
          · simpa using mul_le_mul_of_nonpos_left hx01 (not_le.mp h0).le
        have ht1 : c' 0 1 * v 1 ≤ c' 0 1 * x' 1 := by
          dsimp [v]; split_ifs with h1
          · rw [mul_zero]; exact mul_nonneg h1 hx1
          · simpa using mul_le_mul_of_nonpos_left hx11 (not_le.mp h1).le
        exact add_le_add ht0 ht1
    have hdist : (1 / 2 : ℝ) ≤ lpDist 1 (eqStabClustCEProblem.observed 0) v := by
      rw [lpDist_one_eq, Fin.sum_univ_two]
      have hv0 : (1 / 2 : ℝ) ≤ |eqStabClustCEProblem.observed 0 0 - v 0| := by
        dsimp [eqStabClustCEProblem, v]
        split_ifs <;> norm_num
      exact hv0.trans (le_add_of_nonneg_right (abs_nonneg _))
    have hpt := le_pointInstability_of_mem (eqStabClustCEProblem_isWellPosed.dm_isWellPosed 0) 1
      (eqStabClustCEProblem.observed 0) (c' 0) hv_opt
    have hmem : (0 : Fin 1) ∈ G' 0 := by
      obtain ⟨ℓ₀, hℓ₀, _⟩ := hfeas'.isClusterPartition 0
      rwa [Fin.eq_zero ℓ₀] at hℓ₀
    exact (hdist.trans hpt).trans
      ((le_clusterInstability_of_mem eqStabClustCEProblem 1 (c' 0) hmem).trans
        (le_scObj_of_mem eqStabClustCEProblem 1 G' c' 0))
  exact ⟨eqStabClustCEProblem_isWellPosed, hlit_zero, hsc_lb, by linarith⟩

end EqStabClustCounterexample

/-! ### Counterexample to literal `\label{corollary:same_As}` (`I*` independent of `ℓ`) -/

section SameAsCounterexample

private lemma sameBox_scOptVal_eq_zero (p : ℝ≥0∞) : scOptVal sameBoxProblem p = 0 := by
  let G₀ : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  let c₀ : Fin 2 → (Fin 2 → ℝ) := ![ ![-(1 / 2), 1 / 2], ![1 / 2, -(1 / 2)] ]
  have hpart₀ : IsClusterPartition G₀ := fun k ↦ by
    fin_cases k
    · exact ⟨0, by simp [G₀], fun ℓ hℓ ↦ by fin_cases ℓ <;> simp_all [G₀]⟩
    · exact ⟨1, by simp [G₀], fun ℓ hℓ ↦ by fin_cases ℓ <;> simp_all [G₀]⟩
  have hc₀_sph : ∀ ℓ, c₀ ℓ ∈ unitSphereL1 (Fin 2) := fun ℓ ↦ by
    rw [mem_unitSphereL1_iff, norm_toLp_one_eq_sum_abs, Fin.sum_univ_two]
    fin_cases ℓ <;> norm_num [c₀]
  have hopt₀ : (boxDM 1 1).optSet (c₀ 0) = {![1, 0]} := by
    ext x
    simp only [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hmin⟩
      obtain ⟨h0, h1, h01, h11⟩ := boxDM_one_feasible_iff.mp hx
      have hle := hmin ![1, 0] (boxDM_one_feasible_iff.mpr (by norm_num))
      norm_num [c₀, dotProduct, Fin.sum_univ_two] at hle
      ext j; fin_cases j <;> dsimp <;> linarith
    · rintro rfl
      refine ⟨boxDM_one_feasible_iff.mpr (by norm_num), fun x' hx' ↦ ?_⟩
      obtain ⟨h0, h1, h01, h11⟩ := boxDM_one_feasible_iff.mp hx'
      norm_num [c₀, dotProduct, Fin.sum_univ_two]; linarith
  have hopt₁ : (boxDM 1 1).optSet (c₀ 1) = {![0, 1]} := by
    ext x
    simp only [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hmin⟩
      obtain ⟨h0, h1, h01, h11⟩ := boxDM_one_feasible_iff.mp hx
      have hle := hmin ![0, 1] (boxDM_one_feasible_iff.mpr (by norm_num))
      norm_num [c₀, dotProduct, Fin.sum_univ_two] at hle
      ext j; fin_cases j <;> dsimp <;> linarith
    · rintro rfl
      refine ⟨boxDM_one_feasible_iff.mpr (by norm_num), fun x' hx' ↦ ?_⟩
      obtain ⟨h0, h1, h01, h11⟩ := boxDM_one_feasible_iff.mp hx'
      norm_num [c₀, dotProduct, Fin.sum_univ_two]; linarith
  have hobj₀ : scObj sameBoxProblem p G₀ c₀ = 0 := by
    rw [scObj_def]
    have hc_inst : ∀ ℓ : Fin 2, clusterInstability sameBoxProblem p (G₀ ℓ) (c₀ ℓ) = 0 := fun ℓ ↦ by
      fin_cases ℓ
      · rw [clusterInstability_def]
        have hpt : pointInstability (boxDM 1 1) p ![1, 0] (c₀ 0) = 0 := by
          rw [pointInstability_def, hopt₀, Set.image_singleton, csSup_singleton, lpDist_self]
        simp [G₀, sameBoxProblem_dm, sameBoxProblem_observed, hpt]
      · rw [clusterInstability_def]
        have hpt : pointInstability (boxDM 1 1) p ![0, 1] (c₀ 1) = 0 := by
          rw [pointInstability_def, hopt₁, Set.image_singleton, csSup_singleton, lpDist_self]
        simp [G₀, sameBoxProblem_dm, sameBoxProblem_observed, hpt]
    have hr : Set.range (fun ℓ ↦ clusterInstability sameBoxProblem p (G₀ ℓ) (c₀ ℓ)) = {0} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff, hc_inst]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [hr, csSup_singleton]
  have hle : scOptVal sameBoxProblem p ≤ 0 := by
    rw [scOptVal_def, ← hobj₀]
    refine csInf_le ⟨0, ?_⟩ ⟨G₀, c₀, isSCFeasible_iff.mpr ⟨hpart₀, hc₀_sph⟩, rfl⟩
    rintro _ ⟨G', c', _, rfl⟩; exact scObj_nonneg sameBoxProblem p G' c'
  exact le_antisymm hle (scOptVal_nonneg sameBoxProblem p)

/-- Counterexample to the literal statement of Corollary 3 with a single
cluster-independent active constraint subset `I`: on `sameBoxProblem` (`[0, 1]^2`, `K = L = 2`)
for any `1 ≤ p`, no optimal KKT clustering admits a shared size-`2` active subset `I` whose strict
conic hull contains every cluster cost vector `c ℓ`. -/
theorem corollary_same_constraints_literal_counterexample (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    sameBoxProblem.IsWellPosed ∧
    ¬ ∃ (G : Fin 2 → Finset (Fin 2)) (c : Fin 2 → (Fin 2 → ℝ))
      (x : Fin 2 → (Fin 2 → ℝ)) (y : Fin 2 → (Fin 4 → ℝ)) (I : Finset (Fin 4)),
      IsOptimalSC sameBoxProblem p G c ∧
      IsSCKKTFeasible sameBoxProblem G c x y ∧
      I.card = Fintype.card (Fin 2) ∧
      ∀ ℓ : Fin 2,
        c ℓ ∈ LinearProgramming.strictConicHull ℝ (fun i : I ↦ (boxDM 1 1).constraints i.1) := by
  refine ⟨sameBoxProblem_isWellPosed, ?_⟩
  rintro ⟨G, c, x, y, I, hopt, _, hcard, hcone⟩
  have hsc0 : scObj sameBoxProblem p G c = 0 :=
    (isOptimalSC_iff_scObj_eq_scOptVal.mp hopt).2.trans (sameBox_scOptVal_eq_zero p)
  have hpart := hopt.isSCFeasible.isClusterPartition
  let ℓ₀ := assignOfPartition hpart 0
  let ℓ₁ := assignOfPartition hpart 1
  have hpt₀ : pointInstability (boxDM 1 1) p ![1, 0] (c ℓ₀) = 0 := by
    have hle := ((le_clusterInstability_of_mem sameBoxProblem p (c ℓ₀)
      (assignOfPartition_spec hpart 0)).trans (le_scObj_of_mem sameBoxProblem p G c ℓ₀)).trans_eq
      hsc0
    simpa [sameBoxProblem_dm, sameBoxProblem_observed] using
      le_antisymm hle (pointInstability_nonneg _ p _ _)
  have hpt₁ : pointInstability (boxDM 1 1) p ![0, 1] (c ℓ₁) = 0 := by
    have hle := ((le_clusterInstability_of_mem sameBoxProblem p (c ℓ₁)
      (assignOfPartition_spec hpart 1)).trans (le_scObj_of_mem sameBoxProblem p G c ℓ₁)).trans_eq
      hsc0
    simpa [sameBoxProblem_dm, sameBoxProblem_observed] using
      le_antisymm hle (pointInstability_nonneg _ p _ _)
  have hopt_sub0 : ∀ z ∈ (boxDM 1 1).optSet (c ℓ₀), z = ![1, 0] := fun z hz ↦ by
    have hd : lpDist p ![1, 0] z = 0 := le_antisymm
      ((le_pointInstability_of_mem (sameBoxProblem_isWellPosed.dm_isWellPosed 0) p ![1, 0] (c ℓ₀)
        hz).trans_eq hpt₀) (lpDist_nonneg p _ _)
    exact ((lpDist_eq_zero_iff p).mp hd).symm
  have hopt_sub1 : ∀ z ∈ (boxDM 1 1).optSet (c ℓ₁), z = ![0, 1] := fun z hz ↦ by
    have hd : lpDist p ![0, 1] z = 0 := le_antisymm
      ((le_pointInstability_of_mem (sameBoxProblem_isWellPosed.dm_isWellPosed 0) p ![0, 1] (c ℓ₁)
        hz).trans_eq hpt₁) (lpDist_nonneg p _ _)
    exact ((lpDist_eq_zero_iff p).mp hd).symm
  obtain ⟨z₀, hz₀⟩ := (sameBoxProblem_isWellPosed.dm_isWellPosed 0).optSet_nonempty (c ℓ₀)
  have h10_opt : ![1, 0] ∈ (boxDM 1 1).optSet (c ℓ₀) := hopt_sub0 z₀ hz₀ ▸ hz₀
  obtain ⟨z₁, hz₁⟩ := (sameBoxProblem_isWellPosed.dm_isWellPosed 0).optSet_nonempty (c ℓ₁)
  have h01_opt : ![0, 1] ∈ (boxDM 1 1).optSet (c ℓ₁) := hopt_sub1 z₁ hz₁ ▸ hz₁
  have hlt00 : c ℓ₀ 0 < 0 := by
    by_contra hge; push Not at hge
    have h00_feas : (boxDM 1 1).IsFeasible ![0, 0] := boxDM_one_feasible_iff.mpr (by norm_num)
    have h00_opt : ![0, 0] ∈ (boxDM 1 1).optSet (c ℓ₀) := by
      rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
      refine ⟨h00_feas, fun x' hx' ↦ ?_⟩
      have hdot := (DecisionProblem.mem_optSet_iff.mp h10_opt).le_dotProduct hx'
      norm_num [dotProduct, Fin.sum_univ_two] at hdot ⊢
      linarith
    have heq := congrFun (hopt_sub0 ![0, 0] h00_opt) 0
    norm_num at heq
  have hlt01 : 0 < c ℓ₀ 1 := by
    by_contra hle; push Not at hle
    have h11_feas : (boxDM 1 1).IsFeasible ![1, 1] := boxDM_one_feasible_iff.mpr (by norm_num)
    have h11_opt : ![1, 1] ∈ (boxDM 1 1).optSet (c ℓ₀) := by
      rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
      refine ⟨h11_feas, fun x' hx' ↦ ?_⟩
      have hdot := (DecisionProblem.mem_optSet_iff.mp h10_opt).le_dotProduct hx'
      norm_num [dotProduct, Fin.sum_univ_two] at hdot ⊢
      linarith
    have heq := congrFun (hopt_sub0 ![1, 1] h11_opt) 1
    norm_num at heq
  have hlt10 : 0 < c ℓ₁ 0 := by
    by_contra hle; push Not at hle
    have h11_feas : (boxDM 1 1).IsFeasible ![1, 1] := boxDM_one_feasible_iff.mpr (by norm_num)
    have h11_opt : ![1, 1] ∈ (boxDM 1 1).optSet (c ℓ₁) := by
      rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
      refine ⟨h11_feas, fun x' hx' ↦ ?_⟩
      have hdot := (DecisionProblem.mem_optSet_iff.mp h01_opt).le_dotProduct hx'
      norm_num [dotProduct, Fin.sum_univ_two] at hdot ⊢
      linarith
    have heq := congrFun (hopt_sub1 ![1, 1] h11_opt) 0
    norm_num at heq
  have hlt11 : c ℓ₁ 1 < 0 := by
    by_contra hge; push Not at hge
    have h00_feas : (boxDM 1 1).IsFeasible ![0, 0] := boxDM_one_feasible_iff.mpr (by norm_num)
    have h00_opt : ![0, 0] ∈ (boxDM 1 1).optSet (c ℓ₁) := by
      rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
      refine ⟨h00_feas, fun x' hx' ↦ ?_⟩
      have hdot := (DecisionProblem.mem_optSet_iff.mp h01_opt).le_dotProduct hx'
      norm_num [dotProduct, Fin.sum_univ_two] at hdot ⊢
      linarith
    have heq := congrFun (hopt_sub1 ![0, 0] h00_opt) 1
    norm_num at heq
  have h0I := (boxDM_one_mem_strictConic_coords (hcone ℓ₁)).2.1 hlt10
  have h1I := (boxDM_one_mem_strictConic_coords (hcone ℓ₀)).2.2.2 hlt01
  have h2I := (boxDM_one_mem_strictConic_coords (hcone ℓ₀)).1 hlt00
  have h3I := (boxDM_one_mem_strictConic_coords (hcone ℓ₁)).2.2.1 hlt11
  have huniv : (Finset.univ : Finset (Fin 4)) ⊆ I := fun i _ ↦ by
    fin_cases i <;> assumption
  have h4le : 4 ≤ I.card := by simpa using Finset.card_le_card huniv
  have hcard2 : I.card = 2 := by simpa using hcard
  omega

end SameAsCounterexample

/-! ### Constraint-index dimension mismatch in Eq. (7k) -/

section ConstraintDimMismatch

/-- Every well-posed clustering problem on a nonempty decision space satisfies `m k ≠ n` in
cardinality (`Fintype.card n + 1 ≤ Fintype.card (m k)`), confirming that `v^k` in
Eq. (7k) must range over `{0, 1}^{m_k}` rather than `{0, 1}^n`. -/
theorem scLB_constraint_dim_mismatch {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (k : K) :
    Fintype.card n < Fintype.card (m k) ∧ Fintype.card (m k) ≠ Fintype.card n := by
  have hle := (hP.dm_isWellPosed k).card_add_one_le_rows
  omega

/-- Concrete constraint-count vs dimension separation on `example1Problem` (`m_k = 4 ≠ 2 = n`). -/
theorem example1_constraint_dim_mismatch (k : Fin 3) :
    Fintype.card (Fin 2) < Fintype.card (Fin 4) ∧ Fintype.card (Fin 4) ≠ Fintype.card (Fin 2) :=
  scLB_constraint_dim_mismatch example1Problem_isWellPosed k

end ConstraintDimMismatch

/-! ### Counterexample to literal pooled strict conic condition (Proposition 4(ii)) -/

section PooledConeCounterexample

/-- Second unit-box decision problem `[0, 1] × [-1, 0]` (`boxRowsFin2`, `rhs = [0, -1, -1, 0]`). -/
def pooledAltDM : DecisionProblem (Fin 4) (Fin 2) :=
  ⟨boxRowsFin2, ![0, -1, -1, 0]⟩

private lemma pooledAltDM_constraints_apply (i : Fin 4) (j : Fin 2) :
    pooledAltDM.constraints i j = boxRowsFin2 i j := rfl

private lemma pooledAltDM_rhs_apply (i : Fin 4) :
    pooledAltDM.rhs i = if i = 0 ∨ i = 3 then 0 else -1 := by
  fin_cases i <;> rfl

private lemma pooledAltDM_mulVec (x : Fin 2 → ℝ) (i : Fin 4) :
    (pooledAltDM.constraints *ᵥ x) i =
      if i = 0 then x 0 else if i = 1 then x 1 else if i = 2 then -x 0 else -x 1 := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pooledAltDM_constraints_apply,
      boxRowsFin2_apply]

private lemma pooledAltDM_transpose_mulVec (y : Fin 4 → ℝ) (j : Fin 2) :
    (pooledAltDM.constraintsᵀ *ᵥ y) j = if j = 0 then y 0 - y 2 else y 1 - y 3 := by
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pooledAltDM_constraints_apply,
      boxRowsFin2_apply] <;> ring

private lemma pooledAltDM_feasible_iff {x : Fin 2 → ℝ} :
    pooledAltDM.IsFeasible x ↔ 0 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 0 := by
  rw [DecisionProblem.isFeasible_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  norm_num [pooledAltDM_mulVec, pooledAltDM_rhs_apply]

private lemma pooledAltDM_isWellPosed : pooledAltDM.IsWellPosed := by
  rw [DecisionProblem.isWellPosed_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ))]
    refine ⟨1, fun x hx ↦ ?_⟩
    obtain ⟨h0, h1, h01, h10⟩ :=
      pooledAltDM_feasible_iff.mp (DecisionProblem.mem_feasibleSet_iff.mp hx)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; fin_cases j <;> rw [Real.norm_eq_abs, abs_le] <;> dsimp <;> constructor <;> linarith
  · rw [Optimization.LatticeFree.isIrredundantHalfspaceRep_iff]
    refine ⟨fun i h0 ↦ ?_, ⟨![1 / 2, -(1 / 2)], fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · fin_cases i
      · have := congrFun h0 0; norm_num [pooledAltDM_constraints_apply, boxRowsFin2_apply] at this
      · have := congrFun h0 1; norm_num [pooledAltDM_constraints_apply, boxRowsFin2_apply] at this
      · have := congrFun h0 0; norm_num [pooledAltDM_constraints_apply, boxRowsFin2_apply] at this
      · have := congrFun h0 1; norm_num [pooledAltDM_constraints_apply, boxRowsFin2_apply] at this
    · fin_cases i <;>
        norm_num [dotProduct, Fin.sum_univ_two, pooledAltDM_constraints_apply, boxRowsFin2_apply,
          pooledAltDM_rhs_apply]
    · fin_cases i
      · refine ⟨![0, -(1 / 2)], by norm_num [dotProduct, Fin.sum_univ_two,
          pooledAltDM_constraints_apply, boxRowsFin2_apply, pooledAltDM_rhs_apply], fun j hj ↦ ?_⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [dotProduct, Fin.sum_univ_two, pooledAltDM_constraints_apply, boxRowsFin2_apply,
            pooledAltDM_rhs_apply]
      · refine ⟨![1 / 2, -1], by norm_num [dotProduct, Fin.sum_univ_two,
          pooledAltDM_constraints_apply, boxRowsFin2_apply, pooledAltDM_rhs_apply], fun j hj ↦ ?_⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [dotProduct, Fin.sum_univ_two, pooledAltDM_constraints_apply, boxRowsFin2_apply,
            pooledAltDM_rhs_apply]
      · refine ⟨![1, -(1 / 2)], by norm_num [dotProduct, Fin.sum_univ_two,
          pooledAltDM_constraints_apply, boxRowsFin2_apply, pooledAltDM_rhs_apply], fun j hj ↦ ?_⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [dotProduct, Fin.sum_univ_two, pooledAltDM_constraints_apply, boxRowsFin2_apply,
            pooledAltDM_rhs_apply]
      · refine ⟨![1 / 2, 0], by norm_num [dotProduct, Fin.sum_univ_two,
          pooledAltDM_constraints_apply, boxRowsFin2_apply, pooledAltDM_rhs_apply], fun j hj ↦ ?_⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [dotProduct, Fin.sum_univ_two, pooledAltDM_constraints_apply, boxRowsFin2_apply,
            pooledAltDM_rhs_apply]
  · intro i
    rw [norm_toLp_one_eq_sum_abs]
    fin_cases i <;> norm_num [pooledAltDM_constraints_apply, boxRowsFin2_apply, Fin.sum_univ_two]

/-- Well-posed 2-DM 1-cluster problem in `ℝ²` (`[0, 1]^2` and `[0, 1] × [-1, 0]`, both observed at
`(0, 0)`), demonstrating that pooled strict conic membership fails Proposition 4(ii).
-/
def pooledConeCEProblem : ClusteringProblem (Fin 2) (Fin 1) (fun _ ↦ Fin 4) (Fin 2) :=
  ⟨![boxDM 1 1, pooledAltDM], ![ ![0, 0], ![0, 0] ]⟩

private lemma pooledConeCEProblem_dm₀ : pooledConeCEProblem.dm 0 = boxDM 1 1 := rfl

private lemma pooledConeCEProblem_dm₁ : pooledConeCEProblem.dm 1 = pooledAltDM := rfl

/-- Well-posedness of `pooledConeCEProblem`. -/
theorem pooledConeCEProblem_isWellPosed : pooledConeCEProblem.IsWellPosed := fun k ↦ by
  fin_cases k
  · exact sameBoxProblem_isWellPosed.dm_isWellPosed 0
  · exact pooledAltDM_isWellPosed

/-- Counterexample to the literal pooled strict conic condition in Proposition 4(ii):
`pooledConeCEProblem` is well-posed (in dimension `n = 2 ≤ 3`, so per-`k` active-row linear
independence holds automatically), yet for every sufficient `(M₁, M₂, M₃)` there is an optimal
`SC-LB` solution satisfying `IsPooledStrictConic` with `mipLBOptVal = 0 < 1 ≤ scOptVal`. -/
theorem prop4_pooled_cone_literal_counterexample :
    pooledConeCEProblem.IsWellPosed ∧
    (1 : ℝ) ≤ scOptVal pooledConeCEProblem 1 ∧
    ∀ {M₁ M₂ M₃ : ℝ}, IsSufficientBigM pooledConeCEProblem M₁ M₂ M₃ →
      ∃ u v x lam c cPos cNeg z,
        IsOptimalMIPLB pooledConeCEProblem 1 M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
        IsPooledStrictConic pooledConeCEProblem u v c ∧
        mipObj pooledConeCEProblem 1 x = 0 ∧
        mipLBOptVal pooledConeCEProblem 1 M₁ M₂ M₃ = 0 ∧
        mipObj pooledConeCEProblem 1 x < scOptVal pooledConeCEProblem 1 := by
  have hsc_ge : (1 : ℝ) ≤ scOptVal pooledConeCEProblem 1 := by
    rw [scOptVal_def]
    refine le_csInf ⟨scObj pooledConeCEProblem 1 (fun _ ↦ {0, 1}) (fun _ ↦ ![1, 0]),
      fun _ ↦ {0, 1}, fun _ ↦ ![1, 0], isSCFeasible_iff.mpr ⟨fun k ↦ ⟨0, by fin_cases k <;> simp,
        fun ℓ _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ by
        rw [mem_unitSphereL1_iff, norm_toLp_one_eq_sum_abs, Fin.sum_univ_two]; norm_num⟩, rfl⟩ ?_
    rintro _ ⟨G, c, hfeas, rfl⟩
    let v0 : Fin 2 → ℝ := ![if 0 ≤ c 0 0 then 0 else 1, 1]
    let v1 : Fin 2 → ℝ := ![if 0 ≤ c 0 0 then 0 else 1, -1]
    by_cases hc1 : c 0 1 ≤ 0
    · have hv0_opt : v0 ∈ (boxDM 1 1).optSet (c 0) := by
        rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
        refine ⟨boxDM_one_feasible_iff.mpr
          ⟨by dsimp [v0]; split_ifs <;> norm_num, by dsimp [v0]; norm_num,
           by dsimp [v0]; split_ifs <;> norm_num, by dsimp [v0]; norm_num⟩,
          fun x' hx' ↦ ?_⟩
        obtain ⟨hx0, _, hx01, hx11⟩ := boxDM_one_feasible_iff.mp hx'
        rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
        have ht0 : c 0 0 * v0 0 ≤ c 0 0 * x' 0 := by
          dsimp [v0]; split_ifs with h0
          · rw [mul_zero]; exact mul_nonneg h0 hx0
          · simpa using mul_le_mul_of_nonpos_left hx01 (not_le.mp h0).le
        have ht1 : c 0 1 * v0 1 ≤ c 0 1 * x' 1 := by
          dsimp [v0]; simpa using mul_le_mul_of_nonpos_left hx11 hc1
        exact add_le_add ht0 ht1
      have hdist : (1 : ℝ) ≤ lpDist 1 (pooledConeCEProblem.observed 0) v0 := by
        rw [lpDist_one_eq, Fin.sum_univ_two]
        have h1 : (1 : ℝ) ≤ |pooledConeCEProblem.observed 0 1 - v0 1| := by
          dsimp [pooledConeCEProblem, v0]; norm_num
        exact h1.trans (le_add_of_nonneg_left (abs_nonneg _))
      have hk0 : (0 : Fin 2) ∈ G 0 := by
        obtain ⟨ℓ₀, hℓ₀, _⟩ := hfeas.isClusterPartition 0
        rwa [Fin.eq_zero ℓ₀] at hℓ₀
      exact hdist.trans ((le_pointInstability_of_mem (pooledConeCEProblem_isWellPosed 0) 1 _ _
        hv0_opt).trans ((le_clusterInstability_of_mem pooledConeCEProblem 1 (c 0) hk0).trans
        (le_scObj_of_mem pooledConeCEProblem 1 G c 0)))
    · have hc1pos : 0 ≤ c 0 1 := (not_le.mp hc1).le
      have hv1_opt : v1 ∈ pooledAltDM.optSet (c 0) := by
        rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
        refine ⟨pooledAltDM_feasible_iff.mpr
          ⟨by dsimp [v1]; split_ifs <;> norm_num, by dsimp [v1]; norm_num,
           by dsimp [v1]; split_ifs <;> norm_num, by dsimp [v1]; norm_num⟩,
          fun x' hx' ↦ ?_⟩
        obtain ⟨hx0, hx1n, hx01, _⟩ := pooledAltDM_feasible_iff.mp hx'
        rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
        have ht0 : c 0 0 * v1 0 ≤ c 0 0 * x' 0 := by
          dsimp [v1]; split_ifs with h0
          · rw [mul_zero]; exact mul_nonneg h0 hx0
          · simpa using mul_le_mul_of_nonpos_left hx01 (not_le.mp h0).le
        have ht1 : c 0 1 * v1 1 ≤ c 0 1 * x' 1 := by
          dsimp [v1]; simpa using mul_le_mul_of_nonneg_left hx1n hc1pos
        exact add_le_add ht0 ht1
      have hdist : (1 : ℝ) ≤ lpDist 1 (pooledConeCEProblem.observed 1) v1 := by
        rw [lpDist_one_eq, Fin.sum_univ_two]
        have h1 : (1 : ℝ) ≤ |pooledConeCEProblem.observed 1 1 - v1 1| := by
          dsimp [pooledConeCEProblem, v1]; norm_num
        exact h1.trans (le_add_of_nonneg_left (abs_nonneg _))
      have hk1 : (1 : Fin 2) ∈ G 0 := by
        obtain ⟨ℓ₀, hℓ₀, _⟩ := hfeas.isClusterPartition 1
        rwa [Fin.eq_zero ℓ₀] at hℓ₀
      exact hdist.trans ((le_pointInstability_of_mem (pooledConeCEProblem_isWellPosed 1) 1 _ _
        hv1_opt).trans ((le_clusterInstability_of_mem pooledConeCEProblem 1 (c 0) hk1).trans
        (le_scObj_of_mem pooledConeCEProblem 1 G c 0)))
  refine ⟨pooledConeCEProblem_isWellPosed, hsc_ge, fun {M₁ M₂ M₃} hM ↦ ?_⟩
  have hM₂ : 1 ≤ M₂ := by
    have hli : LinearIndependent ℝ
        (fun i : ({0} : Finset (Fin 4)) ↦ (pooledConeCEProblem.dm 0).constraints i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hsub : g ⟨0, Finset.mem_singleton_self 0⟩ = 0 := by
        have h0 := congrFun hg 0
        simp only [Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at h0
        rw [pooledConeCEProblem_dm₀] at h0
        norm_num [boxDM_one_constraints_apply] at h0
        exact h0
      rcases i with ⟨val, hval⟩
      simp only [Finset.mem_singleton] at hval; subst hval; exact hsub
    have hc_sph : (![1, 0] : Fin 2 → ℝ) ∈ unitSphereL1 (Fin 2) := by
      rw [mem_unitSphereL1_iff, norm_toLp_one_eq_sum_abs, Fin.sum_univ_two]; norm_num
    have hyc : (pooledConeCEProblem.dm 0).constraintsᵀ *ᵥ ![1, 0, 0, 0] = ![1, 0] := by
      rw [pooledConeCEProblem_dm₀]
      ext j; fin_cases j <;> norm_num [boxDM_one_transpose_mulVec]
    have h := hM.dual_le hli hc_sph (fun i ↦ by fin_cases i <;> norm_num)
      (fun i hi ↦ by
        fin_cases i <;> first | exact absurd (Finset.mem_singleton_self 0) hi | norm_num)
      hyc 0
    simpa using h
  have hM₃ : 1 ≤ M₃ := by
    have hfeas1 : (![1, 1] : Fin 2 → ℝ) ∈ (pooledConeCEProblem.dm 0).feasibleSet := by
      rw [DecisionProblem.mem_feasibleSet_iff]; exact boxDM_one_feasible_iff.mpr (by norm_num)
    have h := hM.slack_le hfeas1 0
    rw [pooledConeCEProblem_dm₀] at h
    norm_num [boxDM_one_mulVec, boxDM_one_rhs_apply] at h
    exact h
  let u : Fin 2 → Fin 1 → Bool := fun _ _ ↦ true
  let v : Fin 2 → Fin 4 → Bool :=
    fun k ↦ if k = 0 then ![true, true, false, false] else ![true, false, false, true]
  let x : Fin 2 → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
  let lam : Fin 2 → Fin 4 → ℝ := fun _ ↦ ![1, 0, 0, 0]
  let c : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
  let cPos : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
  let cNeg : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
  let z : Fin 1 → (Fin 2 → Bool) := fun _ ↦ ![true, true]
  have hfeasLB : IsMIPLBFeasible pooledConeCEProblem M₁ M₂ M₃ u v x lam c cPos cNeg z := by
    rw [isMIPLBFeasible_iff]
    refine ⟨fun ℓ k j ↦ ?_, fun k i ↦ ?_, fun k i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun ℓ ↦ ?_, fun k i ↦ ?_⟩
    · obtain rfl : ℓ = 0 := Fin.eq_zero ℓ
      by_cases hk : k = 0
      · subst hk; rw [pooledConeCEProblem_dm₀]
        fin_cases j <;>
          norm_num [boxDM_one_transpose_mulVec, u, lam, c, boolToReal_true]
      · obtain rfl : k = 1 := by omega
        rw [pooledConeCEProblem_dm₁]
        fin_cases j <;>
          norm_num [pooledAltDM_transpose_mulVec, u, lam, c, boolToReal_true]
    · fin_cases k <;> fin_cases i <;>
        norm_num [v, lam, boolToReal_true, boolToReal_false] <;> linarith
    · by_cases hk : k = 0
      · subst hk; rw [pooledConeCEProblem_dm₀]
        fin_cases i <;>
          norm_num [boxDM_one_mulVec, boxDM_one_rhs_apply, x, v, boolToReal_true,
            boolToReal_false] <;>
          linarith [hM.pos₃]
      · obtain rfl : k = 1 := by omega
        rw [pooledConeCEProblem_dm₁]
        fin_cases i <;>
          norm_num [pooledAltDM_mulVec, pooledAltDM_rhs_apply, x, v, boolToReal_true,
            boolToReal_false] <;>
          linarith [hM.pos₃]
    · rw [Fin.sum_univ_four]
      fin_cases k <;> norm_num [v, boolToReal_true, boolToReal_false]
    · rw [Fin.sum_univ_one]; simp only [u, boolToReal_true]
    · rw [isL1Decomp_iff]
      refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · ext j; fin_cases j <;> dsimp [c, cPos, cNeg] <;> norm_num
      · fin_cases j <;> norm_num [cPos, z, boolToReal_true]
      · fin_cases j <;> norm_num [cNeg, z, boolToReal_true]
      · rw [Fin.sum_univ_two]; dsimp [cPos, cNeg]; norm_num
      · fin_cases j <;> dsimp [cPos] <;> norm_num
      · fin_cases j <;> dsimp [cNeg] <;> norm_num
    · fin_cases k <;> fin_cases i <;> dsimp [lam] <;> norm_num
  have hobj_zero : mipObj pooledConeCEProblem 1 x = 0 := by
    rw [mipObj_def]
    have hrange : Set.range (fun k ↦ lpDist 1 (pooledConeCEProblem.observed k) (x k)) = {0} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> simpa [pooledConeCEProblem, x] using hk.symm,
        fun h ↦ ⟨0, by simp [pooledConeCEProblem, x, h]⟩⟩
    rw [hrange, csSup_singleton]
  have hoptLB : IsOptimalMIPLB pooledConeCEProblem 1 M₁ M₂ M₃ u v x lam c cPos cNeg z :=
    ⟨hfeasLB, fun _ _ x' _ _ _ _ _ _ ↦ hobj_zero.symm ▸ mipObj_nonneg pooledConeCEProblem 1 x'⟩
  have hval_zero : mipLBOptVal pooledConeCEProblem 1 M₁ M₂ M₃ = 0 :=
    ((isOptimalMIPLB_iff_eq_mipLBOptVal.mp hoptLB).2).symm.trans hobj_zero
  have hpool : IsPooledStrictConic pooledConeCEProblem u v c := by
    intro ℓ
    let w : Fin 2 → Fin 4 → ℝ :=
      fun k ↦ if k = 0 then ![1 / 2, 1 / 2, 0, 0] else ![1 / 2, 0, 0, 1 / 2]
    refine ⟨w, fun k i hvi _ ↦ ?_, fun k i hnot ↦ ?_, ?_⟩
    · fin_cases k <;> fin_cases i
      · norm_num [w]
      · norm_num [w]
      · simp [v] at hvi
      · simp [v] at hvi
      · norm_num [w]
      · simp [v] at hvi
      · simp [v] at hvi
      · norm_num [w]
    · fin_cases k <;> fin_cases i
      · exact absurd ⟨by simp [v], rfl⟩ hnot
      · exact absurd ⟨by simp [v], rfl⟩ hnot
      · norm_num [w]
      · norm_num [w]
      · exact absurd ⟨by simp [v], rfl⟩ hnot
      · norm_num [w]
      · norm_num [w]
      · exact absurd ⟨by simp [v], rfl⟩ hnot
    · ext j
      simp only [Finset.sum_apply, Fin.sum_univ_two, Fin.sum_univ_four]
      rw [pooledConeCEProblem_dm₀, pooledConeCEProblem_dm₁]
      fin_cases j <;>
        norm_num [boxDM_one_constraints_apply, pooledAltDM_constraints_apply, boxRowsFin2_apply,
          w, c]
  exact ⟨u, v, x, lam, c, cPos, cNeg, z, hoptLB, hpool, hobj_zero, hval_zero, by linarith⟩

end PooledConeCounterexample

/-! ### Dimension-`4` counterexample to omitted active-row linear independence -/

section DepPolytopeCounterexample

/-- 4D pyramid-product decision problem `{|x₀| ≤ x₂, |x₁| ≤ x₂, x₂ ≤ 1, 0 ≤ x₃ ≤ 1}` in `ℝ⁴`.
At any apex point `(0, 0, 0, x₃)`, constraints `0..3` are active and linearly dependent (rank `3`),
providing strictly positive conic multipliers for `(0, 0, 1, 0)` while leaving coordinate `x₃` free
along `[0, 1]`. -/
noncomputable def depPolytopeDM : DecisionProblem (Fin 7) (Fin 4) :=
  ⟨Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / 2
      | 0, 2 => 1 / 2
      | 1, 0 => -(1 / 2)
      | 1, 2 => 1 / 2
      | 2, 1 => 1 / 2
      | 2, 2 => 1 / 2
      | 3, 1 => -(1 / 2)
      | 3, 2 => 1 / 2
      | 4, 2 => -1
      | 5, 3 => 1
      | 6, 3 => -1
      | _, _ => 0,
    ![0, 0, 0, 0, -1, 0, -1]⟩

private lemma depPolytopeDM_constraints_apply (i : Fin 7) (j : Fin 4) :
    depPolytopeDM.constraints i j =
      if i = 0 then (if j = 0 ∨ j = 2 then 1 / 2 else 0)
      else if i = 1 then (if j = 0 then -(1 / 2) else if j = 2 then 1 / 2 else 0)
      else if i = 2 then (if j = 1 ∨ j = 2 then 1 / 2 else 0)
      else if i = 3 then (if j = 1 then -(1 / 2) else if j = 2 then 1 / 2 else 0)
      else if i = 4 then (if j = 2 then -1 else 0)
      else if i = 5 then (if j = 3 then 1 else 0)
      else (if j = 3 then -1 else 0) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma depPolytopeDM_rhs_apply (i : Fin 7) :
    depPolytopeDM.rhs i = if i = 4 ∨ i = 6 then -1 else 0 := by
  fin_cases i <;> rfl

private lemma depPolytopeDM_mulVec (x : Fin 4 → ℝ) (i : Fin 7) :
    (depPolytopeDM.constraints *ᵥ x) i =
      if i = 0 then (1 / 2) * x 0 + (1 / 2) * x 2
      else if i = 1 then -(1 / 2) * x 0 + (1 / 2) * x 2
      else if i = 2 then (1 / 2) * x 1 + (1 / 2) * x 2
      else if i = 3 then -(1 / 2) * x 1 + (1 / 2) * x 2
      else if i = 4 then -x 2
      else if i = 5 then x 3
      else -x 3 := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, depPolytopeDM_constraints_apply]

private lemma depPolytopeDM_transpose_mulVec (y : Fin 7 → ℝ) (j : Fin 4) :
    (depPolytopeDM.constraintsᵀ *ᵥ y) j =
      if j = 0 then (1 / 2) * y 0 - (1 / 2) * y 1
      else if j = 1 then (1 / 2) * y 2 - (1 / 2) * y 3
      else if j = 2 then (1 / 2) * y 0 + (1 / 2) * y 1 + (1 / 2) * y 2 + (1 / 2) * y 3 - y 4
      else y 5 - y 6 := by
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, depPolytopeDM_constraints_apply] <;>
    ring

private lemma depPolytopeDM_feasible_iff {x : Fin 4 → ℝ} :
    depPolytopeDM.IsFeasible x ↔
      0 ≤ x 0 + x 2 ∧ 0 ≤ -x 0 + x 2 ∧ 0 ≤ x 1 + x 2 ∧ 0 ≤ -x 1 + x 2 ∧
        x 2 ≤ 1 ∧ 0 ≤ x 3 ∧ x 3 ≤ 1 := by
  rw [DecisionProblem.isFeasible_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  norm_num [depPolytopeDM_mulVec, depPolytopeDM_rhs_apply]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h5, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h5, by linarith⟩

/-- Single-DM, single-cluster problem in `ℝ⁴` on `depPolytopeDM` with observed decision
`(0, 0, 0, 1 / 2)`. -/
noncomputable def depPolytopeProblem : ClusteringProblem (Fin 1) (Fin 1) (fun _ ↦ Fin 7) (Fin 4) :=
  ⟨fun _ ↦ depPolytopeDM, fun _ ↦ ![0, 0, 0, 1 / 2]⟩

private lemma depPolytopeProblem_dm (k : Fin 1) :
    depPolytopeProblem.dm k = depPolytopeDM := rfl

/-- Well-posedness of `depPolytopeProblem`. -/
theorem depPolytopeProblem_isWellPosed : depPolytopeProblem.IsWellPosed := by
  have hdm : depPolytopeDM.IsWellPosed := by
    rw [DecisionProblem.isWellPosed_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 4 → ℝ))]
      refine ⟨1, fun x hx ↦ ?_⟩
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ :=
        depPolytopeDM_feasible_iff.mp (DecisionProblem.mem_feasibleSet_iff.mp hx)
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j; fin_cases j <;> rw [Real.norm_eq_abs, abs_le] <;> dsimp <;> constructor <;> linarith
    · rw [Optimization.LatticeFree.isIrredundantHalfspaceRep_iff]
      refine ⟨fun i h0 ↦ ?_, ⟨![0, 0, 1 / 2, 1 / 2], fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · fin_cases i
        · have := congrFun h0 0; norm_num [depPolytopeDM_constraints_apply] at this
        · have := congrFun h0 0; norm_num [depPolytopeDM_constraints_apply] at this
        · have := congrFun h0 1; norm_num [depPolytopeDM_constraints_apply] at this
        · have := congrFun h0 1; norm_num [depPolytopeDM_constraints_apply] at this
        · have := congrFun h0 2; norm_num [depPolytopeDM_constraints_apply] at this
        · have := congrFun h0 3; norm_num [depPolytopeDM_constraints_apply] at this
        · have := congrFun h0 3; norm_num [depPolytopeDM_constraints_apply] at this
      · fin_cases i <;>
          norm_num [dotProduct, Fin.sum_univ_four, depPolytopeDM_constraints_apply,
            depPolytopeDM_rhs_apply]
      · refine ⟨match i with
            | 0 => ![-(1 / 2), 0, 1 / 2, 1 / 2]
            | 1 => ![1 / 2, 0, 1 / 2, 1 / 2]
            | 2 => ![0, -(1 / 2), 1 / 2, 1 / 2]
            | 3 => ![0, 1 / 2, 1 / 2, 1 / 2]
            | 4 => ![0, 0, 1, 1 / 2]
            | 5 => ![0, 0, 1 / 2, 0]
            | 6 => ![0, 0, 1 / 2, 1], ?_, fun j hj ↦ ?_⟩
        · fin_cases i <;>
            norm_num [dotProduct, Fin.sum_univ_four, depPolytopeDM_constraints_apply,
              depPolytopeDM_rhs_apply]
        · fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hj |
              norm_num [dotProduct, Fin.sum_univ_four, depPolytopeDM_constraints_apply,
                depPolytopeDM_rhs_apply]
    · intro i
      rw [norm_toLp_one_eq_sum_abs]
      fin_cases i <;> norm_num [Fin.sum_univ_four, depPolytopeDM_constraints_apply]
  exact fun _ ↦ hdm

private lemma sum_coe_sort_pair7 (f : Fin 7 → ℝ) :
    (∑ i : ({0, 1} : Finset (Fin 7)), f i.1) = f 0 + f 1 := by
  have hcoe : (∑ i : ({0, 1} : Finset (Fin 7)), f i.1) =
      ∑ i ∈ ({0, 1} : Finset (Fin 7)), f i :=
    Finset.sum_coe_sort ({0, 1} : Finset (Fin 7)) f
  rw [hcoe, Finset.sum_pair (by decide : (0 : Fin 7) ≠ 1)]

/-- 4D counterexample to both Proposition 4(ii) and the literal upper-bound MIP
Eq. (8) / Proposition 5 when per-`k` active-row linear
independence is omitted: `depPolytopeProblem` is well-posed (`n = 4`), yet for every sufficient
`(M₁, M₂, M₃)` and every `0 < α ≤ 1 / 2`, choosing the linearly dependent active face `{0, 1, 2, 3}`
at `(0, 0, 0, 1 / 2)` yields an optimal `SC-LB` and literally `SC-UB`-feasible solution with
strict conic multipliers and `mipLBOptVal = mipUBLiteralOptVal = 0 < 1 / 2 ≤ scOptVal`. -/
theorem depPolytope_literal_counterexample :
    depPolytopeProblem.IsWellPosed ∧
    (1 / 2 : ℝ) ≤ scOptVal depPolytopeProblem 1 ∧
    ∀ {M₁ M₂ M₃ : ℝ}, IsSufficientBigM depPolytopeProblem M₁ M₂ M₃ →
      ∀ {α : ℝ}, 0 < α → α ≤ 1 / 2 →
      ∃ u v x lam c cPos cNeg z,
        IsOptimalMIPLB depPolytopeProblem 1 M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
        (∀ ℓ k, u k ℓ = true → c ℓ ∈ LinearProgramming.strictConicHull ℝ
          (fun i : {i // v k i = true} ↦ (depPolytopeProblem.dm k).constraints i.1)) ∧
        IsPooledStrictConic depPolytopeProblem u v c ∧
        IsMIPUBLiteralFeasible depPolytopeProblem M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
        mipObj depPolytopeProblem 1 x = 0 ∧
        mipLBOptVal depPolytopeProblem 1 M₁ M₂ M₃ = 0 ∧
        mipUBLiteralOptVal depPolytopeProblem 1 M₁ M₂ M₃ α = 0 ∧
        mipUBLiteralOptVal depPolytopeProblem 1 M₁ M₂ M₃ α < scOptVal depPolytopeProblem 1 := by
  have hsc_ge : (1 / 2 : ℝ) ≤ scOptVal depPolytopeProblem 1 := by
    rw [scOptVal_def]
    refine le_csInf ⟨scObj depPolytopeProblem 1 (fun _ ↦ {0}) (fun _ ↦ ![0, 0, 1, 0]),
      fun _ ↦ {0}, fun _ ↦ ![0, 0, 1, 0], isSCFeasible_iff.mpr ⟨fun k ↦ ⟨0,
        by simp [Fin.eq_zero k], fun ℓ _ ↦ by simp [Subsingleton.elim ℓ 0]⟩, fun _ ↦ by
        rw [mem_unitSphereL1_iff, norm_toLp_one_eq_sum_abs, Fin.sum_univ_four]; norm_num⟩, rfl⟩ ?_
    rintro _ ⟨G, c, hfeas, rfl⟩
    obtain ⟨x₀, hx₀⟩ := (depPolytopeProblem_isWellPosed 0).optSet_nonempty (c 0)
    have hx₀_opt := DecisionProblem.mem_optSet_iff.mp hx₀
    obtain ⟨h0, h1, h2, h3, h4, _, _⟩ := depPolytopeDM_feasible_iff.mp hx₀_opt.isFeasible
    let z : Fin 4 → ℝ := ![x₀ 0, x₀ 1, x₀ 2, if 0 ≤ c 0 3 then 0 else 1]
    have hz_opt : z ∈ depPolytopeDM.optSet (c 0) := by
      rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
      refine ⟨depPolytopeDM_feasible_iff.mpr ⟨h0, h1, h2, h3, h4,
        by dsimp [z]; split_ifs <;> norm_num, by dsimp [z]; split_ifs <;> norm_num⟩,
        fun x' hx' ↦ ?_⟩
      have hle := hx₀_opt.le_dotProduct hx'
      obtain ⟨_, _, _, _, _, hx'5, hx'6⟩ := depPolytopeDM_feasible_iff.mp hx'
      have hdot : c 0 ⬝ᵥ z ≤ c 0 ⬝ᵥ x₀ := by
        rw [dotProduct, Fin.sum_univ_four, dotProduct, Fin.sum_univ_four]
        have ht3 : c 0 3 * z 3 ≤ c 0 3 * x₀ 3 := by
          obtain ⟨_, _, _, _, _, hx₀5, hx₀6⟩ := depPolytopeDM_feasible_iff.mp hx₀_opt.isFeasible
          dsimp [z]; split_ifs with hc3
          · rw [mul_zero]; exact mul_nonneg hc3 hx₀5
          · simpa using mul_le_mul_of_nonpos_left hx₀6 (not_le.mp hc3).le
        dsimp [z] at ht3 ⊢; linarith
      exact hdot.trans hle
    have hdist : (1 / 2 : ℝ) ≤ lpDist 1 (depPolytopeProblem.observed 0) z := by
      rw [lpDist_one_eq, Fin.sum_univ_four]
      have h3abs : (1 / 2 : ℝ) ≤ |depPolytopeProblem.observed 0 3 - z 3| := by
        dsimp [depPolytopeProblem, z]; split_ifs <;> norm_num
      have hnn0 := abs_nonneg (depPolytopeProblem.observed 0 0 - z 0)
      have hnn1 := abs_nonneg (depPolytopeProblem.observed 0 1 - z 1)
      have hnn2 := abs_nonneg (depPolytopeProblem.observed 0 2 - z 2)
      linarith
    have hk0 : (0 : Fin 1) ∈ G 0 := by
      obtain ⟨ℓ₀, hℓ₀, _⟩ := hfeas.isClusterPartition 0
      rwa [Fin.eq_zero ℓ₀] at hℓ₀
    exact hdist.trans ((le_pointInstability_of_mem (depPolytopeProblem_isWellPosed 0) 1 _ _
      hz_opt).trans ((le_clusterInstability_of_mem depPolytopeProblem 1 (c 0) hk0).trans
      (le_scObj_of_mem depPolytopeProblem 1 G c 0)))
  refine ⟨depPolytopeProblem_isWellPosed, hsc_ge, fun {M₁ M₂ M₃} hM {α} hα hα_le ↦ ?_⟩
  have hM₂ : 1 ≤ M₂ := by
    have hli : LinearIndependent ℝ
        (fun i : ({0, 1} : Finset (Fin 7)) ↦ (depPolytopeProblem.dm 0).constraints i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨val, hval⟩
      have h0 : g ⟨0, by simp⟩ * (1 / 2 : ℝ) + g ⟨1, by simp⟩ * (-(1 / 2)) = 0 := by
        have hv0 := congrFun hg 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv0
        let f : Fin 7 → ℝ := fun i ↦
          if h : i ∈ ({0, 1} : Finset (Fin 7)) then
            g ⟨i, h⟩ * (depPolytopeProblem.dm 0).constraints i 0 else 0
        have hcongr : (∑ i : ({0, 1} : Finset (Fin 7)),
            g i * (depPolytopeProblem.dm 0).constraints i.1 0) =
            ∑ i : ({0, 1} : Finset (Fin 7)), f i.1 :=
          Fintype.sum_congr _ _ fun i ↦ by
            dsimp [f]; split_ifs with h
            · rfl
            · exact absurd i.2 h
        rw [hcongr, sum_coe_sort_pair7 f] at hv0
        simpa [f, depPolytopeProblem_dm, depPolytopeDM_constraints_apply] using hv0
      have h2 : g ⟨0, by simp⟩ * (1 / 2 : ℝ) + g ⟨1, by simp⟩ * (1 / 2) = 0 := by
        have hv2 := congrFun hg 2
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv2
        let f : Fin 7 → ℝ := fun i ↦
          if h : i ∈ ({0, 1} : Finset (Fin 7)) then
            g ⟨i, h⟩ * (depPolytopeProblem.dm 0).constraints i 2 else 0
        have hcongr : (∑ i : ({0, 1} : Finset (Fin 7)),
            g i * (depPolytopeProblem.dm 0).constraints i.1 2) =
            ∑ i : ({0, 1} : Finset (Fin 7)), f i.1 :=
          Fintype.sum_congr _ _ fun i ↦ by
            dsimp [f]; split_ifs with h
            · rfl
            · exact absurd i.2 h
        rw [hcongr, sum_coe_sort_pair7 f] at hv2
        simpa [f, depPolytopeProblem_dm, depPolytopeDM_constraints_apply] using hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hval
      rcases hval with rfl | rfl <;> linarith
    have hc_sph : (![0, 0, 1, 0] : Fin 4 → ℝ) ∈ unitSphereL1 (Fin 4) := by
      rw [mem_unitSphereL1_iff, norm_toLp_one_eq_sum_abs, Fin.sum_univ_four]; norm_num
    have hyc : (depPolytopeProblem.dm 0).constraintsᵀ *ᵥ ![1, 1, 0, 0, 0, 0, 0] =
        ![0, 0, 1, 0] := by
      rw [depPolytopeProblem_dm]
      ext j; fin_cases j <;> norm_num [depPolytopeDM_transpose_mulVec]
    have h := hM.dual_le hli hc_sph (fun i ↦ by fin_cases i <;> norm_num)
      (fun i hi ↦ by fin_cases i <;> first | exact absurd (by decide) hi | norm_num) hyc 0
    simpa using h
  have hM₃ : 1 ≤ M₃ := by
    have hfeas0 : (![0, 0, 0, 1 / 2] : Fin 4 → ℝ) ∈ (depPolytopeProblem.dm 0).feasibleSet := by
      rw [DecisionProblem.mem_feasibleSet_iff]; exact depPolytopeDM_feasible_iff.mpr (by norm_num)
    have h := hM.slack_le hfeas0 4
    rw [depPolytopeProblem_dm] at h
    norm_num [depPolytopeDM_mulVec, depPolytopeDM_rhs_apply] at h
    exact h
  let u : Fin 1 → Fin 1 → Bool := fun _ _ ↦ true
  let v : Fin 1 → Fin 7 → Bool := fun _ ↦ ![true, true, true, true, false, false, false]
  let x : Fin 1 → (Fin 4 → ℝ) := fun _ ↦ ![0, 0, 0, 1 / 2]
  let lam : Fin 1 → Fin 7 → ℝ := fun _ ↦ ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 0, 0]
  let c : Fin 1 → (Fin 4 → ℝ) := fun _ ↦ ![0, 0, 1, 0]
  let cPos : Fin 1 → (Fin 4 → ℝ) := fun _ ↦ ![0, 0, 1, 0]
  let cNeg : Fin 1 → (Fin 4 → ℝ) := fun _ ↦ ![0, 0, 0, 0]
  let z : Fin 1 → (Fin 4 → Bool) := fun _ ↦ ![true, true, true, true]
  have hfeasLB : IsMIPLBFeasible depPolytopeProblem M₁ M₂ M₃ u v x lam c cPos cNeg z := by
    rw [isMIPLBFeasible_iff]
    refine ⟨fun ℓ k j ↦ ?_, fun k i ↦ ?_, fun k i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun ℓ ↦ ?_, fun k i ↦ ?_⟩
    · rw [depPolytopeProblem_dm]
      fin_cases j <;>
        norm_num [depPolytopeDM_transpose_mulVec, u, lam, c, boolToReal_true]
    · fin_cases i <;> norm_num [v, lam, boolToReal_true, boolToReal_false] <;> linarith
    · rw [depPolytopeProblem_dm]
      fin_cases i <;>
        norm_num [depPolytopeDM_mulVec, depPolytopeDM_rhs_apply, x, v, boolToReal_true,
          boolToReal_false] <;>
        linarith [hM.pos₃]
    · rw [Fin.sum_univ_seven]; norm_num [v, boolToReal_true, boolToReal_false]
    · rw [Fin.sum_univ_one]; simp only [u, boolToReal_true]
    · rw [isL1Decomp_iff]
      refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · ext j; fin_cases j <;> dsimp [c, cPos, cNeg] <;> norm_num
      · fin_cases j <;> norm_num [cPos, z, boolToReal_true]
      · fin_cases j <;> norm_num [cNeg, z, boolToReal_true]
      · rw [Fin.sum_univ_four]; dsimp [cPos, cNeg]; norm_num
      · fin_cases j <;> dsimp [cPos] <;> norm_num
      · fin_cases j <;> dsimp [cNeg] <;> norm_num
    · fin_cases i <;> dsimp [lam] <;> norm_num
  have hfeasLitUB : IsMIPUBLiteralFeasible depPolytopeProblem M₁ M₂ M₃ α u v x lam c cPos cNeg z :=
    ⟨hfeasLB, fun _ i ↦ by
      fin_cases i <;> norm_num [v, lam, boolToReal_true, boolToReal_false] <;> linarith⟩
  have hobj_zero : mipObj depPolytopeProblem 1 x = 0 := by
    rw [mipObj_def]
    have hrange : Set.range (fun k ↦ lpDist 1 (depPolytopeProblem.observed k) (x k)) = {0} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k; simpa [depPolytopeProblem, x] using hk.symm,
        fun h ↦ ⟨0, by simp [depPolytopeProblem, x, h]⟩⟩
    rw [hrange, csSup_singleton]
  have hoptLB : IsOptimalMIPLB depPolytopeProblem 1 M₁ M₂ M₃ u v x lam c cPos cNeg z :=
    ⟨hfeasLB, fun _ _ x' _ _ _ _ _ _ ↦ hobj_zero.symm ▸ mipObj_nonneg depPolytopeProblem 1 x'⟩
  have hvalLB_zero : mipLBOptVal depPolytopeProblem 1 M₁ M₂ M₃ = 0 :=
    ((isOptimalMIPLB_iff_eq_mipLBOptVal.mp hoptLB).2).symm.trans hobj_zero
  have hvalUB_zero : mipUBLiteralOptVal depPolytopeProblem 1 M₁ M₂ M₃ α = 0 := by
    rw [mipUBLiteralOptVal_def]
    have hleast : IsLeast
        {r | ∃ u' v' x' lam' c' cPos' cNeg' z',
          IsMIPUBLiteralFeasible depPolytopeProblem M₁ M₂ M₃ α u' v' x' lam' c' cPos' cNeg' z' ∧
          mipObj depPolytopeProblem 1 x' = r} 0 :=
      ⟨⟨u, v, x, lam, c, cPos, cNeg, z, hfeasLitUB, hobj_zero⟩,
        by rintro _ ⟨_, _, x', _, _, _, _, _, _, rfl⟩
           exact mipObj_nonneg depPolytopeProblem 1 x'⟩
    exact hleast.csInf_eq
  have hcone_k : ∀ ℓ k, u k ℓ = true → c ℓ ∈ LinearProgramming.strictConicHull ℝ
      (fun i : {i // v k i = true} ↦ (depPolytopeProblem.dm k).constraints i.1) := by
    intro ℓ k _
    obtain rfl : k = 0 := Fin.eq_zero k
    rw [LinearProgramming.mem_strictConicHull_iff]
    refine ⟨fun i ↦ lam 0 i.1, fun i ↦ ?_, ?_⟩
    · rcases i with ⟨val, hval⟩
      fin_cases val
      · norm_num [lam]
      · norm_num [lam]
      · norm_num [lam]
      · norm_num [lam]
      · simp [v] at hval
      · simp [v] at hval
      · simp [v] at hval
    · ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hcongr1 :
          ∑ i : {i // v 0 i = true}, lam 0 i.1 * (depPolytopeProblem.dm 0).constraints i.1 j =
            ∑ i : {i // i ∈ Finset.univ.filter fun i : Fin 7 ↦ v 0 i = true},
              lam 0 i.1 * (depPolytopeProblem.dm 0).constraints i.1 j :=
        Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun _ ↦ rfl
      have hcongr2 :
          (∑ i : {i // i ∈ Finset.univ.filter fun i : Fin 7 ↦ v 0 i = true},
              lam 0 i.1 * (depPolytopeProblem.dm 0).constraints i.1 j) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 7 ↦ v 0 i = true),
              lam 0 i * (depPolytopeProblem.dm 0).constraints i j :=
        Finset.sum_coe_sort (Finset.univ.filter fun i : Fin 7 ↦ v 0 i = true)
          (fun i ↦ lam 0 i * (depPolytopeProblem.dm 0).constraints i j)
      have hsub :
          ∑ i ∈ Finset.univ.filter (fun i : Fin 7 ↦ v 0 i = true),
              lam 0 i * (depPolytopeProblem.dm 0).constraints i j =
            ∑ i : Fin 7, lam 0 i * (depPolytopeProblem.dm 0).constraints i j :=
        Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
          fin_cases i
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v]⟩) hi
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v]⟩) hi
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v]⟩) hi
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v]⟩) hi
          · norm_num [lam]
          · norm_num [lam]
          · norm_num [lam]
      rw [hcongr1, hcongr2, hsub, Fin.sum_univ_seven, depPolytopeProblem_dm]
      fin_cases j <;> norm_num [depPolytopeDM_constraints_apply, lam, c]
  have hpool : IsPooledStrictConic depPolytopeProblem u v c := by
    intro ℓ
    refine ⟨lam, fun k i hvi _ ↦ ?_, fun k i hnot ↦ ?_, ?_⟩
    · obtain rfl : k = 0 := Fin.eq_zero k
      fin_cases i
      · norm_num [lam]
      · norm_num [lam]
      · norm_num [lam]
      · norm_num [lam]
      · simp [v] at hvi
      · simp [v] at hvi
      · simp [v] at hvi
    · obtain rfl : k = 0 := Fin.eq_zero k
      fin_cases i
      · exact absurd ⟨by simp [v], rfl⟩ hnot
      · exact absurd ⟨by simp [v], rfl⟩ hnot
      · exact absurd ⟨by simp [v], rfl⟩ hnot
      · exact absurd ⟨by simp [v], rfl⟩ hnot
      · norm_num [lam]
      · norm_num [lam]
      · norm_num [lam]
    · ext j
      simp only [Finset.sum_apply, Fin.sum_univ_one, Fin.sum_univ_seven, depPolytopeProblem_dm]
      fin_cases j <;> norm_num [depPolytopeDM_constraints_apply, lam, c]
  exact ⟨u, v, x, lam, c, cPos, cNeg, z, hoptLB, hcone_k, hpool, hfeasLitUB,
    hobj_zero, hvalLB_zero, hvalUB_zero, by linarith⟩

end DepPolytopeCounterexample

end OptimalityClustering

end Papers.arxiv_2107_05351
