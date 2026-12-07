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

public import Papers.arxiv_2107_05351.Defs

/-!
# Optimality-Based Clustering Models and Stability Formulations

Formalizes the optimality-based clustering formulations, cluster instability measures, KKT
reformulation, illustrative counterexample, two-stage heuristics (`CI` and `IC`), and model
comparison proposition from Shahmoradi and Lee, *Optimality-Based Clustering: An Inverse
Optimization Approach*. All declarations live in `Papers.arxiv_2107_05351.OptimalityClustering`.

## Main declarations

- Centroid & initial models: `centroidClusteringObj`, `empiricalCentroidObj`,
  `IsOptClustFeasible`, `optClustObj`.
- Instability: `pointInstability`, `clusterInstability`,
  `exists_extreme_point_attaining_pointInstability`, `finite_range_pointInstability`.
- Stability-driven model `SC(K, L)`: `IsSCFeasible`, `scObj`, `scOptVal`, `IsOptimalSC`,
  `exists_isOptimalSC`, `isOptimalSC_iff_scObj_eq_scOptVal`, `exists_isOptimal_clusterCost`.
- KKT reformulation: `IsSCKKTFeasible`, `scKKTObj`, `scKKTWorstObj`, `scKKTWorstObj_eq_scObj`,
  `scLiteralKKTOptVal`.
- Illustrative Example 1: `example1Problem`, `example1Problem_isWellPosed`, `example1KMeansPart`,
  `example1PrefPart`, `example1_kmeans_partition_strict_min`, `example1_optClust_zero_at_pref`,
  `example1_optClust_kmeans_pos`, `example1_instability_dm0`.
- Two-stage heuristics & comparison: `IsOptimalCIStage1`, `IsOptimalCIStage2`, `IsCIClustering`,
  `exists_isCIClustering`, `IsOptimalICStage1`, `IsOptimalICStage2`, `IsICPostProcessed`,
  `IsICClustering`, `exists_isICClustering`, `models_compare_ci`, `models_compare_ic`,
  `models_compare`.

## Source correspondence

Corresponds to Shahmoradi & Lee (`arXiv:2107.05351v3`):
- Section 2.1 (centroid clustering): `centroidClusteringObj`, `empiricalCentroidObj`.
- Eq. (1): `IsOptClustFeasible`, `optClustObj`.
- Example 1: `example1Problem`, `example1Problem_isWellPosed`,
  `example1KMeansPart`, `example1PrefPart`, `example1_kmeans_partition_strict_min`,
  `example1_optClust_zero_at_pref`, `example1_optClust_kmeans_pos`, `example1_instability_dm0`.
- Section 2.3 (per-k instability): `pointInstability`,
  `exists_extreme_point_attaining_pointInstability`, `finite_range_pointInstability`.
- Eq. (2): `clusterInstability`.
- Eq. (3): `IsSCFeasible`, `scObj`, `scOptVal`, `IsOptimalSC`,
  `exists_isOptimalSC`, `isOptimalSC_iff_scObj_eq_scOptVal`.
- Eq. (4): `IsSCKKTFeasible`, `scKKTObj`, `scKKTWorstObj`, `scKKTWorstObj_eq_scObj`,
  `scLiteralKKTOptVal`.
- Eq. (5): `IsOptimalCIStage1`, `IsOptimalCIStage2`, `IsCIClustering`,
  `exists_isCIClustering`.
- Eq. (6): `IsOptimalICStage1`, `IsOptimalICStage2`, `IsICPostProcessed`,
  `IsICClustering`, `exists_isICClustering`.
- Proposition 1: `models_compare_ci`, `models_compare_ic`, `models_compare`.

## Formalization Notes

In the source paper, the KKT reformulation Eq. (4) literally minimizes over `(x^k, y^k)` jointly
with `(G, c)` (`scLiteralKKTOptVal`), whereas equivalence with `SC(K, L)` holds for the minimax
formulation (`scKKTWorstObj`).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2107_05351

namespace OptimalityClustering

/-! ### Centroid clustering and initial optimality-based clustering -/

section CentroidAndOptClust

/-- General centroid-based clustering objective `∑ ℓ, ∑ k ∈ G ℓ, d (f k) (x ℓ)`. -/
def centroidClusteringObj {K L E : Type*} [Fintype L] (d : E → E → ℝ)
    (G : L → Finset K) (f : K → E) (x : L → E) : ℝ :=
  ∑ ℓ : L, ∑ k ∈ G ℓ, d (f k) (x ℓ)

lemma centroidClusteringObj_def {K L E : Type*} [Fintype L] (d : E → E → ℝ)
    (G : L → Finset K) (f : K → E) (x : L → E) :
    centroidClusteringObj d G f x = ∑ ℓ : L, ∑ k ∈ G ℓ, d (f k) (x ℓ) := rfl

/-- Nonnegativity of `centroidClusteringObj` for a nonnegative dissimilarity function `d`. -/
theorem centroidClusteringObj_nonneg {K L E : Type*} [Fintype L] {d : E → E → ℝ}
    (hd : ∀ u v, 0 ≤ d u v) (G : L → Finset K) (f : K → E) (x : L → E) :
    0 ≤ centroidClusteringObj d G f x := by
  rw [centroidClusteringObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hd _ _

/-- Centroid clustering objective in $\ell^p$ distance using each cluster's empirical centroid. -/
noncomputable def empiricalCentroidObj {K L n : Type*} [Fintype L] [Fintype n]
    (p : ℝ≥0∞) (G : L → Finset K) (f : K → (n → ℝ)) : ℝ :=
  centroidClusteringObj (lpDist p) G f (fun ℓ ↦ clusterCentroid (G ℓ) f)

lemma empiricalCentroidObj_def {K L n : Type*} [Fintype L] [Fintype n]
    (p : ℝ≥0∞) (G : L → Finset K) (f : K → (n → ℝ)) :
    empiricalCentroidObj p G f =
      centroidClusteringObj (lpDist p) G f (fun ℓ ↦ clusterCentroid (G ℓ) f) := rfl

/-- Nonnegativity of `empiricalCentroidObj`. -/
theorem empiricalCentroidObj_nonneg {K L n : Type*} [Fintype L] [Fintype n]
    (p : ℝ≥0∞) (G : L → Finset K) (f : K → (n → ℝ)) :
    0 ≤ empiricalCentroidObj p G f :=
  centroidClusteringObj_nonneg (fun _ _ ↦ lpDist_nonneg p _ _) G f _

/-- Feasibility for the initial optimality-based clustering model: `G` partitions `K`, every
cluster cost vector `c ℓ` lies on the $L^1$ unit sphere, and every assigned `x k` is optimal for
`(P.dm k)` under `c ℓ`. -/
def IsOptClustFeasible {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (G : L → Finset K) (c : L → (n → ℝ))
    (x : K → (n → ℝ)) : Prop :=
  IsClusterPartition G ∧ (∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
    ∀ ℓ, ∀ k ∈ G ℓ, x k ∈ (P.dm k).optSet (c ℓ)

lemma isOptClustFeasible_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (G : L → Finset K) (c : L → (n → ℝ))
    (x : K → (n → ℝ)) :
    IsOptClustFeasible P G c x =
      (IsClusterPartition G ∧ (∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
        ∀ ℓ, ∀ k ∈ G ℓ, x k ∈ (P.dm k).optSet (c ℓ)) := rfl

@[simp, grind =]
lemma isOptClustFeasible_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {G : L → Finset K} {c : L → (n → ℝ)}
    {x : K → (n → ℝ)} :
    IsOptClustFeasible P G c x ↔
      IsClusterPartition G ∧ (∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
        ∀ ℓ, ∀ k ∈ G ℓ, x k ∈ (P.dm k).optSet (c ℓ) := .rfl

/-- Partition projection from `IsOptClustFeasible`. -/
theorem IsOptClustFeasible.isClusterPartition {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {G : L → Finset K} {c : L → (n → ℝ)} {x : K → (n → ℝ)}
    (h : IsOptClustFeasible P G c x) : IsClusterPartition G := h.1

/-- Unit-$L^1$-sphere projection from `IsOptClustFeasible`. -/
theorem IsOptClustFeasible.mem_unitSphereL1 {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {G : L → Finset K} {c : L → (n → ℝ)} {x : K → (n → ℝ)}
    (h : IsOptClustFeasible P G c x) (ℓ : L) : c ℓ ∈ unitSphereL1 n := h.2.1 ℓ

/-- Optimality projection from `IsOptClustFeasible`. -/
theorem IsOptClustFeasible.mem_optSet {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {G : L → Finset K} {c : L → (n → ℝ)} {x : K → (n → ℝ)}
    (h : IsOptClustFeasible P G c x) {ℓ : L} {k : K} (hk : k ∈ G ℓ) :
    x k ∈ (P.dm k).optSet (c ℓ) := h.2.2 ℓ k hk

/-- Objective function `∑ ℓ, ∑ k ∈ G ℓ, lpDist p (P.observed k) (x k)` of the initial
optimality-based clustering model. -/
noncomputable def optClustObj {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [Fintype n] (p : ℝ≥0∞) (P : ClusteringProblem K L m n)
    (G : L → Finset K) (x : K → (n → ℝ)) : ℝ :=
  ∑ ℓ : L, ∑ k ∈ G ℓ, lpDist p (P.observed k) (x k)

lemma optClustObj_def {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [Fintype n] (p : ℝ≥0∞) (P : ClusteringProblem K L m n)
    (G : L → Finset K) (x : K → (n → ℝ)) :
    optClustObj p P G x = ∑ ℓ : L, ∑ k ∈ G ℓ, lpDist p (P.observed k) (x k) := rfl

/-- Nonnegativity of `optClustObj`. -/
theorem optClustObj_nonneg {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [Fintype n] (p : ℝ≥0∞) (P : ClusteringProblem K L m n)
    (G : L → Finset K) (x : K → (n → ℝ)) :
    0 ≤ optClustObj p P G x := by
  rw [optClustObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ lpDist_nonneg p _ _

/-- For any cluster partition `G`, `optClustObj p P G x` equals the sum of $\ell^p$ distances
over all decision makers `k : K`. -/
theorem optClustObj_eq_sum_univ {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype K] [Fintype L] [Fintype n] (p : ℝ≥0∞) (P : ClusteringProblem K L m n)
    {G : L → Finset K} (hG : IsClusterPartition G) (x : K → (n → ℝ)) :
    optClustObj p P G x = ∑ k : K, lpDist p (P.observed k) (x k) := by
  classical
  rw [optClustObj_def]
  have hpart : ∀ ℓ : L, G ℓ = Finset.univ.filter fun k ↦ assignOfPartition hG k = ℓ := by
    intro ℓ
    ext k
    simp [mem_iff_assignOfPartition_eq hG]
  simp_rw [hpart]
  exact Finset.sum_fiberwise Finset.univ (assignOfPartition hG)
    (fun k ↦ lpDist p (P.observed k) (x k))

end CentroidAndOptClust

/-! ### Point and cluster instability measures -/

section Instability

/-- Worst-case $\ell^p$ distance from an observed decision `xhat` to the optimal solution set
`dm.optSet c`. -/
noncomputable def pointInstability {m n : Type*} [Fintype n] (dm : DecisionProblem m n)
    (p : ℝ≥0∞) (xhat c : n → ℝ) : ℝ :=
  sSup ((fun x ↦ lpDist p xhat x) '' dm.optSet c)

lemma pointInstability_def {m n : Type*} [Fintype n] (dm : DecisionProblem m n)
    (p : ℝ≥0∞) (xhat c : n → ℝ) :
    pointInstability dm p xhat c = sSup ((fun x ↦ lpDist p xhat x) '' dm.optSet c) := rfl

/-- Boundedness of the $\ell^p$ distance image over `dm.optSet c` for any well-posed decision
problem. -/
theorem bddAbove_lpDist_image_optSet {m n : Type*} [Fintype n] {dm : DecisionProblem m n}
    (h : dm.IsWellPosed) (p : ℝ≥0∞) (xhat c : n → ℝ) :
    BddAbove ((fun x ↦ lpDist p xhat x) '' dm.optSet c) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : n → ℝ)).mp h.isBounded
  have hcoord (x : n → ℝ) (hx : x ∈ dm.optSet c) (j : n) : |xhat j - x j| ≤ |xhat j| + R := by
    have hxf : x ∈ dm.feasibleSet := dm.optSet_subset_feasibleSet c hx
    have hxb := hR hxf
    rw [Metric.mem_closedBall, dist_zero_right] at hxb
    have hj : |x j| ≤ R := by
      calc
        |x j| = ‖x j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := norm_le_pi_norm x j
        _ ≤ R := hxb
    calc
      |xhat j - x j| ≤ |xhat j| + |x j| := abs_sub _ _
      _ ≤ |xhat j| + R := add_le_add_right hj _
  rcases p.trichotomy with rfl | rfl | hp
  · refine ⟨(Fintype.card n : ℝ), ?_⟩
    rintro _ ⟨x, _, rfl⟩
    dsimp only
    rw [lpDist_def, PiLp.dist_eq_card]
    exact_mod_cast Finset.card_le_univ _
  · refine ⟨∑ j : n, (|xhat j| + R), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    by_cases hn : Nonempty n
    · rw [lpDist_def, PiLp.dist_eq_iSup]
      refine ciSup_le fun j ↦ ?_
      rw [Real.dist_eq]
      calc
        |xhat j - x j| ≤ |xhat j| + R := hcoord x hx j
        _ ≤ ∑ i : n, (|xhat i| + R) :=
          Finset.single_le_sum (fun i _ ↦ (abs_nonneg (xhat i - x i)).trans (hcoord x hx i))
            (Finset.mem_univ j)
    · have hEmpty : IsEmpty n := not_nonempty_iff.mp hn
      have hsub : xhat = x := Subsingleton.elim _ _
      rw [hsub, lpDist_self]
      simp
  · refine ⟨(∑ j : n, (|xhat j| + R) ^ p.toReal) ^ (1 / p.toReal), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [lpDist_def, PiLp.dist_eq_sum hp]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
      (Finset.sum_le_sum fun j _ ↦ ?_) (one_div_nonneg.mpr hp.le)
    rw [Real.dist_eq]
    exact Real.rpow_le_rpow (abs_nonneg _) (hcoord x hx j) hp.le

/-- Any optimal solution `x ∈ dm.optSet c` has $\ell^p$ distance at most
`pointInstability dm p xhat c` when `dm` is well-posed. -/
theorem le_pointInstability_of_mem {m n : Type*} [Fintype n] {dm : DecisionProblem m n}
    (h : dm.IsWellPosed) (p : ℝ≥0∞) (xhat c : n → ℝ) {x : n → ℝ} (hx : x ∈ dm.optSet c) :
    lpDist p xhat x ≤ pointInstability dm p xhat c :=
  le_csSup (bddAbove_lpDist_image_optSet h p xhat c) ⟨x, hx, rfl⟩

/-- Characterization of `pointInstability dm p xhat c ≤ r` for finite-row well-posed problems. -/
theorem pointInstability_le_iff {m n : Type*} [Finite m] [Fintype n] {dm : DecisionProblem m n}
    (h : dm.IsWellPosed) (p : ℝ≥0∞) (xhat c : n → ℝ) {r : ℝ} :
    pointInstability dm p xhat c ≤ r ↔ ∀ x ∈ dm.optSet c, lpDist p xhat x ≤ r := by
  have hne : ((fun x ↦ lpDist p xhat x) '' dm.optSet c).Nonempty := by
    obtain ⟨x, hx⟩ := h.optSet_nonempty c
    exact ⟨lpDist p xhat x, x, hx, rfl⟩
  rw [pointInstability_def, csSup_le_iff (bddAbove_lpDist_image_optSet h p xhat c) hne]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Nonnegativity of `pointInstability`. -/
theorem pointInstability_nonneg {m n : Type*} [Fintype n] (dm : DecisionProblem m n)
    (p : ℝ≥0∞) (xhat c : n → ℝ) :
    0 ≤ pointInstability dm p xhat c := by
  rw [pointInstability_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact lpDist_nonneg p xhat x

/-- For `1 ≤ p` and any finite-row well-posed decision problem, `pointInstability dm p xhat c`
is attained at an extreme point of `dm.feasibleSet` lying in `dm.optSet c`. -/
theorem exists_extreme_point_attaining_pointInstability {m n : Type*} [Finite m] [Fintype n]
    {dm : DecisionProblem m n} (h : dm.IsWellPosed) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (xhat c : n → ℝ) :
    ∃ x ∈ dm.feasibleSet.extremePoints ℝ,
      x ∈ dm.optSet c ∧ lpDist p xhat x = pointInstability dm p xhat c := by
  have hoptne : (LinearProgramming.freeIneqOptSet dm.constraints dm.rhs c).Nonempty := by
    rw [← DecisionProblem.optSet_def]
    exact h.optSet_nonempty c
  have hbd : Bornology.IsBounded (LinearProgramming.freeIneqFeasibleSet dm.constraints dm.rhs) := by
    rw [← DecisionProblem.feasibleSet_def]
    exact h.isBounded
  have hconv : ConvexOn ℝ (LinearProgramming.freeIneqOptSet dm.constraints dm.rhs c)
      (fun x ↦ lpDist p xhat x) :=
    (convexOn_lpDist p xhat).subset (Set.subset_univ _) (by
      rw [← DecisionProblem.optSet_def]
      exact dm.convex_optSet c)
  obtain ⟨x, hxext, hxopt, hmax⟩ :=
    LinearProgramming.exists_isExtreme_and_isMaxOn_freeIneqOptSet_of_convexOn hoptne hbd hconv
  rw [← DecisionProblem.feasibleSet_def] at hxext
  rw [← DecisionProblem.optSet_def] at hxopt hmax
  refine ⟨x, hxext, hxopt, ?_⟩
  exact le_antisymm (le_pointInstability_of_mem h p xhat c hxopt)
    ((pointInstability_le_iff h p xhat c).mpr hmax)

/-- For any finite-row well-posed decision problem, `c ↦ pointInstability dm p xhat c` takes
only finitely many values. -/
theorem finite_range_pointInstability {m n : Type*} [Finite m] [Fintype n]
    {dm : DecisionProblem m n} (h : dm.IsWellPosed) (p : ℝ≥0∞) (xhat : n → ℝ) :
    (Set.range fun c ↦ pointInstability dm p xhat c).Finite := by
  have hpoly : Convex.IsPolytope dm.feasibleSet :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp h.isCompactPolyhedron).2
  have hfaces : {Q : Set (n → ℝ) | Convex.IsFace dm.feasibleSet Q}.Finite := hpoly.finite_faces
  have hopt_fin : (Set.range fun c ↦ dm.optSet c).Finite := by
    refine hfaces.subset ?_
    rintro _ ⟨c, rfl⟩
    dsimp only
    rw [DecisionProblem.optSet_def, DecisionProblem.feasibleSet_def]
    exact LinearProgramming.isFace_freeIneqOptSet dm.constraints dm.rhs c
  refine (hopt_fin.image fun Q ↦ sSup ((fun x ↦ lpDist p xhat x) '' Q)).subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨dm.optSet c, ⟨c, rfl⟩, rfl⟩

/-- Worst-case point instability across a finite cluster `G : Finset K`. -/
noncomputable def clusterInstability {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : Finset K) (c : n → ℝ) : ℝ :=
  sSup ((fun k ↦ pointInstability (P.dm k) p (P.observed k) c) '' (G : Set K))

lemma clusterInstability_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : Finset K) (c : n → ℝ) :
    clusterInstability P p G c =
      sSup ((fun k ↦ pointInstability (P.dm k) p (P.observed k) c) '' (G : Set K)) := rfl

/-- Nonnegativity of `clusterInstability`. -/
theorem clusterInstability_nonneg {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : Finset K) (c : n → ℝ) :
    0 ≤ clusterInstability P p G c := by
  rw [clusterInstability_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨k, _, rfl⟩
  exact pointInstability_nonneg (P.dm k) p (P.observed k) c

/-- The instability of an empty cluster is `0`. -/
@[simp]
theorem clusterInstability_empty {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (c : n → ℝ) :
    clusterInstability P p ∅ c = 0 := by
  simp [clusterInstability_def]

/-- Member bound for `clusterInstability`. -/
theorem le_clusterInstability_of_mem {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) {G : Finset K} (c : n → ℝ) {k : K}
    (hk : k ∈ G) :
    pointInstability (P.dm k) p (P.observed k) c ≤ clusterInstability P p G c := by
  rw [clusterInstability_def]
  have hbdd :
      BddAbove ((fun k ↦ pointInstability (P.dm k) p (P.observed k) c) '' (G : Set K)) :=
    (G.finite_toSet.image _).bddAbove
  exact le_csSup hbdd ⟨k, hk, rfl⟩

/-- Upper-bound characterization of `clusterInstability` for a nonempty cluster `G`. -/
theorem clusterInstability_le_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) {G : Finset K} (hG : G.Nonempty)
    (c : n → ℝ) {r : ℝ} :
    clusterInstability P p G c ≤ r ↔
      ∀ k ∈ G, pointInstability (P.dm k) p (P.observed k) c ≤ r := by
  rw [clusterInstability_def]
  have hbdd :
      BddAbove ((fun k ↦ pointInstability (P.dm k) p (P.observed k) c) '' (G : Set K)) :=
    (G.finite_toSet.image _).bddAbove
  obtain ⟨k₀, hk₀⟩ := hG
  have hne :
      ((fun k ↦ pointInstability (P.dm k) p (P.observed k) c) '' (G : Set K)).Nonempty :=
    ⟨_, k₀, hk₀, rfl⟩
  rw [csSup_le_iff hbdd hne]
  simp only [Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

private lemma clusterInstability_le_of_forall {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype n] (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : Finset K) (c : n → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ k ∈ G, pointInstability (P.dm k) p (P.observed k) c ≤ r) :
    clusterInstability P p G c ≤ r := by
  rcases G.eq_empty_or_nonempty with rfl | hG
  · simpa using hr
  · exact (clusterInstability_le_iff P p hG c).mpr h

/-- For a well-posed clustering problem with finite row sets, `c ↦ clusterInstability P p G c`
takes only finitely many values. -/
theorem finite_range_clusterInstability {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Finite (m k)] [Fintype n] {P : ClusteringProblem K L m n} (hP : P.IsWellPosed)
    (p : ℝ≥0∞) (G : Finset K) :
    (Set.range fun c ↦ clusterInstability P p G c).Finite := by
  let S : (k : G) → Set ℝ := fun k ↦
    Set.range fun c ↦ pointInstability (P.dm k.1) p (P.observed k.1) c
  have hpi : (Set.univ.pi S).Finite :=
    Set.Finite.pi fun k ↦ finite_range_pointInstability (hP.dm_isWellPosed k.1) p (P.observed k.1)
  refine (hpi.image fun f ↦ sSup (Set.range f)).subset ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨fun k ↦ pointInstability (P.dm k.1) p (P.observed k.1) c, fun k _ ↦ ⟨c, rfl⟩, ?_⟩
  dsimp only
  rw [clusterInstability_def]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h⟩⟩

end Instability

/-! ### Stability-driven clustering model `SC(K, L)` and KKT reformulation -/

section StabilityClustering

/-- Feasibility for the stability-driven clustering model `SC(K, L)`: `G` partitions `K` and
each cluster cost vector `c ℓ` lies on the $L^1$ unit sphere. -/
def IsSCFeasible {K L n : Type*} [Fintype n]
    (G : L → Finset K) (c : L → (n → ℝ)) : Prop :=
  IsClusterPartition G ∧ ∀ ℓ, c ℓ ∈ unitSphereL1 n

lemma isSCFeasible_def {K L n : Type*} [Fintype n]
    (G : L → Finset K) (c : L → (n → ℝ)) :
    IsSCFeasible G c = (IsClusterPartition G ∧ ∀ ℓ, c ℓ ∈ unitSphereL1 n) := rfl

@[simp, grind =]
lemma isSCFeasible_iff {K L n : Type*} [Fintype n]
    {G : L → Finset K} {c : L → (n → ℝ)} :
    IsSCFeasible G c ↔ IsClusterPartition G ∧ ∀ ℓ, c ℓ ∈ unitSphereL1 n := .rfl

/-- Partition projection from `IsSCFeasible`. -/
theorem IsSCFeasible.isClusterPartition {K L n : Type*} [Fintype n]
    {G : L → Finset K} {c : L → (n → ℝ)}
    (h : IsSCFeasible G c) : IsClusterPartition G := h.1

/-- Unit-$L^1$-sphere projection from `IsSCFeasible`. -/
theorem IsSCFeasible.mem_unitSphereL1 {K L n : Type*} [Fintype n]
    {G : L → Finset K} {c : L → (n → ℝ)}
    (h : IsSCFeasible G c) (ℓ : L) : c ℓ ∈ unitSphereL1 n := h.2 ℓ

/-- Objective function of `SC(K, L)`: worst-case cluster instability over all clusters. -/
noncomputable def scObj {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K)
    (c : L → (n → ℝ)) : ℝ :=
  sSup (Set.range fun ℓ ↦ clusterInstability P p (G ℓ) (c ℓ))

lemma scObj_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) (c : L → (n → ℝ)) :
    scObj P p G c = sSup (Set.range fun ℓ ↦ clusterInstability P p (G ℓ) (c ℓ)) := rfl

/-- Nonnegativity of `scObj`. -/
theorem scObj_nonneg {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) (c : L → (n → ℝ)) :
    0 ≤ scObj P p G c := by
  rw [scObj_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ℓ, rfl⟩
  exact clusterInstability_nonneg P p (G ℓ) (c ℓ)

/-- Cluster bound for `scObj`. -/
theorem le_scObj_of_mem {K L : Type*} {m : K → Type*} {n : Type*} [Finite L] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) (c : L → (n → ℝ)) (ℓ : L) :
    clusterInstability P p (G ℓ) (c ℓ) ≤ scObj P p G c := by
  rw [scObj_def]
  exact le_csSup (Set.finite_range _).bddAbove ⟨ℓ, rfl⟩

/-- Upper-bound characterization of `scObj`. -/
theorem scObj_le_iff {K L : Type*} {m : K → Type*} {n : Type*} [Finite L] [Nonempty L]
    [Fintype n] (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K)
    (c : L → (n → ℝ)) {r : ℝ} :
    scObj P p G c ≤ r ↔ ∀ ℓ, clusterInstability P p (G ℓ) (c ℓ) ≤ r := by
  rw [scObj_def, csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Pointwise `sup'` representation of `scObj` for a cluster partition. -/
theorem scObj_eq_sup'_point {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype K] [Nonempty K] [Finite L] [Nonempty L] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) {G : L → Finset K}
    (hG : IsClusterPartition G) (c : L → (n → ℝ)) :
    scObj P p G c =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ pointInstability (P.dm k) p (P.observed k) (c (assignOfPartition hG k))) := by
  set M : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ pointInstability (P.dm k) p (P.observed k) (c (assignOfPartition hG k)))
  refine le_antisymm ?_ ?_
  · rw [scObj_le_iff]
    intro ℓ
    obtain ⟨k₀⟩ := ‹Nonempty K›
    have hM0 : 0 ≤ M := (pointInstability_nonneg (P.dm k₀) p (P.observed k₀)
      (c (assignOfPartition hG k₀))).trans
      (Finset.le_sup' (fun k ↦ pointInstability (P.dm k) p (P.observed k)
        (c (assignOfPartition hG k))) (Finset.mem_univ k₀))
    refine clusterInstability_le_of_forall P p (G ℓ) (c ℓ) hM0 fun k hk ↦ ?_
    have hassign : assignOfPartition hG k = ℓ := (mem_iff_assignOfPartition_eq hG).mp hk
    rw [← hassign]
    exact Finset.le_sup' (fun k ↦ pointInstability (P.dm k) p (P.observed k)
      (c (assignOfPartition hG k))) (Finset.mem_univ k)
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hk : k ∈ G (assignOfPartition hG k) := assignOfPartition_spec hG k
    exact (le_clusterInstability_of_mem P p (c (assignOfPartition hG k)) hk).trans
      (le_scObj_of_mem P p G c (assignOfPartition hG k))

/-- Optimal objective value of `SC(K, L)`. -/
noncomputable def scOptVal {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) : ℝ :=
  sInf {v | ∃ G c, IsSCFeasible G c ∧ scObj P p G c = v}

lemma scOptVal_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) :
    scOptVal P p = sInf {v | ∃ G c, IsSCFeasible G c ∧ scObj P p G c = v} := rfl

/-- Nonnegativity of `scOptVal`. -/
theorem scOptVal_nonneg {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) :
    0 ≤ scOptVal P p := by
  rw [scOptVal_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨G, c, _, rfl⟩
  exact scObj_nonneg P p G c

/-- Optimality predicate for `SC(K, L)`. -/
def IsOptimalSC {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K)
    (c : L → (n → ℝ)) : Prop :=
  IsSCFeasible G c ∧ ∀ G' c', IsSCFeasible G' c' → scObj P p G c ≤ scObj P p G' c'

lemma isOptimalSC_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) (c : L → (n → ℝ)) :
    IsOptimalSC P p G c =
      (IsSCFeasible G c ∧ ∀ G' c', IsSCFeasible G' c' → scObj P p G c ≤ scObj P p G' c') := rfl

@[simp, grind =]
lemma isOptimalSC_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)} :
    IsOptimalSC P p G c ↔
      IsSCFeasible G c ∧ ∀ G' c', IsSCFeasible G' c' → scObj P p G c ≤ scObj P p G' c' := .rfl

/-- Feasibility projection from `IsOptimalSC`. -/
theorem IsOptimalSC.isSCFeasible {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)}
    (h : IsOptimalSC P p G c) : IsSCFeasible G c := h.1

/-- Objective-optimality projection from `IsOptimalSC`. -/
theorem IsOptimalSC.le_scObj {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)}
    (h : IsOptimalSC P p G c) {G' : L → Finset K} {c' : L → (n → ℝ)}
    (h' : IsSCFeasible G' c') : scObj P p G c ≤ scObj P p G' c' := h.2 G' c' h'

/-- Finiteness of the feasible objective image of `SC(K, L)` for a finite well-posed problem. -/
theorem finite_scObj_image {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Finite L] [∀ k, Finite (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) :
    {v : ℝ | ∃ G c, IsSCFeasible G c ∧ scObj P p G c = v}.Finite := by
  have hpart : {G : L → Finset K | IsClusterPartition G}.Finite := finite_isClusterPartition
  have hfor : ∀ G : L → Finset K, (Set.range fun c : L → (n → ℝ) ↦ scObj P p G c).Finite := by
    intro G
    let S : L → Set ℝ := fun ℓ ↦ Set.range fun c₀ ↦ clusterInstability P p (G ℓ) c₀
    have hpi : (Set.univ.pi S).Finite :=
      Set.Finite.pi fun ℓ ↦ finite_range_clusterInstability hP p (G ℓ)
    refine (hpi.image fun f ↦ sSup (Set.range f)).subset ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨fun ℓ ↦ clusterInstability P p (G ℓ) (c ℓ), fun ℓ _ ↦ ⟨c ℓ, rfl⟩, rfl⟩
  refine (hpart.biUnion fun G _ ↦ hfor G).subset ?_
  rintro _ ⟨G, c, hfeas, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨G, hfeas.isClusterPartition, ⟨c, rfl⟩⟩

/-- Existence of an optimal solution to `SC(K, L)` for finite well-posed problems with
nonempty cluster and ambient spaces. -/
theorem exists_isOptimalSC {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Finite L] [Nonempty L] [∀ k, Finite (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) :
    ∃ G c, IsOptimalSC P p G c := by
  let S : Set ℝ := {v | ∃ G c, IsSCFeasible G c ∧ scObj P p G c = v}
  have hfin : S.Finite := finite_scObj_image hP p
  obtain ⟨G₀, hG₀⟩ := exists_isClusterPartition (K := K) (L := L)
  obtain ⟨c₀, hc₀⟩ := nonempty_unitSphereL1 n
  have hne : S.Nonempty := ⟨scObj P p G₀ (fun _ ↦ c₀), G₀, fun _ ↦ c₀,
    isSCFeasible_iff.mpr ⟨hG₀, fun _ ↦ hc₀⟩, rfl⟩
  obtain ⟨v, ⟨G, c, hfeas, rfl⟩, hvmin⟩ := Set.exists_min_image S id hfin hne
  exact ⟨G, c, hfeas, fun G' c' hfeas' ↦ hvmin (scObj P p G' c') ⟨G', c', hfeas', rfl⟩⟩

/-- Characterization of `IsOptimalSC` via feasibility and attaining `scOptVal`. -/
theorem isOptimalSC_iff_scObj_eq_scOptVal {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)} :
    IsOptimalSC P p G c ↔ IsSCFeasible G c ∧ scObj P p G c = scOptVal P p := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hfeas, heq⟩ ↦ ⟨hfeas, fun G' c' hfeas' ↦ ?_⟩⟩
  · have hleast : IsLeast {v | ∃ G' c', IsSCFeasible G' c' ∧ scObj P p G' c' = v}
        (scObj P p G c) :=
      ⟨⟨G, c, h.1, rfl⟩, by rintro _ ⟨G', c', h', rfl⟩; exact h.2 G' c' h'⟩
    exact hleast.csInf_eq.symm
  · rw [heq, scOptVal_def]
    refine csInf_le ⟨0, ?_⟩ ⟨G', c', hfeas', rfl⟩
    rintro _ ⟨G'', c'', _, rfl⟩
    exact scObj_nonneg P p G'' c''

/-- Existence of a unit-$L^1$ cost vector minimizing `clusterInstability P p (G ℓ) ·` for each
cluster `ℓ` simultaneously. -/
theorem exists_isOptimal_clusterCost {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Finite (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) (G : L → Finset K) :
    ∃ c : L → (n → ℝ), (∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
      ∀ ℓ c', c' ∈ unitSphereL1 n →
        clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c' := by
  have hℓ : ∀ ℓ : L, ∃ cℓ ∈ unitSphereL1 n, ∀ c' ∈ unitSphereL1 n,
      clusterInstability P p (G ℓ) cℓ ≤ clusterInstability P p (G ℓ) c' := by
    intro ℓ
    let Sℓ : Set ℝ := {v | ∃ c' ∈ unitSphereL1 n, clusterInstability P p (G ℓ) c' = v}
    have hfin : Sℓ.Finite := (finite_range_clusterInstability hP p (G ℓ)).subset
      (by rintro _ ⟨c', _, rfl⟩; exact ⟨c', rfl⟩)
    obtain ⟨c₀, hc₀⟩ := nonempty_unitSphereL1 n
    have hne : Sℓ.Nonempty := ⟨clusterInstability P p (G ℓ) c₀, c₀, hc₀, rfl⟩
    obtain ⟨v, ⟨cℓ, hcℓ, rfl⟩, hvmin⟩ := Set.exists_min_image Sℓ id hfin hne
    exact ⟨cℓ, hcℓ, fun c' hc' ↦ hvmin _ ⟨c', hc', rfl⟩⟩
  choose c hc_sphere hc_min using hℓ
  exact ⟨c, hc_sphere, hc_min⟩

/-- KKT feasibility predicate encoding the constraints of the KKT reformulation
(Eq. (4)) of `SC(K, L)`. -/
def IsSCKKTFeasible {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] (P : ClusteringProblem K L m n) (G : L → Finset K)
    (c : L → (n → ℝ)) (x : K → (n → ℝ)) (y : (k : K) → (m k → ℝ)) : Prop :=
  IsClusterPartition G ∧
    (∀ ℓ, ∀ k ∈ G ℓ, (P.dm k).constraintsᵀ *ᵥ y k = c ℓ) ∧
    (∀ k i, 0 ≤ y k i) ∧
    (∀ k i, (P.dm k).rhs i ≤ ((P.dm k).constraints *ᵥ x k) i) ∧
    (∀ ℓ, ∀ k ∈ G ℓ, c ℓ ⬝ᵥ x k = (P.dm k).rhs ⬝ᵥ y k) ∧
    (∀ ℓ, c ℓ ∈ unitSphereL1 n)

lemma isSCKKTFeasible_def {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] (P : ClusteringProblem K L m n) (G : L → Finset K)
    (c : L → (n → ℝ)) (x : K → (n → ℝ)) (y : (k : K) → (m k → ℝ)) :
    IsSCKKTFeasible P G c x y =
      (IsClusterPartition G ∧
        (∀ ℓ, ∀ k ∈ G ℓ, (P.dm k).constraintsᵀ *ᵥ y k = c ℓ) ∧
        (∀ k i, 0 ≤ y k i) ∧
        (∀ k i, (P.dm k).rhs i ≤ ((P.dm k).constraints *ᵥ x k) i) ∧
        (∀ ℓ, ∀ k ∈ G ℓ, c ℓ ⬝ᵥ x k = (P.dm k).rhs ⬝ᵥ y k) ∧
        (∀ ℓ, c ℓ ∈ unitSphereL1 n)) := rfl

/-- Characterization of KKT feasibility via `IsSCFeasible`, primal optimal sets `dm.optSet`, and
dual optimality `dm.IsDualOptimal`. -/
theorem isSCKKTFeasible_iff {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] {P : ClusteringProblem K L m n} {G : L → Finset K}
    {c : L → (n → ℝ)} {x : K → (n → ℝ)} {y : (k : K) → (m k → ℝ)} :
    IsSCKKTFeasible P G c x y ↔
      IsSCFeasible G c ∧
        ∀ ℓ, ∀ k ∈ G ℓ, x k ∈ (P.dm k).optSet (c ℓ) ∧ (P.dm k).IsDualOptimal (c ℓ) (y k) := by
  refine ⟨fun h ↦ ?_, fun ⟨hfeas, hopt⟩ ↦ ?_⟩
  · obtain ⟨hpart, hdual_eq, hy0, hprimal, hgap, hsphere⟩ := h
    refine ⟨isSCFeasible_iff.mpr ⟨hpart, hsphere⟩, fun ℓ k hk ↦ ?_⟩
    have hpf : (P.dm k).IsFeasible (x k) := DecisionProblem.isFeasible_iff.mpr (hprimal k)
    have hdf : (P.dm k).IsDualFeasible (c ℓ) (y k) :=
      DecisionProblem.isDualFeasible_iff.mpr ⟨hdual_eq ℓ k hk, hy0 k⟩
    refine ⟨DecisionProblem.mem_optSet_iff.mpr
      (DecisionProblem.isOptimal_iff_exists_dualFeasible.mpr ⟨hpf, y k, hdf, hgap ℓ k hk⟩),
      DecisionProblem.isDualOptimal_iff_exists_isFeasible.mpr ⟨hdf, x k, hpf, hgap ℓ k hk⟩⟩
  · have hpart := hfeas.isClusterPartition
    refine ⟨hpart, fun ℓ k hk ↦ (hopt ℓ k hk).2.isDualFeasible.transpose_mulVec_eq,
      fun k i ↦ ?_, fun k i ↦ ?_, fun ℓ k hk ↦ ?_, hfeas.mem_unitSphereL1⟩
    · have hkmem := assignOfPartition_spec hpart k
      exact (hopt _ k hkmem).2.isDualFeasible.nonneg i
    · have hkmem := assignOfPartition_spec hpart k
      exact (DecisionProblem.mem_optSet_iff.mp (hopt _ k hkmem).1).isFeasible.le_mulVec i
    · obtain ⟨hx, hy⟩ := hopt ℓ k hk
      have hxopt := DecisionProblem.mem_optSet_iff.mp hx
      obtain ⟨_, y', hy', hEq⟩ := DecisionProblem.isOptimal_iff_exists_dualFeasible.mp hxopt
      exact le_antisymm (hEq ▸ hy.dotProduct_le hy')
        (DecisionProblem.weak_duality hxopt.isFeasible hy.isDualFeasible)

/-- Objective of the KKT reformulation (Eq. (4)) for fixed `(G, x)`: worst-case
$\ell^p$ distance over clusters and decision makers. -/
noncomputable def scKKTObj {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (p : ℝ≥0∞) (P : ClusteringProblem K L m n) (G : L → Finset K)
    (x : K → (n → ℝ)) : ℝ :=
  sSup (Set.range fun ℓ ↦ sSup ((fun k ↦ lpDist p (P.observed k) (x k)) '' (G ℓ : Set K)))

lemma scKKTObj_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (p : ℝ≥0∞) (P : ClusteringProblem K L m n) (G : L → Finset K) (x : K → (n → ℝ)) :
    scKKTObj p P G x =
      sSup (Set.range fun ℓ ↦ sSup ((fun k ↦ lpDist p (P.observed k) (x k)) '' (G ℓ : Set K))) :=
  rfl

/-- Nonnegativity of `scKKTObj`. -/
theorem scKKTObj_nonneg {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (p : ℝ≥0∞) (P : ClusteringProblem K L m n) (G : L → Finset K) (x : K → (n → ℝ)) :
    0 ≤ scKKTObj p P G x := by
  rw [scKKTObj_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ℓ, rfl⟩
  refine Real.sSup_nonneg ?_
  rintro _ ⟨k, _, rfl⟩
  exact lpDist_nonneg p _ _

/-- Worst-case KKT objective over `(x, y)` feasible for `(G, c)` (the minimax KKT reformulation
of Eq. (4)). -/
noncomputable def scKKTWorstObj {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] (P : ClusteringProblem K L m n) (p : ℝ≥0∞)
    (G : L → Finset K) (c : L → (n → ℝ)) : ℝ :=
  sSup {v | ∃ x y, IsSCKKTFeasible P G c x y ∧ scKKTObj p P G x = v}

lemma scKKTWorstObj_def {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] (P : ClusteringProblem K L m n) (p : ℝ≥0∞)
    (G : L → Finset K) (c : L → (n → ℝ)) :
    scKKTWorstObj P p G c =
      sSup {v | ∃ x y, IsSCKKTFeasible P G c x y ∧ scKKTObj p P G x = v} := rfl

/-- Exact minimax equivalence between the KKT worst-case objective `scKKTWorstObj` and
`scObj` (Eq. (3)) for well-posed problems and feasible `(G, c)`. -/
theorem scKKTWorstObj_eq_scObj {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite L] [∀ k, Fintype (m k)] [Fintype n] {P : ClusteringProblem K L m n}
    (hP : P.IsWellPosed) (p : ℝ≥0∞) {G : L → Finset K} {c : L → (n → ℝ)}
    (hfeas : IsSCFeasible G c) :
    scKKTWorstObj P p G c = scObj P p G c := by
  have hex_k : ∀ k : K, ∃ xk yk,
      xk ∈ (P.dm k).optSet (c (assignOfPartition hfeas.isClusterPartition k)) ∧
      (P.dm k).IsDualOptimal (c (assignOfPartition hfeas.isClusterPartition k)) yk := by
    intro k
    let ℓ := assignOfPartition hfeas.isClusterPartition k
    obtain ⟨xk, hxk⟩ := (hP.dm_isWellPosed k).optSet_nonempty (c ℓ)
    obtain ⟨yk, hyk, _⟩ :=
      LinearProgramming.exists_isFreeIneqDualOptimal_of_isFreeIneqPrimalOptimal
        (DecisionProblem.mem_optSet_iff.mp hxk)
    exact ⟨xk, yk, hxk, hyk⟩
  choose x₀ y₀ hx₀ hy₀ using hex_k
  have hkkt₀ : IsSCKKTFeasible P G c x₀ y₀ := by
    rw [isSCKKTFeasible_iff]
    refine ⟨hfeas, fun ℓ k hk ↦ ?_⟩
    have hassign : assignOfPartition hfeas.isClusterPartition k = ℓ :=
      (mem_iff_assignOfPartition_eq hfeas.isClusterPartition).mp hk
    rw [← hassign]
    exact ⟨hx₀ k, hy₀ k⟩
  let S : Set ℝ := {v | ∃ x y, IsSCKKTFeasible P G c x y ∧ scKKTObj p P G x = v}
  have hSne : S.Nonempty := ⟨scKKTObj p P G x₀, x₀, y₀, hkkt₀, rfl⟩
  have hupper : ∀ v ∈ S, v ≤ scObj P p G c := by
    rintro _ ⟨x, y, hkkt, rfl⟩
    have hopt := (isSCKKTFeasible_iff.mp hkkt).2
    rw [scKKTObj_def]
    refine Real.sSup_le ?_ (scObj_nonneg P p G c)
    rintro _ ⟨ℓ, rfl⟩
    refine Real.sSup_le ?_ (scObj_nonneg P p G c)
    rintro _ ⟨k, hk, rfl⟩
    exact (le_pointInstability_of_mem (hP.dm_isWellPosed k) p (P.observed k) (c ℓ)
      (hopt ℓ k hk).1).trans ((le_clusterInstability_of_mem P p (c ℓ) hk).trans
        (le_scObj_of_mem P p G c ℓ))
  have hSbdd : BddAbove S := ⟨scObj P p G c, hupper⟩
  refine le_antisymm ?_ ?_
  · rw [scKKTWorstObj_def]
    exact csSup_le hSne hupper
  · have hworst_nn : 0 ≤ scKKTWorstObj P p G c := by
      rw [scKKTWorstObj_def]
      refine Real.sSup_nonneg ?_
      rintro _ ⟨x, _, _, rfl⟩
      exact scKKTObj_nonneg p P G x
    rw [scObj_def]
    refine Real.sSup_le ?_ hworst_nn
    rintro _ ⟨ℓ₀, rfl⟩
    refine clusterInstability_le_of_forall P p (G ℓ₀) (c ℓ₀) hworst_nn fun k₀ hk₀ ↦ ?_
    rw [pointInstability_le_iff (hP.dm_isWellPosed k₀) p (P.observed k₀) (c ℓ₀)]
    intro xk₀ hxk₀
    classical
    let x : K → (n → ℝ) := fun k ↦ if k = k₀ then xk₀ else x₀ k
    obtain ⟨yk₀, hyk₀, _⟩ :=
      LinearProgramming.exists_isFreeIneqDualOptimal_of_isFreeIneqPrimalOptimal
        (DecisionProblem.mem_optSet_iff.mp hxk₀)
    let y : (k : K) → (m k → ℝ) := fun k ↦ if h : k = k₀ then h ▸ yk₀ else y₀ k
    have hkkt : IsSCKKTFeasible P G c x y := by
      rw [isSCKKTFeasible_iff]
      refine ⟨hfeas, fun ℓ k hk ↦ ?_⟩
      by_cases hkk₀ : k = k₀
      · subst hkk₀
        have hℓeq : ℓ = ℓ₀ :=
          ((mem_iff_assignOfPartition_eq hfeas.isClusterPartition).mp hk).symm.trans
            ((mem_iff_assignOfPartition_eq hfeas.isClusterPartition).mp hk₀)
        subst hℓeq
        simp only [x, y, ↓reduceDIte, ↓reduceIte]
        exact ⟨hxk₀, hyk₀⟩
      · have hassign : assignOfPartition hfeas.isClusterPartition k = ℓ :=
          (mem_iff_assignOfPartition_eq hfeas.isClusterPartition).mp hk
        simp only [x, y, hkk₀, ↓reduceDIte, ↓reduceIte, ← hassign]
        exact ⟨hx₀ k, hy₀ k⟩
    have hmem : scKKTObj p P G x ∈ S := ⟨x, y, hkkt, rfl⟩
    have hle1 : lpDist p (P.observed k₀) xk₀ ≤
        sSup ((fun k ↦ lpDist p (P.observed k) (x k)) '' (G ℓ₀ : Set K)) := by
      have hbddG : BddAbove ((fun k ↦ lpDist p (P.observed k) (x k)) '' (G ℓ₀ : Set K)) :=
        ((G ℓ₀).finite_toSet.image _).bddAbove
      refine le_csSup hbddG ⟨k₀, hk₀, ?_⟩
      simp [x]
    have hle2 : sSup ((fun k ↦ lpDist p (P.observed k) (x k)) '' (G ℓ₀ : Set K)) ≤
        scKKTObj p P G x := by
      rw [scKKTObj_def]
      exact le_csSup (Set.finite_range _).bddAbove ⟨ℓ₀, rfl⟩
    exact (hle1.trans hle2).trans (le_csSup hSbdd hmem)

/-- Literal single-minimization KKT value obtained by minimizing `scKKTObj` jointly over
`(G, c, x, y)` satisfying `IsSCKKTFeasible` (without taking the inner worst case over `(x, y)`). -/
noncomputable def scLiteralKKTOptVal {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] (P : ClusteringProblem K L m n) (p : ℝ≥0∞) : ℝ :=
  sInf {v | ∃ G c x y, IsSCKKTFeasible P G c x y ∧ scKKTObj p P G x = v}

lemma scLiteralKKTOptVal_def {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] (P : ClusteringProblem K L m n) (p : ℝ≥0∞) :
    scLiteralKKTOptVal P p =
      sInf {v | ∃ G c x y, IsSCKKTFeasible P G c x y ∧ scKKTObj p P G x = v} := rfl

end StabilityClustering

/-! ### Illustrative three-decision-maker example -/

section Example1

/-- Constraint matrix for the 2D box `[0, b₁] × [0, b₂]` written in `A x ≥ b` form. -/
def boxRowsFin2 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => -1
    | 2, 1 => 0
    | 3, 0 => 0
    | 3, 1 => -1

/-- Box decision problem `minimize cᵀ x` subject to `0 ≤ x₀ ≤ b₁`, `0 ≤ x₁ ≤ b₂`. -/
def boxDM (b₁ b₂ : ℝ) : DecisionProblem (Fin 4) (Fin 2) :=
  ⟨boxRowsFin2, ![0, 0, -b₁, -b₂]⟩

private lemma isFeasible_boxDM_iff {b₁ b₂ : ℝ} {x : Fin 2 → ℝ} :
    (boxDM b₁ b₂).IsFeasible x ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ b₁ ∧ x 1 ≤ b₂ := by
  rw [DecisionProblem.isFeasible_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  norm_num [boxDM, boxRowsFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_feasibleSet_boxDM_iff {b₁ b₂ : ℝ} {x : Fin 2 → ℝ} :
    x ∈ (boxDM b₁ b₂).feasibleSet ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ b₁ ∧ x 1 ≤ b₂ := by
  rw [DecisionProblem.mem_feasibleSet_iff, isFeasible_boxDM_iff]

private lemma boxDM_isWellPosed {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (boxDM b₁ b₂).IsWellPosed := by
  rw [DecisionProblem.isWellPosed_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ))]
    refine ⟨max b₁ b₂, fun x hx ↦ ?_⟩
    obtain ⟨h0, h1, h0b, h1b⟩ := mem_feasibleSet_boxDM_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (le_trans hb₁.le (le_max_left _ _))]
    intro j
    fin_cases j <;> dsimp
    · rw [abs_of_nonneg h0]; exact h0b.trans (le_max_left _ _)
    · rw [abs_of_nonneg h1]; exact h1b.trans (le_max_right _ _)
  · rw [Optimization.LatticeFree.isIrredundantHalfspaceRep_iff]
    refine ⟨fun i h0 ↦ ?_, ⟨![b₁ / 2, b₂ / 2], fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · fin_cases i
      · have := congrFun h0 0; norm_num [boxDM, boxRowsFin2] at this
      · have := congrFun h0 1; norm_num [boxDM, boxRowsFin2] at this
      · have := congrFun h0 0; norm_num [boxDM, boxRowsFin2] at this
      · have := congrFun h0 1; norm_num [boxDM, boxRowsFin2] at this
    · fin_cases i <;>
        (norm_num [boxDM, boxRowsFin2, dotProduct, Fin.sum_univ_two]; linarith)
    · fin_cases i
      · refine ⟨![0, b₂ / 2], by norm_num [boxDM, boxRowsFin2, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩
        fin_cases j <;>
          first
          | exact absurd rfl hj
          | (norm_num [boxDM, boxRowsFin2, dotProduct, Fin.sum_univ_two]; linarith)
      · refine ⟨![b₁ / 2, 0], by norm_num [boxDM, boxRowsFin2, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩
        fin_cases j <;>
          first
          | exact absurd rfl hj
          | (norm_num [boxDM, boxRowsFin2, dotProduct, Fin.sum_univ_two]; linarith)
      · refine ⟨![b₁, b₂ / 2], by norm_num [boxDM, boxRowsFin2, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩
        fin_cases j <;>
          first
          | exact absurd rfl hj
          | (norm_num [boxDM, boxRowsFin2, dotProduct, Fin.sum_univ_two]; linarith)
      · refine ⟨![b₁ / 2, b₂], by norm_num [boxDM, boxRowsFin2, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩
        fin_cases j <;>
          first
          | exact absurd rfl hj
          | (norm_num [boxDM, boxRowsFin2, dotProduct, Fin.sum_univ_two]; linarith)
  · intro i
    rw [norm_toLp_one_eq_sum_abs]
    fin_cases i <;> norm_num [boxDM, boxRowsFin2, Fin.sum_univ_two]

/-- Illustrative three-decision-maker clustering problem in `ℝ²` (Example 1).
Decision makers `0, 1` share `[0, 3/2] × [0, 1]`, decision maker `2` has `[0, 5/2] × [0, 5/2]`,
and the observed decisions are `(6/5, 1)`, `(3/2, 3/5)`, and `(5/2, 3/10)`. -/
noncomputable def example1Problem : ClusteringProblem (Fin 3) (Fin 2) (fun _ ↦ Fin 4) (Fin 2) :=
  ⟨![boxDM (3 / 2) 1, boxDM (3 / 2) 1, boxDM (5 / 2) (5 / 2)],
   ![ ![6 / 5, 1], ![3 / 2, 3 / 5], ![5 / 2, 3 / 10] ]⟩

/-- Well-posedness of `example1Problem`. -/
theorem example1Problem_isWellPosed : example1Problem.IsWellPosed := fun k ↦ by
  fin_cases k <;> exact boxDM_isWellPosed (by norm_num) (by norm_num)

/-- Euclidean-distance clustering partition `{{0, 1}, {2}}` in `example1Problem`. -/
def example1KMeansPart : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]

/-- Preference-based clustering partition `{{1, 2}, {0}}` in `example1Problem`. -/
def example1PrefPart : Fin 2 → Finset (Fin 3) := ![{1, 2}, {0}]

/-- `example1KMeansPart` is a cluster partition of `Fin 3`. -/
theorem example1KMeansPart_isClusterPartition : IsClusterPartition example1KMeansPart := by
  rw [isClusterPartition_iff]
  intro k
  fin_cases k <;> [refine ⟨0, by simp [example1KMeansPart], fun ℓ hℓ ↦ ?_⟩;
    refine ⟨0, by simp [example1KMeansPart], fun ℓ hℓ ↦ ?_⟩;
    refine ⟨1, by simp [example1KMeansPart], fun ℓ hℓ ↦ ?_⟩] <;>
    fin_cases ℓ <;> simp_all [example1KMeansPart]

/-- `example1PrefPart` is a cluster partition of `Fin 3`. -/
theorem example1PrefPart_isClusterPartition : IsClusterPartition example1PrefPart := by
  rw [isClusterPartition_iff]
  intro k
  fin_cases k <;> [refine ⟨1, by simp [example1PrefPart], fun ℓ hℓ ↦ ?_⟩;
    refine ⟨0, by simp [example1PrefPart], fun ℓ hℓ ↦ ?_⟩;
    refine ⟨0, by simp [example1PrefPart], fun ℓ hℓ ↦ ?_⟩] <;>
    fin_cases ℓ <;> simp_all [example1PrefPart]

private lemma example1_pairwise_dist_01 :
    lpDist 2 (example1Problem.observed 0) (example1Problem.observed 1) = 1 / 2 := by
  rw [lpDist_two_eq, Fin.sum_univ_two]
  have hsq : (example1Problem.observed 0 0 - example1Problem.observed 1 0) ^ 2 +
      (example1Problem.observed 0 1 - example1Problem.observed 1 1) ^ 2 = (1 / 2) ^ 2 := by
    norm_num [example1Problem]
  rw [hsq, Real.sqrt_sq (by norm_num)]

private lemma example1_pairwise_dist_12 :
    lpDist 2 (example1Problem.observed 1) (example1Problem.observed 2) = √(109 / 100) := by
  rw [lpDist_two_eq, Fin.sum_univ_two]
  norm_num [example1Problem]

private lemma example1_pairwise_dist_02 :
    lpDist 2 (example1Problem.observed 0) (example1Problem.observed 2) = √(218 / 100) := by
  rw [lpDist_two_eq, Fin.sum_univ_two]
  norm_num [example1Problem]

private lemma example1_kmeans_val :
    empiricalCentroidObj 2 example1KMeansPart example1Problem.observed = 1 / 2 := by
  rw [empiricalCentroidObj_def, centroidClusteringObj_def, Fin.sum_univ_two]
  have h0 : (example1KMeansPart 0 : Finset (Fin 3)) = {0, 1} := rfl
  have h1 : (example1KMeansPart 1 : Finset (Fin 3)) = {2} := rfl
  have hcen0 : clusterCentroid ({0, 1} : Finset (Fin 3)) example1Problem.observed =
      ![27 / 20, 4 / 5] := by
    ext j
    fin_cases j <;> norm_num [clusterCentroid_apply, example1Problem,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  have hcen1 : clusterCentroid ({2} : Finset (Fin 3)) example1Problem.observed =
      example1Problem.observed 2 := by
    ext j; fin_cases j <;> simp [clusterCentroid_apply]
  have hd0 : lpDist 2 (example1Problem.observed 0) ![27 / 20, 4 / 5] = 1 / 4 := by
    rw [lpDist_two_eq, Fin.sum_univ_two]
    have hsq : (example1Problem.observed 0 0 - (![27 / 20, 4 / 5] : Fin 2 → ℝ) 0) ^ 2 +
        (example1Problem.observed 0 1 - (![27 / 20, 4 / 5] : Fin 2 → ℝ) 1) ^ 2 = (1 / 4) ^ 2 := by
      norm_num [example1Problem]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hd1 : lpDist 2 (example1Problem.observed 1) ![27 / 20, 4 / 5] = 1 / 4 := by
    rw [lpDist_two_eq, Fin.sum_univ_two]
    have hsq : (example1Problem.observed 1 0 - (![27 / 20, 4 / 5] : Fin 2 → ℝ) 0) ^ 2 +
        (example1Problem.observed 1 1 - (![27 / 20, 4 / 5] : Fin 2 → ℝ) 1) ^ 2 = (1 / 4) ^ 2 := by
      norm_num [example1Problem]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  rw [h0, h1, hcen0, hcen1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.sum_singleton, lpDist_self, hd0, hd1]
  norm_num

/-- In `example1Problem` with `p = 2`, `example1KMeansPart` strictly improves over
`example1PrefPart` and minimizes both `empiricalCentroidObj 2` and
`centroidClusteringObj (lpDist 2)` across all cluster partitions and representative points. -/
theorem example1_kmeans_partition_strict_min :
    empiricalCentroidObj 2 example1KMeansPart example1Problem.observed = 1 / 2 ∧
      empiricalCentroidObj 2 example1KMeansPart example1Problem.observed <
        empiricalCentroidObj 2 example1PrefPart example1Problem.observed ∧
      (∀ G : Fin 2 → Finset (Fin 3), IsClusterPartition G →
        empiricalCentroidObj 2 example1KMeansPart example1Problem.observed ≤
          empiricalCentroidObj 2 G example1Problem.observed) ∧
      (∀ (G : Fin 2 → Finset (Fin 3)) (x : Fin 2 → (Fin 2 → ℝ)),
        IsClusterPartition G →
        empiricalCentroidObj 2 example1KMeansPart example1Problem.observed ≤
          centroidClusteringObj (lpDist 2) G example1Problem.observed x) := by
  have hval := example1_kmeans_val
  have hpair_le : ∀ {G : Fin 2 → Finset (Fin 3)} {x : Fin 2 → (Fin 2 → ℝ)}
      {i j : Fin 3} {ℓ : Fin 2}, i ≠ j → i ∈ G ℓ → j ∈ G ℓ →
      lpDist 2 (example1Problem.observed i) (example1Problem.observed j) ≤
        centroidClusteringObj (lpDist 2) G example1Problem.observed x := by
    intro G x i j ℓ hij hi hj
    have htri : lpDist 2 (example1Problem.observed i) (example1Problem.observed j) ≤
        lpDist 2 (example1Problem.observed i) (x ℓ) +
          lpDist 2 (example1Problem.observed j) (x ℓ) :=
      (lpDist_triangle 2 _ (x ℓ) _).trans_eq (by rw [lpDist_comm 2 (x ℓ)])
    have hsum_pair :
        lpDist 2 (example1Problem.observed i) (x ℓ) +
          lpDist 2 (example1Problem.observed j) (x ℓ) ≤
          ∑ k ∈ G ℓ, lpDist 2 (example1Problem.observed k) (x ℓ) := by
      rw [← Finset.sum_pair (f := fun k ↦ lpDist 2 (example1Problem.observed k) (x ℓ)) hij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ lpDist_nonneg 2 _ _
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have hcluster_le :
        ∑ k ∈ G ℓ, lpDist 2 (example1Problem.observed k) (x ℓ) ≤
          centroidClusteringObj (lpDist 2) G example1Problem.observed x := by
      rw [centroidClusteringObj_def]
      exact Finset.single_le_sum
        (f := fun ℓ' ↦ ∑ k ∈ G ℓ', lpDist 2 (example1Problem.observed k) (x ℓ'))
        (fun ℓ' _ ↦ Finset.sum_nonneg fun _ _ ↦ lpDist_nonneg 2 _ _) (Finset.mem_univ ℓ)
    exact (htri.trans hsum_pair).trans hcluster_le
  have h12 : (1 / 2 : ℝ) < lpDist 2 (example1Problem.observed 1) (example1Problem.observed 2) := by
    rw [example1_pairwise_dist_12,
      show (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h02 : (1 / 2 : ℝ) < lpDist 2 (example1Problem.observed 0) (example1Problem.observed 2) := by
    rw [example1_pairwise_dist_02,
      show (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgen : ∀ (G : Fin 2 → Finset (Fin 3)) (x : Fin 2 → (Fin 2 → ℝ)),
      IsClusterPartition G →
      1 / 2 ≤ centroidClusteringObj (lpDist 2) G example1Problem.observed x := by
    intro G x hG
    obtain ⟨i, j, hij, ha⟩ := Fintype.exists_ne_map_eq_of_card_lt (assignOfPartition hG)
      (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3))
    have hi : i ∈ G (assignOfPartition hG i) := assignOfPartition_spec hG i
    have hj : j ∈ G (assignOfPartition hG i) := ha ▸ assignOfPartition_spec hG j
    have hbound := hpair_le (x := x) hij hi hj
    have hdist :
        (1 / 2 : ℝ) ≤ lpDist 2 (example1Problem.observed i) (example1Problem.observed j) := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · dsimp; rw [example1_pairwise_dist_01]
      · exact h02.le
      · dsimp; rw [lpDist_comm, example1_pairwise_dist_01]
      · exact absurd rfl hij
      · exact h12.le
      · rw [lpDist_comm]; exact h02.le
      · rw [lpDist_comm]; exact h12.le
      · exact absurd rfl hij
    exact hdist.trans hbound
  have hpref : empiricalCentroidObj 2 example1KMeansPart example1Problem.observed <
      empiricalCentroidObj 2 example1PrefPart example1Problem.observed := by
    rw [hval, empiricalCentroidObj_def]
    exact lt_of_lt_of_le h12
      (hpair_le (ℓ := 0) (by decide) (by simp [example1PrefPart]) (by simp [example1PrefPart]))
  refine ⟨hval, hpref, fun G hG ↦ ?_, fun G x hG ↦ ?_⟩
  · rw [hval, empiricalCentroidObj_def]; exact hgen G _ hG
  · rw [hval]; exact hgen G x hG

/-- In `example1Problem`, the preference-based partition `example1PrefPart` achieves zero
objective in the initial optimality-based clustering model under `c = ![![-1, 0], ![0, -1]]`. -/
theorem example1_optClust_zero_at_pref :
    IsOptClustFeasible example1Problem example1PrefPart
        (![![-1, 0], ![0, -1]]) example1Problem.observed ∧
      optClustObj 2 example1Problem example1PrefPart example1Problem.observed = 0 := by
  refine ⟨?_, by rw [optClustObj_def]; simp [lpDist_self]⟩
  rw [isOptClustFeasible_iff]
  refine ⟨example1PrefPart_isClusterPartition, fun ℓ ↦ ?_, fun ℓ k hk ↦ ?_⟩
  · rw [mem_unitSphereL1_iff, norm_toLp_one_eq_sum_abs, Fin.sum_univ_two]
    fin_cases ℓ <;> norm_num
  · rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
    fin_cases ℓ
    · have hk12 : k = 1 ∨ k = 2 := by simpa [example1PrefPart] using hk
      rcases hk12 with rfl | rfl
      · refine ⟨isFeasible_boxDM_iff.mpr (by norm_num [example1Problem]), fun x' hx' ↦ ?_⟩
        have hb := isFeasible_boxDM_iff.mp hx'
        norm_num [example1Problem, dotProduct, Fin.sum_univ_two] at hb ⊢; linarith [hb.2.2.1]
      · refine ⟨isFeasible_boxDM_iff.mpr (by norm_num [example1Problem]), fun x' hx' ↦ ?_⟩
        have hb := isFeasible_boxDM_iff.mp hx'
        norm_num [example1Problem, dotProduct, Fin.sum_univ_two] at hb ⊢; linarith [hb.2.2.1]
    · have hk0 : k = 0 := by simpa [example1PrefPart] using hk
      subst hk0
      refine ⟨isFeasible_boxDM_iff.mpr (by norm_num [example1Problem]), fun x' hx' ↦ ?_⟩
      have hb := isFeasible_boxDM_iff.mp hx'
      norm_num [example1Problem, dotProduct, Fin.sum_univ_two] at hb ⊢; linarith [hb.2.2.2]

/-- In `example1Problem`, no choice of unit-$L^1$ cluster cost vectors makes the observed
decisions simultaneously optimal for `example1KMeansPart`; hence `optClustObj` is strictly positive.
-/
theorem example1_optClust_kmeans_pos :
    ∀ (c : Fin 2 → (Fin 2 → ℝ)) (x : Fin 3 → (Fin 2 → ℝ)),
      IsOptClustFeasible example1Problem example1KMeansPart c x →
        0 < optClustObj 2 example1Problem example1KMeansPart x := by
  intro c x hfeas
  by_contra hle
  push Not at hle
  have hzero : optClustObj 2 example1Problem example1KMeansPart x = 0 :=
    le_antisymm hle (optClustObj_nonneg 2 example1Problem example1KMeansPart x)
  rw [optClustObj_eq_sum_univ 2 example1Problem example1KMeansPart_isClusterPartition x] at hzero
  have hterm : ∀ k : Fin 3, lpDist 2 (example1Problem.observed k) (x k) = 0 := fun k ↦
    le_antisymm (hzero ▸ Finset.single_le_sum (fun k' _ ↦ lpDist_nonneg 2
      (example1Problem.observed k') (x k')) (Finset.mem_univ k)) (lpDist_nonneg 2 _ _)
  have hx0 : x 0 = ![6 / 5, 1] := by
    simpa [example1Problem] using ((lpDist_eq_zero_iff 2).mp (hterm 0)).symm
  have hx1 : x 1 = ![3 / 2, 3 / 5] := by
    simpa [example1Problem] using ((lpDist_eq_zero_iff 2).mp (hterm 1)).symm
  have hopt0 := DecisionProblem.mem_optSet_iff.mp
    (hfeas.mem_optSet (by simp [example1KMeansPart] : (0 : Fin 3) ∈ example1KMeansPart 0))
  have hopt1 := DecisionProblem.mem_optSet_iff.mp
    (hfeas.mem_optSet (by simp [example1KMeansPart] : (1 : Fin 3) ∈ example1KMeansPart 0))
  have hle_a := hopt0.le_dotProduct (isFeasible_boxDM_iff.mpr (by norm_num) :
    (example1Problem.dm 0).IsFeasible ![3 / 2, 1])
  have hle_b := hopt0.le_dotProduct (isFeasible_boxDM_iff.mpr (by norm_num) :
    (example1Problem.dm 0).IsFeasible ![0, 1])
  have hle_c := hopt1.le_dotProduct (isFeasible_boxDM_iff.mpr (by norm_num) :
    (example1Problem.dm 1).IsFeasible ![3 / 2, 1])
  have hle_d := hopt1.le_dotProduct (isFeasible_boxDM_iff.mpr (by norm_num) :
    (example1Problem.dm 1).IsFeasible ![3 / 2, 0])
  rw [hx0] at hle_a hle_b
  rw [hx1] at hle_c hle_d
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hle_a hle_b hle_c hle_d
  have hc00 : c 0 0 = 0 := by linarith
  have hc01 : c 0 1 = 0 := by linarith
  exact ne_zero_of_mem_unitSphereL1 (hfeas.mem_unitSphereL1 0)
    (by ext j; fin_cases j <;> assumption)

/-- In `example1Problem`, `![0, 1]` is optimal for decision maker `0` under cost `![0, -1]` and
lies at distance `6 / 5` from `example1Problem.observed 0`, so `pointInstability ≥ 6 / 5`. -/
theorem example1_instability_dm0 :
    ![0, 1] ∈ (example1Problem.dm 0).optSet ![0, -1] ∧
      lpDist 2 (example1Problem.observed 0) ![0, 1] = 6 / 5 ∧
      6 / 5 ≤ pointInstability (example1Problem.dm 0) 2 (example1Problem.observed 0) ![0, -1] := by
  have hopt : ![0, 1] ∈ (example1Problem.dm 0).optSet ![0, -1] := by
    rw [DecisionProblem.mem_optSet_iff, DecisionProblem.isOptimal_iff]
    refine ⟨isFeasible_boxDM_iff.mpr (by norm_num), fun x' hx' ↦ ?_⟩
    have hb := isFeasible_boxDM_iff.mp hx'
    norm_num [example1Problem, dotProduct, Fin.sum_univ_two] at hb ⊢; linarith [hb.2.2.2]
  have hdist : lpDist 2 (example1Problem.observed 0) ![0, 1] = 6 / 5 := by
    rw [lpDist_two_eq, Fin.sum_univ_two]
    have hsq : (example1Problem.observed 0 0 - (![0, 1] : Fin 2 → ℝ) 0) ^ 2 +
        (example1Problem.observed 0 1 - (![0, 1] : Fin 2 → ℝ) 1) ^ 2 = (6 / 5) ^ 2 := by
      norm_num [example1Problem]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  refine ⟨hopt, hdist, ?_⟩
  rw [← hdist]
  exact le_pointInstability_of_mem (example1Problem_isWellPosed.dm_isWellPosed 0) 2 _ _ hopt

end Example1

/-! ### Two-stage heuristics `CI`, `IC`, and comparison with `SC` -/

section HeuristicsAndComparison

/-- Stage 1 optimality of the Cluster-then-Inverse (`CI`) heuristic: `G` is a cluster partition
minimizing the empirical centroid objective on `P.observed`. -/
def IsOptimalCIStage1 {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) : Prop :=
  IsClusterPartition G ∧
    ∀ G' : L → Finset K, IsClusterPartition G' →
      empiricalCentroidObj p G P.observed ≤ empiricalCentroidObj p G' P.observed

lemma isOptimalCIStage1_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) :
    IsOptimalCIStage1 P p G =
      (IsClusterPartition G ∧
        ∀ G' : L → Finset K, IsClusterPartition G' →
          empiricalCentroidObj p G P.observed ≤ empiricalCentroidObj p G' P.observed) := rfl

@[simp, grind =]
lemma isOptimalCIStage1_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} :
    IsOptimalCIStage1 P p G ↔
      IsClusterPartition G ∧
        ∀ G' : L → Finset K, IsClusterPartition G' →
          empiricalCentroidObj p G P.observed ≤ empiricalCentroidObj p G' P.observed := .rfl

/-- Partition projection from `IsOptimalCIStage1`. -/
theorem IsOptimalCIStage1.isClusterPartition {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K}
    (h : IsOptimalCIStage1 P p G) : IsClusterPartition G := h.1

/-- Stage 2 optimality of the Cluster-then-Inverse (`CI`) heuristic: for each cluster `ℓ`,
`c ℓ ∈ unitSphereL1 n` minimizes `clusterInstability P p (G ℓ) ·`. -/
def IsOptimalCIStage2 {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K)
    (c : L → (n → ℝ)) : Prop :=
  (∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
    ∀ ℓ c', c' ∈ unitSphereL1 n →
      clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c'

lemma isOptimalCIStage2_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) (c : L → (n → ℝ)) :
    IsOptimalCIStage2 P p G c =
      ((∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
        ∀ ℓ c', c' ∈ unitSphereL1 n →
          clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c') := rfl

@[simp, grind =]
lemma isOptimalCIStage2_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)} :
    IsOptimalCIStage2 P p G c ↔
      (∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
        ∀ ℓ c', c' ∈ unitSphereL1 n →
          clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c' := .rfl

/-- Unit-$L^1$-sphere projection from `IsOptimalCIStage2`. -/
theorem IsOptimalCIStage2.mem_unitSphereL1 {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)}
    (h : IsOptimalCIStage2 P p G c) (ℓ : L) : c ℓ ∈ unitSphereL1 n := h.1 ℓ

/-- Optimality projection from `IsOptimalCIStage2`. -/
theorem IsOptimalCIStage2.le_clusterInstability {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K}
    {c : L → (n → ℝ)} (h : IsOptimalCIStage2 P p G c) {ℓ : L} {c' : n → ℝ}
    (hc' : c' ∈ unitSphereL1 n) :
    clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c' := h.2 ℓ c' hc'

/-- Full Cluster-then-Inverse (`CI`) solution predicate combining Stage 1 and Stage 2. -/
def IsCIClustering {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K)
    (c : L → (n → ℝ)) : Prop :=
  IsOptimalCIStage1 P p G ∧ IsOptimalCIStage2 P p G c

lemma isCIClustering_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) (c : L → (n → ℝ)) :
    IsCIClustering P p G c = (IsOptimalCIStage1 P p G ∧ IsOptimalCIStage2 P p G c) := rfl

@[simp, grind =]
lemma isCIClustering_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)} :
    IsCIClustering P p G c ↔ IsOptimalCIStage1 P p G ∧ IsOptimalCIStage2 P p G c := .rfl

/-- Every `CI` clustering is feasible for `SC(K, L)`. -/
theorem IsCIClustering.isSCFeasible {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L]
    [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K}
    {c : L → (n → ℝ)} (h : IsCIClustering P p G c) : IsSCFeasible G c :=
  isSCFeasible_iff.mpr ⟨h.1.isClusterPartition, h.2.mem_unitSphereL1⟩

/-- Existence of a `CI` clustering solution for finite well-posed problems. -/
theorem exists_isCIClustering {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [Nonempty L] [∀ k, Finite (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) :
    ∃ G c, IsCIClustering P p G c := by
  let S : Set (L → Finset K) := {G | IsClusterPartition G}
  have hfin : S.Finite := finite_isClusterPartition
  obtain ⟨G₀, hG₀⟩ := exists_isClusterPartition (K := K) (L := L)
  obtain ⟨G, hG, hGmin⟩ := Set.exists_min_image S (fun G' ↦ empiricalCentroidObj p G' P.observed)
    hfin ⟨G₀, hG₀⟩
  obtain ⟨c, hc1, hc2⟩ := exists_isOptimal_clusterCost hP p G
  exact ⟨G, c, ⟨hG, fun G' hG' ↦ hGmin G' hG'⟩, ⟨hc1, hc2⟩⟩

/-- Stage 1 optimality of the Inverse-then-Cluster (`IC`) heuristic: each `cStar k ∈ unitSphereL1 n`
minimizes `pointInstability (P.dm k) p (P.observed k) ·`. -/
def IsOptimalICStage1 {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (cStar : K → (n → ℝ)) : Prop :=
  (∀ k, cStar k ∈ unitSphereL1 n) ∧
    ∀ k c', c' ∈ unitSphereL1 n →
      pointInstability (P.dm k) p (P.observed k) (cStar k) ≤
        pointInstability (P.dm k) p (P.observed k) c'

lemma isOptimalICStage1_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (cStar : K → (n → ℝ)) :
    IsOptimalICStage1 P p cStar =
      ((∀ k, cStar k ∈ unitSphereL1 n) ∧
        ∀ k c', c' ∈ unitSphereL1 n →
          pointInstability (P.dm k) p (P.observed k) (cStar k) ≤
            pointInstability (P.dm k) p (P.observed k) c') := rfl

@[simp, grind =]
lemma isOptimalICStage1_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {cStar : K → (n → ℝ)} :
    IsOptimalICStage1 P p cStar ↔
      (∀ k, cStar k ∈ unitSphereL1 n) ∧
        ∀ k c', c' ∈ unitSphereL1 n →
          pointInstability (P.dm k) p (P.observed k) (cStar k) ≤
            pointInstability (P.dm k) p (P.observed k) c' := .rfl

/-- Stage 2 optimality of the Inverse-then-Cluster (`IC`) heuristic: `G` is a cluster partition
minimizing the empirical centroid objective on the individual cost vectors `cStar`. -/
def IsOptimalICStage2 {K L n : Type*} [Fintype L] [Fintype n]
    (p : ℝ≥0∞) (cStar : K → (n → ℝ)) (G : L → Finset K) : Prop :=
  IsClusterPartition G ∧
    ∀ G' : L → Finset K, IsClusterPartition G' →
      empiricalCentroidObj p G cStar ≤ empiricalCentroidObj p G' cStar

lemma isOptimalICStage2_def {K L n : Type*} [Fintype L] [Fintype n]
    (p : ℝ≥0∞) (cStar : K → (n → ℝ)) (G : L → Finset K) :
    IsOptimalICStage2 p cStar G =
      (IsClusterPartition G ∧
        ∀ G' : L → Finset K, IsClusterPartition G' →
          empiricalCentroidObj p G cStar ≤ empiricalCentroidObj p G' cStar) := rfl

@[simp, grind =]
lemma isOptimalICStage2_iff {K L n : Type*} [Fintype L] [Fintype n]
    {p : ℝ≥0∞} {cStar : K → (n → ℝ)} {G : L → Finset K} :
    IsOptimalICStage2 p cStar G ↔
      IsClusterPartition G ∧
        ∀ G' : L → Finset K, IsClusterPartition G' →
          empiricalCentroidObj p G cStar ≤ empiricalCentroidObj p G' cStar := .rfl

/-- Partition projection from `IsOptimalICStage2`. -/
theorem IsOptimalICStage2.isClusterPartition {K L n : Type*}
    [Fintype L] [Fintype n] {p : ℝ≥0∞} {cStar : K → (n → ℝ)}
    {G : L → Finset K} (h : IsOptimalICStage2 p cStar G) : IsClusterPartition G := h.1

/-- Post-processing optimality for the Inverse-then-Cluster (`IC`) heuristic: for each cluster
`ℓ`, `c ℓ ∈ unitSphereL1 n` minimizes `clusterInstability P p (G ℓ) ·`. -/
def IsICPostProcessed {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K)
    (c : L → (n → ℝ)) : Prop :=
  (∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
    ∀ ℓ c', c' ∈ unitSphereL1 n →
      clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c'

lemma isICPostProcessed_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) (c : L → (n → ℝ)) :
    IsICPostProcessed P p G c =
      ((∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
        ∀ ℓ c', c' ∈ unitSphereL1 n →
          clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c') := rfl

@[simp, grind =]
lemma isICPostProcessed_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)} :
    IsICPostProcessed P p G c ↔
      (∀ ℓ, c ℓ ∈ unitSphereL1 n) ∧
        ∀ ℓ c', c' ∈ unitSphereL1 n →
          clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c' := .rfl

/-- Unit-$L^1$-sphere projection from `IsICPostProcessed`. -/
theorem IsICPostProcessed.mem_unitSphereL1 {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)}
    (h : IsICPostProcessed P p G c) (ℓ : L) : c ℓ ∈ unitSphereL1 n := h.1 ℓ

/-- Optimality projection from `IsICPostProcessed`. -/
theorem IsICPostProcessed.le_clusterInstability {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K}
    {c : L → (n → ℝ)} (h : IsICPostProcessed P p G c) {ℓ : L} {c' : n → ℝ}
    (hc' : c' ∈ unitSphereL1 n) :
    clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c' := h.2 ℓ c' hc'

/-- Full Inverse-then-Cluster (`IC`) solution predicate with post-processing. -/
def IsICClustering {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K)
    (c : L → (n → ℝ)) : Prop :=
  ∃ cStar, IsOptimalICStage1 P p cStar ∧ IsOptimalICStage2 p cStar G ∧ IsICPostProcessed P p G c

lemma isICClustering_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (G : L → Finset K) (c : L → (n → ℝ)) :
    IsICClustering P p G c =
      (∃ cStar, IsOptimalICStage1 P p cStar ∧ IsOptimalICStage2 p cStar G ∧
        IsICPostProcessed P p G c) := rfl

@[simp, grind =]
lemma isICClustering_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [Fintype n]
    {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K} {c : L → (n → ℝ)} :
    IsICClustering P p G c ↔
      ∃ cStar, IsOptimalICStage1 P p cStar ∧ IsOptimalICStage2 p cStar G ∧
        IsICPostProcessed P p G c := .rfl

/-- Every `IC` clustering is feasible for `SC(K, L)`. -/
theorem IsICClustering.isSCFeasible {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L]
    [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {G : L → Finset K}
    {c : L → (n → ℝ)} (h : IsICClustering P p G c) : IsSCFeasible G c := by
  obtain ⟨_, _, h2, h3⟩ := h
  exact isSCFeasible_iff.mpr ⟨h2.isClusterPartition, h3.mem_unitSphereL1⟩

/-- Existence of an `IC` clustering solution for finite well-posed problems. -/
theorem exists_isICClustering {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [Nonempty L] [∀ k, Finite (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) :
    ∃ G c, IsICClustering P p G c := by
  have hk_opt : ∀ k : K, ∃ ck ∈ unitSphereL1 n, ∀ c' ∈ unitSphereL1 n,
      pointInstability (P.dm k) p (P.observed k) ck ≤
        pointInstability (P.dm k) p (P.observed k) c' := by
    intro k
    let Sk : Set ℝ := {v | ∃ c' ∈ unitSphereL1 n, pointInstability (P.dm k) p (P.observed k) c' = v}
    have hfin : Sk.Finite :=
      (finite_range_pointInstability (hP.dm_isWellPosed k) p (P.observed k)).subset
        (by rintro _ ⟨c', _, rfl⟩; exact ⟨c', rfl⟩)
    obtain ⟨c₀, hc₀⟩ := nonempty_unitSphereL1 n
    have hne : Sk.Nonempty := ⟨pointInstability (P.dm k) p (P.observed k) c₀, c₀, hc₀, rfl⟩
    obtain ⟨v, ⟨ck, hck, rfl⟩, hvmin⟩ := Set.exists_min_image Sk id hfin hne
    exact ⟨ck, hck, fun c' hc' ↦ hvmin _ ⟨c', hc', rfl⟩⟩
  choose cStar hcStar1 hcStar2 using hk_opt
  let S : Set (L → Finset K) := {G | IsClusterPartition G}
  have hfin : S.Finite := finite_isClusterPartition
  obtain ⟨G₀, hG₀⟩ := exists_isClusterPartition (K := K) (L := L)
  obtain ⟨G, hG, hGmin⟩ := Set.exists_min_image S (fun G' ↦ empiricalCentroidObj p G' cStar)
    hfin ⟨G₀, hG₀⟩
  obtain ⟨c, hc1, hc2⟩ := exists_isOptimal_clusterCost hP p G
  exact ⟨G, c, cStar, ⟨hcStar1, hcStar2⟩, ⟨hG, fun G' hG' ↦ hGmin G' hG'⟩, ⟨hc1, hc2⟩⟩

private lemma scObj_eq_sSup_sInf_of_clusterMin {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype n] (P : ClusteringProblem K L m n) (p : ℝ≥0∞)
    (G : L → Finset K) (c : L → (n → ℝ)) (hc_sphere : ∀ ℓ, c ℓ ∈ unitSphereL1 n)
    (hc_min : ∀ ℓ c', c' ∈ unitSphereL1 n →
      clusterInstability P p (G ℓ) (c ℓ) ≤ clusterInstability P p (G ℓ) c') :
    scObj P p G c =
      sSup (Set.range fun ℓ ↦
        sInf {v | ∃ c' ∈ unitSphereL1 n, clusterInstability P p (G ℓ) c' = v}) := by
  have hℓ : ∀ ℓ : L,
      clusterInstability P p (G ℓ) (c ℓ) =
        sInf {v | ∃ c' ∈ unitSphereL1 n, clusterInstability P p (G ℓ) c' = v} := by
    intro ℓ
    have hleast :
        IsLeast {v | ∃ c' ∈ unitSphereL1 n, clusterInstability P p (G ℓ) c' = v}
          (clusterInstability P p (G ℓ) (c ℓ)) :=
      ⟨⟨c ℓ, hc_sphere ℓ, rfl⟩, by rintro _ ⟨c', hc', rfl⟩; exact hc_min ℓ c' hc'⟩
    exact hleast.csInf_eq.symm
  rw [scObj_def]
  congr 1
  ext y
  simp [hℓ]

/-- Min-instability representation of a `CI` clustering objective. -/
theorem IsCIClustering.scObj_eq_sSup_sInf {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞}
    {G : L → Finset K} {c : L → (n → ℝ)} (hCI : IsCIClustering P p G c) :
    scObj P p G c =
      sSup (Set.range fun ℓ ↦
        sInf {v | ∃ c' ∈ unitSphereL1 n, clusterInstability P p (G ℓ) c' = v}) :=
  scObj_eq_sSup_sInf_of_clusterMin P p G c hCI.2.mem_unitSphereL1
    (fun _ _ hc' ↦ hCI.2.le_clusterInstability hc')

/-- Min-instability representation of an `IC` clustering objective. -/
theorem IsICClustering.scObj_eq_sSup_sInf {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞}
    {G : L → Finset K} {c : L → (n → ℝ)} (hIC : IsICClustering P p G c) :
    scObj P p G c =
      sSup (Set.range fun ℓ ↦
        sInf {v | ∃ c' ∈ unitSphereL1 n, clusterInstability P p (G ℓ) c' = v}) := by
  obtain ⟨_, _, _, h3⟩ := hIC
  exact scObj_eq_sSup_sInf_of_clusterMin P p G c h3.mem_unitSphereL1
    (fun _ _ hc' ↦ h3.le_clusterInstability hc')

/-- Stability comparison (Proposition 1): `SC` achieves worst-case cluster
instability at most that of any `CI` solution. -/
theorem models_compare_ci {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞}
    {GSC GCI : L → Finset K} {cSC cCI : L → (n → ℝ)}
    (hSC : IsOptimalSC P p GSC cSC) (hCI : IsCIClustering P p GCI cCI) :
    scObj P p GSC cSC ≤ scObj P p GCI cCI :=
  hSC.le_scObj hCI.isSCFeasible

/-- Stability comparison (Proposition 1): `SC` achieves worst-case cluster
instability at most that of any `IC` solution. -/
theorem models_compare_ic {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞}
    {GSC GIC : L → Finset K} {cSC cIC : L → (n → ℝ)}
    (hSC : IsOptimalSC P p GSC cSC) (hIC : IsICClustering P p GIC cIC) :
    scObj P p GSC cSC ≤ scObj P p GIC cIC :=
  hSC.le_scObj hIC.isSCFeasible

/-- Stability comparison proposition (Proposition 1): `SC` dominates both the `CI`
and `IC` heuristics in worst-case cluster instability. -/
theorem models_compare {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [Fintype n] {P : ClusteringProblem K L m n} {p : ℝ≥0∞}
    {GSC GCI GIC : L → Finset K} {cSC cCI cIC : L → (n → ℝ)}
    (hSC : IsOptimalSC P p GSC cSC) (hCI : IsCIClustering P p GCI cCI)
    (hIC : IsICClustering P p GIC cIC) :
    scObj P p GSC cSC ≤ scObj P p GCI cCI ∧ scObj P p GSC cSC ≤ scObj P p GIC cIC :=
  ⟨models_compare_ci hSC hCI, models_compare_ic hSC hIC⟩

end HeuristicsAndComparison

end OptimalityClustering

end Papers.arxiv_2107_05351
