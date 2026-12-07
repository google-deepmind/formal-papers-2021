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

public import Papers.arxiv_2107_05351.Models

/-!
# Solution Structure for Stability-Driven Optimality-Based Clustering

This module formalizes the corner-point and strict-conic solution structure theorems for the
stability-driven clustering model `SC(K, L)` and its minimax KKT reformulation from Shahmoradi and
Lee, *Optimality-Based Clustering: An Inverse Optimization Approach*.

## Main declarations

All declarations live in `Papers.arxiv_2107_05351.OptimalityClustering`:
- `scKKTObj_eq_scObj_of_forall_eq_pointInstability`: equality between the KKT objective `scKKTObj`
  and `scObj` whenever each assigned decision `x k` attains the point instability of `P.dm k`
  under its cluster cost `c ℓ`.
- `theorem_corner_point`: for finite well-posed clustering instances and `1 ≤ p`, existence of an
  optimal `SC(K, L)` solution `(G, c)` together with KKT-feasible `(x, y)` attaining
  `scKKTObj p P G x = scKKTWorstObj P p G c = scOptVal P p` such that every `x k` is an extreme
  point of `(P.dm k).feasibleSet` with `n` linearly independent active rows `I` supporting `y k`
  and `c ℓ ∈ conicHull ℝ (fun i : I ↦ (P.dm k).constraints i.1)`.
- `corollary_same_constraints`: when all decision makers share a common decision-making problem
  `dm₀` (for arbitrary `p : ℝ≥0∞`), existence of an optimal KKT solution whose cluster cost
  vectors `c ℓ` lie in the strict conic hull of `n` linearly independent active rows at a unique
  extreme optimal point per cluster, with strictly positive active multipliers.
- `sameBoxProblem`, `sameBoxProblem_isWellPosed`, `example1_corner_point_witness`,
  `sameBox_same_constraints_witness`: concrete non-vacuity witnesses on `example1Problem` (`p = 2`)
  and the `[0, 1]^2` unit-box same-DMP instance (`boxDM 1 1`).

## Source correspondence

Corresponds to Shahmoradi & Lee (`arXiv:2107.05351v3`):
- Theorem 2: `theorem_corner_point`.
- Corollary 3: `corollary_same_constraints`.

## Formalization Notes

- As in `Papers/arxiv_2107_05351/Models.lean`, the KKT reformulation Eq. (4)
  literally minimizes over `(x, y)` jointly with `(G, c)` (`scLiteralKKTOptVal`), whereas
  equivalence with `SC(K, L)` and the solution structure results hold for the minimax
  interpretation (`scKKTWorstObj`).
- In Corollary 3, the active constraint index subset `I` depends on the cluster
  `ℓ` (`\cI^{\ell*}` in Appendix C rather than a single cluster-independent `\cI^*`).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2107_05351

namespace OptimalityClustering

/-! ### Auxiliary lemmas for conic membership, extreme points, and KKT objectives -/

section Helpers

private lemma mem_conicHull_of_dualFeasible {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {I : Finset m}
    (hyc : Aᵀ *ᵥ y = c) (hy0 : ∀ i, 0 ≤ y i) (hyOut : ∀ i ∉ I, y i = 0) :
    c ∈ conicHull ℝ (fun i : I ↦ A i.1) := by
  rw [mem_conicHull_iff]
  refine ⟨fun i ↦ y i.1, fun i ↦ hy0 i.1, ?_⟩
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i ∈ I, y i * A i j = ∑ i : m, y i * A i j :=
    Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hyOut i hi]
  rw [Finset.univ_eq_attach, Finset.sum_attach (s := I) (f := fun i ↦ y i * A i j), hsum, ← hyc]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma exists_extremePoint_optSet {m n : Type*} [Finite m] [Fintype n]
    {dm : DecisionProblem m n} (hdm : dm.IsWellPosed) (c : n → ℝ) :
    ∃ v ∈ dm.feasibleSet.extremePoints ℝ, v ∈ dm.optSet c := by
  have hoptne : (dm.optSet c).Nonempty := hdm.optSet_nonempty c
  have hne_ext : ((dm.optSet c).extremePoints ℝ).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h0 : dm.optSet c = ∅ := by
      rw [DecisionProblem.optSet_def,
        LinearProgramming.convexHull_extremePoints_freeIneqOptSet
          (by rw [← DecisionProblem.optSet_def]; exact hoptne)
          (by rw [← DecisionProblem.feasibleSet_def]; exact hdm.isBounded),
        ← DecisionProblem.optSet_def, hem, convexHull_empty]
    exact hoptne.ne_empty h0
  obtain ⟨v, hvext⟩ := hne_ext
  refine ⟨v, ?_, extremePoints_subset hvext⟩
  rw [DecisionProblem.feasibleSet_def]
  exact LinearProgramming.extremePoints_freeIneqOptSet_subset dm.constraints dm.rhs c
    (by rw [← DecisionProblem.optSet_def]; exact hvext)

private lemma pointInstability_eq_of_optSet_eq_singleton {m n : Type*} [Fintype n]
    {dm : DecisionProblem m n} {p : ℝ≥0∞} {xhat c v : n → ℝ}
    (hopt : dm.optSet c = {v}) :
    pointInstability dm p xhat c = lpDist p xhat v := by
  rw [pointInstability_def, hopt, Set.image_singleton, csSup_singleton]

end Helpers

/-! ### KKT objective identification and corner-point solution structure -/

section SolutionStructure

/-- When each assigned decision `x k` attains the point instability of `P.dm k` under its cluster
cost vector `c ℓ`, the KKT objective `scKKTObj p P G x` equals `scObj P p G c`. -/
theorem scKKTObj_eq_scObj_of_forall_eq_pointInstability
    {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {p : ℝ≥0∞} {P : ClusteringProblem K L m n} {G : L → Finset K}
    {x : K → (n → ℝ)} {c : L → (n → ℝ)}
    (h : ∀ ℓ, ∀ k ∈ G ℓ,
      lpDist p (P.observed k) (x k) = pointInstability (P.dm k) p (P.observed k) (c ℓ)) :
    scKKTObj p P G x = scObj P p G c := by
  rw [scKKTObj_def, scObj_def]
  have hcluster : ∀ ℓ : L,
      sSup ((fun k ↦ lpDist p (P.observed k) (x k)) '' (G ℓ : Set K)) =
        clusterInstability P p (G ℓ) (c ℓ) := fun ℓ ↦ by
    rw [clusterInstability_def]
    congr 1
    exact Set.image_congr fun k hk ↦ h ℓ k (Finset.mem_coe.mp hk)
  simp_rw [hcluster]

/-- Corner-point solution structure (Theorem 2): for finite well-posed
clustering problems with `1 ≤ p`, there exist an optimal `SC(K, L)` solution `(G, c)` and
KKT-feasible `(x, y)` achieving `scKKTObj p P G x = scKKTWorstObj P p G c = scOptVal P p` such that
every `x k` is an extreme point of `(P.dm k).feasibleSet` with `n` linearly independent active
constraints `I` supporting `y k` and `c ℓ ∈ conicHull ℝ (fun i : I ↦ (P.dm k).constraints i.1)`.
-/
theorem theorem_corner_point {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Finite L] [Nonempty L] [∀ k, Fintype (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (G : L → Finset K) (c : L → (n → ℝ)) (x : K → (n → ℝ)) (y : (k : K) → (m k → ℝ)),
      IsOptimalSC P p G c ∧
      IsSCKKTFeasible P G c x y ∧
      scKKTObj p P G x = scKKTWorstObj P p G c ∧
      scKKTWorstObj P p G c = scOptVal P p ∧
      (∀ ℓ, ∀ k ∈ G ℓ,
        x k ∈ (P.dm k).feasibleSet.extremePoints ℝ ∧
          lpDist p (P.observed k) (x k) = pointInstability (P.dm k) p (P.observed k) (c ℓ)) ∧
      ∀ ℓ, ∀ k ∈ G ℓ, ∃ I : Finset (m k),
        I.card = Fintype.card n ∧
        LinearIndependent ℝ (fun i : I ↦ (P.dm k).constraints i.1) ∧
        (∀ i ∈ I, ((P.dm k).constraints *ᵥ x k) i = (P.dm k).rhs i) ∧
        (∀ i ∉ I, y k i = 0) ∧
        c ℓ ∈ conicHull ℝ (fun i : I ↦ (P.dm k).constraints i.1) := by
  obtain ⟨G, c, hopt⟩ := exists_isOptimalSC hP p
  have hfeas : IsSCFeasible G c := hopt.isSCFeasible
  have hpart : IsClusterPartition G := hfeas.isClusterPartition
  have hk_data : ∀ k : K, ∃ (xk : n → ℝ) (yk : m k → ℝ) (Ik : Finset (m k)),
      xk ∈ (P.dm k).feasibleSet.extremePoints ℝ ∧
      xk ∈ (P.dm k).optSet (c (assignOfPartition hpart k)) ∧
      lpDist p (P.observed k) xk =
        pointInstability (P.dm k) p (P.observed k) (c (assignOfPartition hpart k)) ∧
      Ik.card = Fintype.card n ∧
      (∀ i ∈ Ik, ((P.dm k).constraints *ᵥ xk) i = (P.dm k).rhs i) ∧
      LinearIndependent ℝ (fun i : Ik ↦ (P.dm k).constraints i.1) ∧
      (P.dm k).IsDualFeasible (c (assignOfPartition hpart k)) yk ∧
      (∀ i ∉ Ik, yk i = 0) ∧
      c (assignOfPartition hpart k) ⬝ᵥ xk = (P.dm k).rhs ⬝ᵥ yk := by
    intro k
    let ℓk := assignOfPartition hpart k
    obtain ⟨xk, hxk_ext, hxk_opt, hxk_dist⟩ :=
      exists_extreme_point_attaining_pointInstability
        (hP.dm_isWellPosed k) p (P.observed k) (c ℓk)
    have hxk_ext' :
        xk ∈ (LinearProgramming.freeIneqFeasibleSet (P.dm k).constraints (P.dm k).rhs).extremePoints
          ℝ := by
      rw [← DecisionProblem.feasibleSet_def]
      exact hxk_ext
    have hxk_opt' :
        LinearProgramming.IsFreeIneqPrimalOptimal (P.dm k).constraints (P.dm k).rhs (c ℓk) xk := by
      rw [← DecisionProblem.isOptimal_def, ← DecisionProblem.mem_optSet_iff]
      exact hxk_opt
    obtain ⟨Ik, yk, hIk_card, hIk_act, hIk_li, hyk_df, hyk_out, hgapk⟩ :=
      LinearProgramming.exists_basis_active_and_dual_of_mem_extremePoints_optSet hxk_ext' hxk_opt'
    exact ⟨xk, yk, Ik, hxk_ext, hxk_opt, hxk_dist, hIk_card, hIk_act, hIk_li, hyk_df,
      hyk_out, hgapk⟩
  choose x y I hxext hxopt hdist hcard hact hli hydf hyout hgap using hk_data
  have hkkt : IsSCKKTFeasible P G c x y := by
    rw [isSCKKTFeasible_iff]
    refine ⟨hfeas, fun ℓ k hk ↦ ?_⟩
    have hassign : assignOfPartition hpart k = ℓ := assignOfPartition_eq_of_mem hpart hk
    rw [← hassign]
    refine ⟨hxopt k, DecisionProblem.isDualOptimal_iff_exists_isFeasible.mpr ?_⟩
    exact ⟨hydf k, x k, (DecisionProblem.mem_optSet_iff.mp (hxopt k)).isFeasible, hgap k⟩
  have hdist_mem : ∀ ℓ, ∀ k ∈ G ℓ,
      lpDist p (P.observed k) (x k) = pointInstability (P.dm k) p (P.observed k) (c ℓ) := by
    intro ℓ k hk
    rw [← assignOfPartition_eq_of_mem hpart hk]
    exact hdist k
  have hworst_eq : scKKTWorstObj P p G c = scObj P p G c := scKKTWorstObj_eq_scObj hP p hfeas
  have hobj_eq : scKKTObj p P G x = scKKTWorstObj P p G c :=
    (scKKTObj_eq_scObj_of_forall_eq_pointInstability hdist_mem).trans hworst_eq.symm
  have hopt_val : scKKTWorstObj P p G c = scOptVal P p :=
    hworst_eq.trans (isOptimalSC_iff_scObj_eq_scOptVal.mp hopt).2
  refine ⟨G, c, x, y, hopt, hkkt, hobj_eq, hopt_val,
    fun ℓ k hk ↦ ⟨hxext k, hdist_mem ℓ k hk⟩, fun ℓ k hk ↦ ?_⟩
  refine ⟨I k, hcard k, hli k, hact k, hyout k, ?_⟩
  rw [← assignOfPartition_eq_of_mem hpart hk]
  exact mem_conicHull_of_dualFeasible (hydf k).transpose_mulVec_eq (hydf k).nonneg (hyout k)

/-- Same-constraint solution structure (Corollary 3): when all decision makers
share a common well-posed decision problem `dm₀`, there exists an optimal `SC(K, L)` KKT solution
whose cluster cost vectors `c ℓ` lie in `LinearProgramming.strictConicHull` of `n` linearly
independent active constraints at a unique extreme optimal solution per cluster, with strictly
positive active multipliers (valid for any `p : ℝ≥0∞`). -/
theorem corollary_same_constraints {K L m₀ n : Type*}
    [Finite K] [Nonempty K] [Finite L] [Nonempty L] [Fintype m₀] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L (fun _ ↦ m₀) n} (hP : P.IsWellPosed) (p : ℝ≥0∞)
    {dm₀ : DecisionProblem m₀ n} (hsame : ∀ k, P.dm k = dm₀) :
    ∃ (G : L → Finset K) (c : L → (n → ℝ)) (x : K → (n → ℝ)) (y : K → (m₀ → ℝ)),
      IsOptimalSC P p G c ∧
      IsSCKKTFeasible P G c x y ∧
      scKKTObj p P G x = scKKTWorstObj P p G c ∧
      scKKTWorstObj P p G c = scOptVal P p ∧
      (∀ ℓ, ∀ k ∈ G ℓ,
        lpDist p (P.observed k) (x k) = pointInstability (P.dm k) p (P.observed k) (c ℓ)) ∧
      ∀ ℓ, ∃ I : Finset m₀,
        I.card = Fintype.card n ∧
        LinearIndependent ℝ (fun i : I ↦ dm₀.constraints i.1) ∧
        (∀ k ∈ G ℓ,
          dm₀.optSet (c ℓ) = {x k} ∧
          x k ∈ dm₀.feasibleSet.extremePoints ℝ ∧
          (∀ i ∈ I, (dm₀.constraints *ᵥ x k) i = dm₀.rhs i) ∧
          (∀ i ∈ I, 0 < y k i) ∧
          (∀ i ∉ I, y k i = 0)) ∧
        c ℓ ∈ LinearProgramming.strictConicHull ℝ (fun i : I ↦ dm₀.constraints i.1) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hdm₀ : dm₀.IsWellPosed := hsame k₀ ▸ hP.dm_isWellPosed k₀
  obtain ⟨G, cStar, hoptStar⟩ := exists_isOptimalSC hP p
  have hfeasStar : IsSCFeasible G cStar := hoptStar.isSCFeasible
  have hpart : IsClusterPartition G := hfeasStar.isClusterPartition
  have hℓ_data : ∀ ℓ : L, ∃ (vℓ : n → ℝ) (Iℓ : Finset m₀) (cℓ : n → ℝ) (yℓ : m₀ → ℝ),
      vℓ ∈ dm₀.feasibleSet.extremePoints ℝ ∧
      vℓ ∈ dm₀.optSet (cStar ℓ) ∧
      Iℓ.card = Fintype.card n ∧
      LinearIndependent ℝ (fun i : Iℓ ↦ dm₀.constraints i.1) ∧
      (∀ i ∈ Iℓ, (dm₀.constraints *ᵥ vℓ) i = dm₀.rhs i) ∧
      cℓ ∈ unitSphereL1 n ∧
      cℓ ∈ LinearProgramming.strictConicHull ℝ (fun i : Iℓ ↦ dm₀.constraints i.1) ∧
      (∀ i ∈ Iℓ, 0 < yℓ i) ∧
      (∀ i ∉ Iℓ, yℓ i = 0) ∧
      dm₀.IsDualOptimal cℓ yℓ ∧
      dm₀.optSet cℓ = {vℓ} := by
    intro ℓ
    obtain ⟨vℓ, hvℓ_ext, hvℓ_optStar⟩ := exists_extremePoint_optSet hdm₀ (cStar ℓ)
    have hvℓ_ext' :
        vℓ ∈ (LinearProgramming.freeIneqFeasibleSet dm₀.constraints dm₀.rhs).extremePoints ℝ := by
      rw [← DecisionProblem.feasibleSet_def]
      exact hvℓ_ext
    obtain ⟨Iℓ, hIℓ_card, hIℓ_act, hIℓ_li⟩ :=
      LinearProgramming.exists_basis_active_of_mem_extremePoints hvℓ_ext'
    have hvℓ_feas : LinearProgramming.IsFreeIneqPrimalFeasible dm₀.constraints dm₀.rhs vℓ := by
      rw [← DecisionProblem.isFeasible_def]
      exact (DecisionProblem.mem_optSet_iff.mp hvℓ_optStar).isFeasible
    obtain ⟨cℓ, yℓ, hcℓ_norm, hcℓ_cone, hyℓ_df, hyℓ_pos, hyℓ_out, _⟩ :=
      LinearProgramming.exists_unitL1_strictPos_mulVec_of_basis_active
        hvℓ_feas hIℓ_act hIℓ_card hIℓ_li
    have hcℓ_sphere : cℓ ∈ unitSphereL1 n := mem_unitSphereL1_iff.mpr hcℓ_norm
    have hyℓ_df' : dm₀.IsDualFeasible cℓ yℓ := by
      rw [DecisionProblem.isDualFeasible_def]
      exact hyℓ_df
    have hvℓ_pfeas : dm₀.IsFeasible vℓ := by
      rw [DecisionProblem.isFeasible_def]
      exact hvℓ_feas
    have hgapℓ : cℓ ⬝ᵥ vℓ = dm₀.rhs ⬝ᵥ yℓ := by
      refine (dm₀.complementary_slackness_iff hvℓ_pfeas hyℓ_df').mpr fun i ↦ ?_
      by_cases hi : i ∈ Iℓ
      · simp [hIℓ_act i hi]
      · simp [hyℓ_out i hi]
    have hyℓ_dopt : dm₀.IsDualOptimal cℓ yℓ :=
      DecisionProblem.isDualOptimal_iff_exists_isFeasible.mpr ⟨hyℓ_df', vℓ, hvℓ_pfeas, hgapℓ⟩
    have hopt_eq : dm₀.optSet cℓ = {vℓ} := by
      rw [DecisionProblem.optSet_def]
      exact LinearProgramming.freeIneqOptSet_eq_singleton_of_strictConicHull_basis
        hvℓ_feas hIℓ_act hIℓ_card hIℓ_li hcℓ_cone
    exact ⟨vℓ, Iℓ, cℓ, yℓ, hvℓ_ext, hvℓ_optStar, hIℓ_card, hIℓ_li, hIℓ_act, hcℓ_sphere,
      hcℓ_cone, hyℓ_pos, hyℓ_out, hyℓ_dopt, hopt_eq⟩
  choose v I c ytilde hv_ext hv_optStar hcard hli hact hc_sphere hc_cone hy_pos hy_out hy_dopt
    hopt_eq using hℓ_data
  let x : K → (n → ℝ) := fun k ↦ v (assignOfPartition hpart k)
  let y : K → (m₀ → ℝ) := fun k ↦ ytilde (assignOfPartition hpart k)
  have hfeas : IsSCFeasible G c := isSCFeasible_iff.mpr ⟨hpart, hc_sphere⟩
  have hdist_mem : ∀ ℓ, ∀ k ∈ G ℓ,
      lpDist p (P.observed k) (x k) = pointInstability (P.dm k) p (P.observed k) (c ℓ) := by
    intro ℓ k hk
    have hassign : assignOfPartition hpart k = ℓ := assignOfPartition_eq_of_mem hpart hk
    dsimp only [x]
    rw [hassign, hsame k, pointInstability_eq_of_optSet_eq_singleton (hopt_eq ℓ)]
  have hle_point : ∀ ℓ, ∀ k ∈ G ℓ,
      pointInstability (P.dm k) p (P.observed k) (c ℓ) ≤
        pointInstability (P.dm k) p (P.observed k) (cStar ℓ) := by
    intro ℓ k hk
    have hassign : assignOfPartition hpart k = ℓ := assignOfPartition_eq_of_mem hpart hk
    have hxk_eq : x k = v ℓ := by dsimp only [x]; rw [hassign]
    rw [← hdist_mem ℓ k hk, hxk_eq]
    have hv_mem : v ℓ ∈ (P.dm k).optSet (cStar ℓ) := by
      rw [hsame k]
      exact hv_optStar ℓ
    exact le_pointInstability_of_mem (hP.dm_isWellPosed k) p (P.observed k) (cStar ℓ) hv_mem
  have hle_cluster : ∀ ℓ, clusterInstability P p (G ℓ) (c ℓ) ≤
      clusterInstability P p (G ℓ) (cStar ℓ) := fun ℓ ↦ by
    rcases (G ℓ).eq_empty_or_nonempty with hGempty | hGne
    · rw [hGempty, clusterInstability_empty, clusterInstability_empty]
    · rw [clusterInstability_le_iff P p hGne (c ℓ)]
      exact fun k hk ↦ (hle_point ℓ k hk).trans (le_clusterInstability_of_mem P p (cStar ℓ) hk)
  have hle_sc : scObj P p G c ≤ scObj P p G cStar := by
    rw [scObj_le_iff]
    exact fun ℓ ↦ (hle_cluster ℓ).trans (le_scObj_of_mem P p G cStar ℓ)
  have hopt : IsOptimalSC P p G c :=
    ⟨hfeas, fun G' c' hfeas' ↦ hle_sc.trans (hoptStar.le_scObj hfeas')⟩
  have hkkt : IsSCKKTFeasible P G c x y := by
    rw [isSCKKTFeasible_iff]
    refine ⟨hfeas, fun ℓ k hk ↦ ?_⟩
    have hassign : assignOfPartition hpart k = ℓ := assignOfPartition_eq_of_mem hpart hk
    dsimp only [x, y]
    rw [hassign, hsame k]
    refine ⟨?_, hy_dopt ℓ⟩
    rw [hopt_eq ℓ]
    exact Set.mem_singleton _
  have hworst_eq : scKKTWorstObj P p G c = scObj P p G c := scKKTWorstObj_eq_scObj hP p hfeas
  have hobj_eq : scKKTObj p P G x = scKKTWorstObj P p G c :=
    (scKKTObj_eq_scObj_of_forall_eq_pointInstability hdist_mem).trans hworst_eq.symm
  have hopt_val : scKKTWorstObj P p G c = scOptVal P p :=
    hworst_eq.trans (isOptimalSC_iff_scObj_eq_scOptVal.mp hopt).2
  refine ⟨G, c, x, y, hopt, hkkt, hobj_eq, hopt_val, hdist_mem, fun ℓ ↦ ?_⟩
  refine ⟨I ℓ, hcard ℓ, hli ℓ, fun k hk ↦ ?_, hc_cone ℓ⟩
  have hassign : assignOfPartition hpart k = ℓ := assignOfPartition_eq_of_mem hpart hk
  have hxk : x k = v ℓ := by dsimp only [x]; rw [hassign]
  have hyk : y k = ytilde ℓ := by dsimp only [y]; rw [hassign]
  rw [hxk, hyk]
  exact ⟨hopt_eq ℓ, hv_ext ℓ, hact ℓ, hy_pos ℓ, hy_out ℓ⟩

end SolutionStructure

/-! ### Non-vacuity witnesses on `example1Problem` and `[0, 1]^2` -/

section Witnesses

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
      if i = 0 then x 0
      else if i = 1 then x 1
      else if i = 2 then -x 0
      else -x 1 := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, boxDM_one_constraints_apply]

private lemma mem_feasibleSet_boxDM_one_iff {x : Fin 2 → ℝ} :
    x ∈ (boxDM 1 1).feasibleSet ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 := by
  rw [DecisionProblem.mem_feasibleSet_iff, DecisionProblem.isFeasible_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  norm_num [boxDM_one_mulVec, boxDM_one_rhs_apply]

/-- A well-posed same-decision-problem clustering instance on the unit square `[0, 1]^2`
(`boxDM 1 1`) with two decision makers and two clusters. -/
def sameBoxProblem : ClusteringProblem (Fin 2) (Fin 2) (fun _ ↦ Fin 4) (Fin 2) :=
  ⟨fun _ ↦ boxDM 1 1, fun k ↦ if k = 0 then ![1, 0] else ![0, 1]⟩

/-- Constraint problem projection for `sameBoxProblem`. -/
@[simp]
lemma sameBoxProblem_dm (k : Fin 2) : sameBoxProblem.dm k = boxDM 1 1 := rfl

/-- Observed decision projection for `sameBoxProblem`. -/
@[simp]
lemma sameBoxProblem_observed (k : Fin 2) :
    sameBoxProblem.observed k = if k = 0 then ![1, 0] else ![0, 1] := rfl

/-- Well-posedness of `sameBoxProblem`. -/
theorem sameBoxProblem_isWellPosed : sameBoxProblem.IsWellPosed := by
  have hbox : (boxDM 1 1).IsWellPosed := by
    rw [DecisionProblem.isWellPosed_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ))]
      refine ⟨1, fun x hx ↦ ?_⟩
      obtain ⟨h0, h1, h01, h11⟩ := mem_feasibleSet_boxDM_one_iff.mp hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      fin_cases j <;> dsimp
      · rw [abs_of_nonneg h0]; exact h01
      · rw [abs_of_nonneg h1]; exact h11
    · rw [Optimization.LatticeFree.isIrredundantHalfspaceRep_iff]
      refine ⟨fun i h0 ↦ ?_, ⟨![1 / 2, 1 / 2], fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · fin_cases i
        · have h := congrFun h0 0; norm_num [boxDM_one_constraints_apply] at h
        · have h := congrFun h0 1; norm_num [boxDM_one_constraints_apply] at h
        · have h := congrFun h0 0; norm_num [boxDM_one_constraints_apply] at h
        · have h := congrFun h0 1; norm_num [boxDM_one_constraints_apply] at h
      · fin_cases i <;>
          norm_num [dotProduct, Fin.sum_univ_two, boxDM_one_constraints_apply, boxDM_one_rhs_apply]
      · refine ⟨match i with
            | 0 => ![0, 1 / 2]
            | 1 => ![1 / 2, 0]
            | 2 => ![1, 1 / 2]
            | 3 => ![1 / 2, 1], ?_, fun j hj ↦ ?_⟩
        · fin_cases i <;>
            norm_num [dotProduct, Fin.sum_univ_two, boxDM_one_constraints_apply,
              boxDM_one_rhs_apply]
        · fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hj |
              norm_num [dotProduct, Fin.sum_univ_two, boxDM_one_constraints_apply,
                boxDM_one_rhs_apply]
    · intro i
      rw [norm_toLp_one_eq_sum_abs]
      fin_cases i <;> norm_num [Fin.sum_univ_two, boxDM_one_constraints_apply]
  exact fun _ ↦ hbox

/-- Non-vacuity witness instantiating `theorem_corner_point` on `example1Problem` (`Fin 3`,
`Fin 2`, `p = 2`). -/
theorem example1_corner_point_witness :
    ∃ (G : Fin 2 → Finset (Fin 3)) (c : Fin 2 → (Fin 2 → ℝ))
      (x : Fin 3 → (Fin 2 → ℝ)) (y : Fin 3 → (Fin 4 → ℝ)),
      IsOptimalSC example1Problem 2 G c ∧
      IsSCKKTFeasible example1Problem G c x y ∧
      scKKTObj 2 example1Problem G x = scKKTWorstObj example1Problem 2 G c ∧
      scKKTWorstObj example1Problem 2 G c = scOptVal example1Problem 2 ∧
      (∀ ℓ, ∀ k ∈ G ℓ,
        x k ∈ (example1Problem.dm k).feasibleSet.extremePoints ℝ ∧
          lpDist 2 (example1Problem.observed k) (x k) =
            pointInstability (example1Problem.dm k) 2 (example1Problem.observed k) (c ℓ)) ∧
      ∀ ℓ, ∀ k ∈ G ℓ, ∃ I : Finset (Fin 4),
        I.card = Fintype.card (Fin 2) ∧
        LinearIndependent ℝ (fun i : I ↦ (example1Problem.dm k).constraints i.1) ∧
        (∀ i ∈ I, ((example1Problem.dm k).constraints *ᵥ x k) i = (example1Problem.dm k).rhs i) ∧
        (∀ i ∉ I, y k i = 0) ∧
        c ℓ ∈ conicHull ℝ (fun i : I ↦ (example1Problem.dm k).constraints i.1) := by
  have hfact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact theorem_corner_point example1Problem_isWellPosed 2

/-- Non-vacuity witness instantiating `corollary_same_constraints` on `sameBoxProblem` (`Fin 2`,
`Fin 2`, `boxDM 1 1`) for every `p : ℝ≥0∞`. -/
theorem sameBox_same_constraints_witness (p : ℝ≥0∞) :
    ∃ (G : Fin 2 → Finset (Fin 2)) (c : Fin 2 → (Fin 2 → ℝ))
      (x : Fin 2 → (Fin 2 → ℝ)) (y : Fin 2 → (Fin 4 → ℝ)),
      IsOptimalSC sameBoxProblem p G c ∧
      IsSCKKTFeasible sameBoxProblem G c x y ∧
      scKKTObj p sameBoxProblem G x = scKKTWorstObj sameBoxProblem p G c ∧
      scKKTWorstObj sameBoxProblem p G c = scOptVal sameBoxProblem p ∧
      (∀ ℓ, ∀ k ∈ G ℓ,
        lpDist p (sameBoxProblem.observed k) (x k) =
          pointInstability (sameBoxProblem.dm k) p (sameBoxProblem.observed k) (c ℓ)) ∧
      ∀ ℓ, ∃ I : Finset (Fin 4),
        I.card = Fintype.card (Fin 2) ∧
        LinearIndependent ℝ (fun i : I ↦ (boxDM 1 1).constraints i.1) ∧
        (∀ k ∈ G ℓ,
          (boxDM 1 1).optSet (c ℓ) = {x k} ∧
          x k ∈ (boxDM 1 1).feasibleSet.extremePoints ℝ ∧
          (∀ i ∈ I, ((boxDM 1 1).constraints *ᵥ x k) i = (boxDM 1 1).rhs i) ∧
          (∀ i ∈ I, 0 < y k i) ∧
          (∀ i ∉ I, y k i = 0)) ∧
        c ℓ ∈ LinearProgramming.strictConicHull ℝ (fun i : I ↦ (boxDM 1 1).constraints i.1) :=
  corollary_same_constraints sameBoxProblem_isWellPosed p sameBoxProblem_dm

end Witnesses

end OptimalityClustering

end Papers.arxiv_2107_05351
