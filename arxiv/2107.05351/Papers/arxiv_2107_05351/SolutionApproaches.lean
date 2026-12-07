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
# Solution Approaches, MIP Sandwich Exactness, and Heuristic Warm Starts

This module formalizes the joint lower/upper-bound MIP stopping criterion and exactness certificate,
the clusterwise single-cluster `Unit` decomposition for constructing initial feasible `SC-LB` and
`SC-UB` solutions from `CI`/`IC` cluster partitions (Appendix A),
the small-`\alpha` feasibility threshold on the unit square, and concrete non-vacuity witnesses on
`example1Problem` and `sameBoxProblem`.

## Main declarations

All declarations live in `Papers.arxiv_2107_05351.OptimalityClustering`:
- `scOptVal_le_mipObj_of_isMIPUBFeasible`: any `SC-UB`-feasible solution `(u, c)` yields an
  explicit `SC(K, L)` feasible pair `(G, c)` whose true worst-case instability satisfies
  `scOptVal P p ≤ scObj P p G c ≤ mipObj P p x`.
- `scOpt_eq_of_mipLBOpt_eq_mipUBOpt`: when optimal `SC-LB` and `SC-UB` objective values agree,
  both equal `scOptVal P p` and the `SC-UB` clustering `(G_UB, c_UB)` is an optimal solution to
  `SC(K, L)`.
- `isMIPLBFeasible_of_clusterwise`, `isMIPUBFeasible_of_clusterwise`,
  `exists_clusterwise_isMIPLBFeasible_of_partition`: composing independent single-cluster (`Unit`)
  subproblem solutions `P.subproblem (G ℓ)` across any cluster partition `G` yields an initial
  feasible solution for the full-size `SC-LB(K, L)` and `SC-UB(K, L)` formulations with objective
  bounded above by the supremum of the subproblem objectives.
- `example1_sufficientBigM`, `sameBox_mipExact_witness`, `sameBox_mipSandwich_witness`,
  `unitBox_mipUB_infeasible_of_half_lt_alpha`: concrete non-vacuity witnesses for
  `IsSufficientBigM`, exact `SC-UB` optimality, `SC-LB`/`SC-UB` sandwich coincidence (`n = 2`,
  `K = L = 2`, `p = 2`), and the small-`\alpha` feasibility requirement on `[0, 1]^2`.

## Source correspondence

Corresponds to Shahmoradi & Lee (`arXiv:2107.05351v3`), Section 5 remarks and Appendix A:
- Stopping criterion (Appendix A): `scOptVal_le_mipObj_of_isMIPUBFeasible`,
  `scOpt_eq_of_mipLBOpt_eq_mipUBOpt`.
- Single-cluster `CI`/`IC` warm-start decomposition (Appendix A / Figure 2):
  `isMIPLBFeasible_of_clusterwise`, `isMIPUBFeasible_of_clusterwise`,
  `exists_clusterwise_isMIPLBFeasible_of_partition`.

## Formalization Notes

None directly in Appendix A (see `Papers/arxiv_2107_05351/Errata.lean` for statement discrepancies
in Sections 3–4 inherited via `SC-LB` and `SC-UB`).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2107_05351

namespace OptimalityClustering

/-! ### Private summation helpers for unit-cluster subproblems -/

section Helpers

private lemma unit_bool_true_of_sum_eq_one {u : Unit → Bool}
    (h : ∑ ℓ : Unit, boolToReal (u ℓ) = 1) : u () = true := by
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h
  cases hu : u ()
  · simp [hu] at h
  · rfl

end Helpers

/-! ### `SC-UB` safety bound and `SC-LB` / `SC-UB` exactness certificate -/

section SandwichExactness

/-- Any `SC-UB`-feasible solution `(u, x, c)` (with `0 < α`) yields an `SC(K, L)` feasible solution
`(G, c)` whose true worst-case instability satisfies `scOptVal P p ≤ scObj P p G c ≤ mipObj P p x`.
This formalizes the recommendation to deploy the `SC-UB` clustering whenever lower and upper MIP
bounds differ. -/
theorem scOptVal_le_mipObj_of_isMIPUBFeasible {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype K] [Fintype L] [∀ k, Fintype (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} (p : ℝ≥0∞) {M₁ M₂ M₃ α : ℝ} (hα : 0 < α)
    {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
    {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}
    (hfeas : IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) :
    scOptVal P p ≤ scObj P p (Finset.univ.filter fun k ↦ u k · = true) c ∧
      scObj P p (Finset.univ.filter fun k ↦ u k · = true) c ≤ mipObj P p x :=
  scOptVal_le_mipObj_of_strictConic_linearIndep p hfeas.isMIPLBFeasible
    (fun _ _ huk ↦ hfeas.strictConicHull_of_assign hα huk) hfeas.linearIndependent

/-- Stopping criterion and exactness certificate (Appendix A): for a finite
well-posed clustering problem, `1 ≤ p`, sufficient big-$M$ constants `(M₁, M₂, M₃)`, and `0 < α`,
if optimal `SC-LB` and `SC-UB` solutions achieve equal objective values
`mipObj P p xLB = mipObj P p xUB`, then both optimal MIP values coincide with `scOptVal P p` and
the `SC-UB` clustering `(G_UB, cUB)` is optimal for `SC(K, L)`. -/
theorem scOpt_eq_of_mipLBOpt_eq_mipUBOpt {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype K] [Fintype L] [Nonempty L] [∀ k, Fintype (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M₁ M₂ M₃ α : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃) (hα : 0 < α)
    {uLB : K → L → Bool} {vLB : (k : K) → m k → Bool} {xLB : K → (n → ℝ)}
    {lamLB : (k : K) → (m k → ℝ)} {cLB cPosLB cNegLB : L → (n → ℝ)} {zLB : L → (n → Bool)}
    (hLB : IsOptimalMIPLB P p M₁ M₂ M₃ uLB vLB xLB lamLB cLB cPosLB cNegLB zLB)
    {uUB : K → L → Bool} {vUB : (k : K) → m k → Bool} {xUB : K → (n → ℝ)}
    {lamUB : (k : K) → (m k → ℝ)} {cUB cPosUB cNegUB : L → (n → ℝ)} {zUB : L → (n → Bool)}
    (hUB : IsOptimalMIPUB P p M₁ M₂ M₃ α uUB vUB xUB lamUB cUB cPosUB cNegUB zUB)
    (heq : mipObj P p xLB = mipObj P p xUB) :
    mipObj P p xLB = scOptVal P p ∧
    mipObj P p xUB = scOptVal P p ∧
    mipLBOptVal P p M₁ M₂ M₃ = scOptVal P p ∧
    mipUBOptVal P p M₁ M₂ M₃ α = scOptVal P p ∧
    IsOptimalSC P p (Finset.univ.filter fun k ↦ uUB k · = true) cUB := by
  have hlb_le : mipObj P p xLB ≤ scOptVal P p := hLB.mipObj_le_scOptVal hP hM
  obtain ⟨hlow, hup⟩ := scOptVal_le_mipObj_of_isMIPUBFeasible p hα hUB.isMIPUBFeasible
  have hub_ge : scOptVal P p ≤ mipObj P p xUB := hlow.trans hup
  have hLB_eq : mipObj P p xLB = scOptVal P p := le_antisymm hlb_le (heq ▸ hub_ge)
  have hUB_eq : mipObj P p xUB = scOptVal P p := heq.symm.trans hLB_eq
  have hvalLB_eq : mipLBOptVal P p M₁ M₂ M₃ = scOptVal P p :=
    (isOptimalMIPLB_iff_eq_mipLBOptVal.mp hLB).2.symm.trans hLB_eq
  have hvalUB_eq : mipUBOptVal P p M₁ M₂ M₃ α = scOptVal P p :=
    (isOptimalMIPUB_iff_eq_mipUBOptVal.mp hUB).2.symm.trans hUB_eq
  have hfeasSC : IsSCFeasible (fun ℓ ↦ Finset.univ.filter fun k ↦ uUB k ℓ = true) cUB :=
    isSCFeasible_iff.mpr
      ⟨hUB.isMIPUBFeasible.isMIPLBFeasible.isClusterPartition_assign,
       hUB.isMIPUBFeasible.isMIPLBFeasible.mem_unitSphereL1⟩
  have hoptSC : IsOptimalSC P p (Finset.univ.filter fun k ↦ uUB k · = true) cUB :=
    isOptimalSC_iff_scObj_eq_scOptVal.mpr
      ⟨hfeasSC, le_antisymm (hup.trans hUB_eq.le) hlow⟩
  exact ⟨hLB_eq, hUB_eq, hvalLB_eq, hvalUB_eq, hoptSC⟩

end SandwichExactness

/-! ### Clusterwise warm-start composition for `SC-LB` and `SC-UB` -/

section ClusterwiseComposition

private lemma clusterwise_lift_aux {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [DecidableEq L] [∀ k, Fintype (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} (p : ℝ≥0∞)
    {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃)
    {G : L → Finset K} (hG : IsClusterPartition G)
    (uSub : (ℓ : L) → {k // k ∈ G ℓ} → Unit → Bool)
    (vSub : (ℓ : L) → (k : {k // k ∈ G ℓ}) → m k.1 → Bool)
    (xSub : (ℓ : L) → {k // k ∈ G ℓ} → (n → ℝ))
    (lamSub : (ℓ : L) → (k : {k // k ∈ G ℓ}) → (m k.1 → ℝ))
    (cSub cPosSub cNegSub : L → Unit → (n → ℝ)) (zSub : L → Unit → (n → Bool))
    (hsub : ∀ ℓ, IsMIPLBFeasible (P.subproblem (G ℓ)) M₁ M₂ M₃
      (uSub ℓ) (vSub ℓ) (xSub ℓ) (lamSub ℓ) (cSub ℓ) (cPosSub ℓ) (cNegSub ℓ) (zSub ℓ)) :
    let u : K → L → Bool := fun k ℓ ↦ decide (assignOfPartition hG k = ℓ)
    let v : (k : K) → m k → Bool :=
      fun k ↦ vSub (assignOfPartition hG k) ⟨k, assignOfPartition_spec hG k⟩
    let x : K → (n → ℝ) :=
      fun k ↦ xSub (assignOfPartition hG k) ⟨k, assignOfPartition_spec hG k⟩
    let lam : (k : K) → (m k → ℝ) :=
      fun k ↦ lamSub (assignOfPartition hG k) ⟨k, assignOfPartition_spec hG k⟩
    let c : L → (n → ℝ) := fun ℓ ↦ cSub ℓ ()
    let cPos : L → (n → ℝ) := fun ℓ ↦ cPosSub ℓ ()
    let cNeg : L → (n → ℝ) := fun ℓ ↦ cNegSub ℓ ()
    let z : L → (n → Bool) := fun ℓ ↦ zSub ℓ ()
    (∀ k ℓ, u k ℓ = true ↔ k ∈ G ℓ) ∧
      IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
      mipObj P p x ≤ sSup (Set.range fun ℓ ↦ mipObj (P.subproblem (G ℓ)) p (xSub ℓ)) := by
  dsimp only
  let u : K → L → Bool := fun k ℓ ↦ decide (assignOfPartition hG k = ℓ)
  let v : (k : K) → m k → Bool :=
    fun k ↦ vSub (assignOfPartition hG k) ⟨k, assignOfPartition_spec hG k⟩
  let x : K → (n → ℝ) :=
    fun k ↦ xSub (assignOfPartition hG k) ⟨k, assignOfPartition_spec hG k⟩
  let lam : (k : K) → (m k → ℝ) :=
    fun k ↦ lamSub (assignOfPartition hG k) ⟨k, assignOfPartition_spec hG k⟩
  let c : L → (n → ℝ) := fun ℓ ↦ cSub ℓ ()
  let cPos : L → (n → ℝ) := fun ℓ ↦ cPosSub ℓ ()
  let cNeg : L → (n → ℝ) := fun ℓ ↦ cNegSub ℓ ()
  let z : L → (n → Bool) := fun ℓ ↦ zSub ℓ ()
  have hu_mem : ∀ k ℓ, u k ℓ = true ↔ k ∈ G ℓ := fun k ℓ ↦ by
    simp only [u, decide_eq_true_eq, mem_iff_assignOfPartition_eq hG]
  have hsub_u_true : ∀ k,
      uSub (assignOfPartition hG k) ⟨k, assignOfPartition_spec hG k⟩ () = true := fun k ↦
    unit_bool_true_of_sum_eq_one
      ((hsub (assignOfPartition hG k)).sum_u_eq_one ⟨k, assignOfPartition_spec hG k⟩)
  have hdual_eq : ∀ k, (P.dm k).constraintsᵀ *ᵥ lam k = c (assignOfPartition hG k) := fun k ↦ by
    simpa [ClusteringProblem.subproblem_dm, lam, c] using
      (hsub (assignOfPartition hG k)).dualFeasible_transpose_eq (hsub_u_true k)
  have hfeasLB : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z := by
    rw [isMIPLBFeasible_iff]
    refine ⟨fun ℓ k j ↦ ?_, fun k i ↦ ?_, fun k i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun ℓ ↦ (hsub ℓ).isL1Decomp (), fun k i ↦ ?_⟩
    · by_cases huk : u k ℓ = true
      · have hℓk : assignOfPartition hG k = ℓ := by
          simpa [u, decide_eq_true_eq] using huk
        rw [huk, boolToReal_true, sub_self, mul_zero, sub_zero, add_zero, hdual_eq k, hℓk]
        exact ⟨le_rfl, le_rfl⟩
      · rw [Bool.eq_false_iff.mpr huk, boolToReal_false, sub_zero, mul_one, hdual_eq k]
        have hc_sph : ∀ ℓ', c ℓ' ∈ unitSphereL1 n :=
          fun ℓ' ↦ (hsub ℓ').mem_unitSphereL1 ()
        have hdiff := hM.abs_sub_le (hc_sph (assignOfPartition hG k)) (hc_sph ℓ) j
        rw [abs_le] at hdiff
        exact ⟨by linarith, by linarith⟩
    · exact (hsub (assignOfPartition hG k)).lam_le_mul_boolToReal
        ⟨k, assignOfPartition_spec hG k⟩ i
    · exact (hsub (assignOfPartition hG k)).slack_bounds ⟨k, assignOfPartition_spec hG k⟩ i
    · exact (hsub (assignOfPartition hG k)).sum_v_eq_card ⟨k, assignOfPartition_spec hG k⟩
    · exact (sum_boolToReal_eq_one_iff (u k)).mpr
        ⟨assignOfPartition hG k, by simp [u], fun ℓ hℓ ↦ by
          have : assignOfPartition hG k = ℓ := by simpa [u, decide_eq_true_eq] using hℓ
          exact this.symm⟩
    · exact (hsub (assignOfPartition hG k)).lam_nonneg ⟨k, assignOfPartition_spec hG k⟩ i
  have hobj_le :
      mipObj P p x ≤ sSup (Set.range fun ℓ ↦ mipObj (P.subproblem (G ℓ)) p (xSub ℓ)) := by
    rw [mipObj_def]
    refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
    · rintro _ ⟨k, rfl⟩
      let ℓ := assignOfPartition hG k
      let ks : {k' // k' ∈ G ℓ} := ⟨k, assignOfPartition_spec hG k⟩
      have hterm : lpDist p (P.observed k) (x k) =
          lpDist p ((P.subproblem (G ℓ)).observed ks) (xSub ℓ ks) := rfl
      have h1 : lpDist p ((P.subproblem (G ℓ)).observed ks) (xSub ℓ ks) ≤
          mipObj (P.subproblem (G ℓ)) p (xSub ℓ) := by
        rw [mipObj_def]
        exact le_csSup (Set.finite_range _).bddAbove ⟨ks, rfl⟩
      have h2 : mipObj (P.subproblem (G ℓ)) p (xSub ℓ) ≤
          sSup (Set.range fun ℓ' ↦ mipObj (P.subproblem (G ℓ')) p (xSub ℓ')) :=
        le_csSup (Set.finite_range _).bddAbove ⟨ℓ, rfl⟩
      exact (hterm.trans_le h1).trans h2
    · rintro _ ⟨ℓ, rfl⟩
      exact mipObj_nonneg (P.subproblem (G ℓ)) p (xSub ℓ)
  exact ⟨hu_mem, hfeasLB, hobj_le⟩

/-- Lifting independent `SC-LB` feasible solutions on each single-cluster subproblem
`P.subproblem (G ℓ)` (given any cluster partition `G` and sufficient big-$M$ constants) produces
an initial feasible solution to the full-size `SC-LB(K, L)` formulation whose objective is bounded
above by the supremum of the subproblem objectives. -/
theorem isMIPLBFeasible_of_clusterwise {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [∀ k, Fintype (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} (p : ℝ≥0∞)
    {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃)
    {G : L → Finset K} (hG : IsClusterPartition G)
    (uSub : (ℓ : L) → {k // k ∈ G ℓ} → Unit → Bool)
    (vSub : (ℓ : L) → (k : {k // k ∈ G ℓ}) → m k.1 → Bool)
    (xSub : (ℓ : L) → {k // k ∈ G ℓ} → (n → ℝ))
    (lamSub : (ℓ : L) → (k : {k // k ∈ G ℓ}) → (m k.1 → ℝ))
    (cSub cPosSub cNegSub : L → Unit → (n → ℝ)) (zSub : L → Unit → (n → Bool))
    (hsub : ∀ ℓ, IsMIPLBFeasible (P.subproblem (G ℓ)) M₁ M₂ M₃
      (uSub ℓ) (vSub ℓ) (xSub ℓ) (lamSub ℓ) (cSub ℓ) (cPosSub ℓ) (cNegSub ℓ) (zSub ℓ)) :
    ∃ (u : K → L → Bool) (v : (k : K) → m k → Bool) (x : K → (n → ℝ))
      (lam : (k : K) → (m k → ℝ)) (c cPos cNeg : L → (n → ℝ)) (z : L → (n → Bool)),
      (∀ k ℓ, u k ℓ = true ↔ k ∈ G ℓ) ∧
      IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
      mipObj P p x ≤ sSup (Set.range fun ℓ ↦ mipObj (P.subproblem (G ℓ)) p (xSub ℓ)) := by
  classical
  exact ⟨_, _, _, _, _, _, _, _,
    clusterwise_lift_aux p hM hG uSub vSub xSub lamSub cSub cPosSub cNegSub zSub hsub⟩

/-- Lifting independent `SC-UB` feasible solutions on each single-cluster subproblem
`P.subproblem (G ℓ)` produces an initial `SC-UB(K, L)` feasible solution whose objective is bounded
above by the supremum of the subproblem objectives. -/
theorem isMIPUBFeasible_of_clusterwise {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [∀ k, Fintype (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} (p : ℝ≥0∞)
    {M₁ M₂ M₃ α : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃)
    {G : L → Finset K} (hG : IsClusterPartition G)
    (uSub : (ℓ : L) → {k // k ∈ G ℓ} → Unit → Bool)
    (vSub : (ℓ : L) → (k : {k // k ∈ G ℓ}) → m k.1 → Bool)
    (xSub : (ℓ : L) → {k // k ∈ G ℓ} → (n → ℝ))
    (lamSub : (ℓ : L) → (k : {k // k ∈ G ℓ}) → (m k.1 → ℝ))
    (cSub cPosSub cNegSub : L → Unit → (n → ℝ)) (zSub : L → Unit → (n → Bool))
    (hsub : ∀ ℓ, IsMIPUBFeasible (P.subproblem (G ℓ)) M₁ M₂ M₃ α
      (uSub ℓ) (vSub ℓ) (xSub ℓ) (lamSub ℓ) (cSub ℓ) (cPosSub ℓ) (cNegSub ℓ) (zSub ℓ)) :
    ∃ (u : K → L → Bool) (v : (k : K) → m k → Bool) (x : K → (n → ℝ))
      (lam : (k : K) → (m k → ℝ)) (c cPos cNeg : L → (n → ℝ)) (z : L → (n → Bool)),
      (∀ k ℓ, u k ℓ = true ↔ k ∈ G ℓ) ∧
      IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
      mipObj P p x ≤ sSup (Set.range fun ℓ ↦ mipObj (P.subproblem (G ℓ)) p (xSub ℓ)) := by
  classical
  obtain ⟨hu_mem, hLB, hobj⟩ := clusterwise_lift_aux p hM hG uSub vSub xSub lamSub cSub
    cPosSub cNegSub zSub fun ℓ ↦ (hsub ℓ).isMIPLBFeasible
  refine ⟨_, _, _, _, _, _, _, _, hu_mem, ⟨⟨hLB, fun k i ↦ ?_⟩, fun k ↦ ?_⟩, hobj⟩
  · exact (hsub (assignOfPartition hG k)).isMIPUBLiteralFeasible.le_lam
      ⟨k, assignOfPartition_spec hG k⟩ i
  · exact (hsub (assignOfPartition hG k)).linearIndependent ⟨k, assignOfPartition_spec hG k⟩

/-- From any cluster partition `G` (for example produced by `CI` or `IC`), solving each smaller
single-cluster problem `P.subproblem (G ℓ)` via `SC-LB` yields an initial feasible solution to the
full-size `SC-LB(K, L)` formulation whose objective is at most the supremum of the subproblem
optimal values `mipLBOptVal (P.subproblem (G ℓ)) p M₁ M₂ M₃` (and at most `scOptVal` of each
subproblem). -/
theorem exists_clusterwise_isMIPLBFeasible_of_partition {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [∀ k, Fintype (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃)
    {G : L → Finset K} (hG : IsClusterPartition G) :
    ∃ (u : K → L → Bool) (v : (k : K) → m k → Bool) (x : K → (n → ℝ))
      (lam : (k : K) → (m k → ℝ)) (c cPos cNeg : L → (n → ℝ)) (z : L → (n → Bool)),
      (∀ k ℓ, u k ℓ = true ↔ k ∈ G ℓ) ∧
      IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
      mipObj P p x ≤ sSup (Set.range fun ℓ ↦ mipLBOptVal (P.subproblem (G ℓ)) p M₁ M₂ M₃) ∧
      mipObj P p x ≤ sSup (Set.range fun ℓ ↦ scOptVal (P.subproblem (G ℓ)) p) := by
  have hsub_opt : ∀ ℓ : L, ∃ uSub vSub xSub lamSub cSub cPosSub cNegSub zSub,
      IsOptimalMIPLB (P.subproblem (G ℓ)) p M₁ M₂ M₃
        uSub vSub xSub lamSub cSub cPosSub cNegSub zSub := fun ℓ ↦
    exists_isOptimalMIPLB (hP.subproblem (G ℓ)) p (hM.subproblem (G ℓ))
  choose uSub vSub xSub lamSub cSub cPosSub cNegSub zSub hOpt using hsub_opt
  obtain ⟨u, v, x, lam, c, cPos, cNeg, z, hu_mem, hfeas, hobj⟩ :=
    isMIPLBFeasible_of_clusterwise p hM hG uSub vSub xSub lamSub cSub cPosSub cNegSub zSub
      fun ℓ ↦ (hOpt ℓ).isMIPLBFeasible
  have hsub_eq : ∀ ℓ : L,
      mipObj (P.subproblem (G ℓ)) p (xSub ℓ) = mipLBOptVal (P.subproblem (G ℓ)) p M₁ M₂ M₃ :=
    fun ℓ ↦ (isOptimalMIPLB_iff_eq_mipLBOptVal.mp (hOpt ℓ)).2
  have hle_lb :
      sSup (Set.range fun ℓ ↦ mipObj (P.subproblem (G ℓ)) p (xSub ℓ)) ≤
        sSup (Set.range fun ℓ ↦ mipLBOptVal (P.subproblem (G ℓ)) p M₁ M₂ M₃) := by
    rcases isEmpty_or_nonempty L with hL | _
    · simp only [Set.range_eq_empty, Real.sSup_empty, le_refl]
    · refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
      · rintro _ ⟨ℓ, rfl⟩
        change mipObj (P.subproblem (G ℓ)) p (xSub ℓ) ≤ _
        rw [hsub_eq ℓ]
        exact le_csSup (Set.finite_range _).bddAbove ⟨ℓ, rfl⟩
      · rintro _ ⟨ℓ, rfl⟩
        exact mipLBOptVal_nonneg _ p M₁ M₂ M₃
  have hle_sc :
      sSup (Set.range fun ℓ ↦ mipLBOptVal (P.subproblem (G ℓ)) p M₁ M₂ M₃) ≤
        sSup (Set.range fun ℓ ↦ scOptVal (P.subproblem (G ℓ)) p) := by
    rcases isEmpty_or_nonempty L with hL | _
    · simp only [Set.range_eq_empty, Real.sSup_empty, le_refl]
    · refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
      · rintro _ ⟨ℓ, rfl⟩
        change mipLBOptVal (P.subproblem (G ℓ)) p M₁ M₂ M₃ ≤ _
        have hℓ_le :
            mipLBOptVal (P.subproblem (G ℓ)) p M₁ M₂ M₃ ≤ scOptVal (P.subproblem (G ℓ)) p := by
          rw [← hsub_eq ℓ]
          exact (hOpt ℓ).mipObj_le_scOptVal (hP.subproblem (G ℓ)) (hM.subproblem (G ℓ))
        exact hℓ_le.trans (le_csSup (Set.finite_range _).bddAbove ⟨ℓ, rfl⟩)
      · rintro _ ⟨ℓ, rfl⟩
        exact scOptVal_nonneg _ p
  exact ⟨u, v, x, lam, c, cPos, cNeg, z, hu_mem, hfeas, hobj.trans hle_lb,
    (hobj.trans hle_lb).trans hle_sc⟩

end ClusterwiseComposition

/-! ### Non-vacuity witnesses and small-`α` feasibility threshold -/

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
      if i = 0 then x 0 else if i = 1 then x 1 else if i = 2 then -x 0 else -x 1 := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, boxDM_one_constraints_apply]

private lemma boxDM_one_transpose_mulVec (y : Fin 4 → ℝ) (j : Fin 2) :
    ((boxDM 1 1).constraintsᵀ *ᵥ y) j = if j = 0 then y 0 - y 2 else y 1 - y 3 := by
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boxDM_one_constraints_apply] <;> ring

private lemma unitBox_feasible_iff {x : Fin 2 → ℝ} :
    (boxDM 1 1).IsFeasible x ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 := by
  rw [DecisionProblem.isFeasible_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  norm_num [boxDM_one_mulVec, boxDM_one_rhs_apply]

private lemma sum_coe_sort_pair {I : Finset (Fin 4)} {i₀ i₁ : Fin 4}
    (hi₀ : i₀ ∈ I) (hi₁ : i₁ ∈ I) (hne : i₀ ≠ i₁) (f : Fin 4 → ℝ) :
    (∑ i : I, (if i.1 = i₀ ∨ i.1 = i₁ then (1 : ℝ) else 0) * f i.1) = f i₀ + f i₁ := by
  have hcoe : (∑ i ∈ I, (if i = i₀ ∨ i = i₁ then (1 : ℝ) else 0) * f i) =
      ∑ i : I, (if i.1 = i₀ ∨ i.1 = i₁ then (1 : ℝ) else 0) * f i.1 :=
    (Finset.sum_coe_sort I (fun i ↦ (if i = i₀ ∨ i = i₁ then (1 : ℝ) else 0) * f i)).symm
  have hsub : ∑ i ∈ I, (if i = i₀ ∨ i = i₁ then (1 : ℝ) else 0) * f i =
      ∑ i ∈ (Finset.univ : Finset (Fin 4)), (if i = i₀ ∨ i = i₁ then (1 : ℝ) else 0) * f i :=
    Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
      have hne0 : i ≠ i₀ := fun heq ↦ hi (heq ▸ hi₀)
      have hne1 : i ≠ i₁ := fun heq ↦ hi (heq ▸ hi₁)
      simp [hne0, hne1]
  rw [← hcoe, hsub]
  fin_cases i₀ <;> fin_cases i₁ <;>
    first
    | exact absurd rfl hne
    | (simp [Fin.sum_univ_four]; done)
    | (rw [Fin.sum_univ_four]; norm_num; ring)

private lemma not_both_mem_of_opposite_rows {I : Finset (Fin 4)}
    (hli : LinearIndependent ℝ (fun i : I ↦ (boxDM 1 1).constraints i.1)) :
    ¬ ((0 : Fin 4) ∈ I ∧ (2 : Fin 4) ∈ I) ∧ ¬ ((1 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I) := by
  have hdep := Fintype.linearIndependent_iff.mp hli
  constructor
  · rintro ⟨h0, h2⟩
    let w : I → ℝ := fun i ↦ if i.1 = 0 ∨ i.1 = 2 then 1 else 0
    have hsum : ∑ i : I, w i • (boxDM 1 1).constraints i.1 = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w]
      rw [sum_coe_sort_pair h0 h2 (by decide) (fun i ↦ (boxDM 1 1).constraints i j)]
      fin_cases j <;> norm_num [boxDM_one_constraints_apply]
    have hw0 := hdep w hsum ⟨0, h0⟩
    simp [w] at hw0
  · rintro ⟨h1, h3⟩
    let w : I → ℝ := fun i ↦ if i.1 = 1 ∨ i.1 = 3 then 1 else 0
    have hsum : ∑ i : I, w i • (boxDM 1 1).constraints i.1 = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w]
      rw [sum_coe_sort_pair h1 h3 (by decide) (fun i ↦ (boxDM 1 1).constraints i j)]
      fin_cases j <;> norm_num [boxDM_one_constraints_apply]
    have hw0 := hdep w hsum ⟨1, h1⟩
    simp [w] at hw0

private lemma sameBox_sufficientBigM : IsSufficientBigM sameBoxProblem 2 1 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro c₁ c₂ hc₁ hc₂ j
    have hb : ∀ c : Fin 2 → ℝ, c ∈ unitSphereL1 (Fin 2) → |c j| ≤ 1 := fun c hc ↦ by
      have hsum : ∑ i : Fin 2, |c i| = 1 := (norm_toLp_one_eq_sum_abs c).symm.trans hc
      exact (Finset.single_le_sum (f := fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)).trans_eq hsum
    calc |c₁ j - c₂ j| ≤ |c₁ j| + |c₂ j| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hb c₁ hc₁) (hb c₂ hc₂)
      _ = 2 := by norm_num
  · intro k I c y hli hc hy0 hyOut hyc i
    have hli' : LinearIndependent ℝ (fun r : I ↦ (boxDM 1 1).constraints r.1) := by
      simpa [sameBoxProblem_dm] using hli
    have ⟨hn02, hn13⟩ := not_both_mem_of_opposite_rows hli'
    have hsum : |c 0| + |c 1| = 1 := by
      simpa [Fin.sum_univ_two] using (norm_toLp_one_eq_sum_abs c).symm.trans hc
    rw [sameBoxProblem_dm] at hyc
    have hc0 : c 0 = y 0 - y 2 := by
      have h0 := (congrFun hyc 0).symm
      norm_num [boxDM_one_transpose_mulVec] at h0
      linarith
    have hc1 : c 1 = y 1 - y 3 := by
      have h1 := (congrFun hyc 1).symm
      norm_num [boxDM_one_transpose_mulVec] at h1
      linarith
    have hpair02 : y 0 = 0 ∨ y 2 = 0 := by
      by_cases h0 : (0 : Fin 4) ∈ I
      · right; exact hyOut 2 fun h2 ↦ hn02 ⟨h0, h2⟩
      · left; exact hyOut 0 h0
    have hpair13 : y 1 = 0 ∨ y 3 = 0 := by
      by_cases h1 : (1 : Fin 4) ∈ I
      · right; exact hyOut 3 fun h3 ↦ hn13 ⟨h1, h3⟩
      · left; exact hyOut 1 h1
    have h_abs0 : |c 0| = y 0 + y 2 := by
      rcases hpair02 with hyz | hyz
      · rw [hc0, hyz, zero_sub, zero_add, abs_neg, abs_of_nonneg (hy0 2)]
      · rw [hc0, hyz, sub_zero, add_zero, abs_of_nonneg (hy0 0)]
    have h_abs1 : |c 1| = y 1 + y 3 := by
      rcases hpair13 with hyz | hyz
      · rw [hc1, hyz, zero_sub, zero_add, abs_neg, abs_of_nonneg (hy0 3)]
      · rw [hc1, hyz, sub_zero, add_zero, abs_of_nonneg (hy0 1)]
    have hsum_y : y 0 + y 1 + y 2 + y 3 = 1 := by linarith
    fin_cases i <;> dsimp <;> linarith [hy0 0, hy0 1, hy0 2, hy0 3]
  · intro k x i hx
    rw [DecisionProblem.mem_feasibleSet_iff, sameBoxProblem_dm, unitBox_feasible_iff] at hx
    rw [sameBoxProblem_dm]
    fin_cases i <;> norm_num [boxDM_one_mulVec, boxDM_one_rhs_apply] <;> linarith

/-- Non-vacuity witness for `exists_isSufficientBigM` on `example1Problem`. -/
theorem example1_sufficientBigM :
    ∃ M₁ M₂ M₃ : ℝ, IsSufficientBigM example1Problem M₁ M₂ M₃ :=
  exists_isSufficientBigM example1Problem_isWellPosed

/-- Non-vacuity witness for `exists_pos_alpha_mipUB_exact_of_same_constraints` on `sameBoxProblem`.
-/
theorem sameBox_mipExact_witness (p : ℝ≥0∞) :
    ∃ (M₁ M₂ M₃ α : ℝ), IsSufficientBigM sameBoxProblem M₁ M₂ M₃ ∧ 0 < α ∧
      (∃ u v x lam c cPos cNeg z,
        IsMIPUBFeasible sameBoxProblem M₁ M₂ M₃ α u v x lam c cPos cNeg z) ∧
      mipUBOptVal sameBoxProblem p M₁ M₂ M₃ α = scOptVal sameBoxProblem p := by
  obtain ⟨α, hα, hex, heq⟩ :=
    exists_pos_alpha_mipUB_exact_of_same_constraints
      sameBoxProblem_isWellPosed p sameBoxProblem_dm sameBox_sufficientBigM
  exact ⟨2, 1, 1, α, sameBox_sufficientBigM, hα, hex, heq⟩

/-- Concrete non-vacuity witness on `sameBoxProblem` (`K = 2`, `L = 2`, `n = 2`, `p = 2`) where
optimal `SC-LB` and `SC-UB` objective values both equal `0`, instantiating
`scOpt_eq_of_mipLBOpt_eq_mipUBOpt` to certify `scOptVal sameBoxProblem 2 = 0` and optimal `SC`
clusters. -/
theorem sameBox_mipSandwich_witness :
    ∃ (M₁ M₂ M₃ α : ℝ) (u : Fin 2 → Fin 2 → Bool) (v : Fin 2 → Fin 4 → Bool)
      (x : Fin 2 → (Fin 2 → ℝ)) (lam : Fin 2 → Fin 4 → ℝ) (c cPos cNeg : Fin 2 → Fin 2 → ℝ)
      (z : Fin 2 → Fin 2 → Bool),
      IsSufficientBigM sameBoxProblem M₁ M₂ M₃ ∧ 0 < α ∧
      IsOptimalMIPLB sameBoxProblem 2 M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
      IsOptimalMIPUB sameBoxProblem 2 M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
      mipObj sameBoxProblem 2 x = 0 ∧
      scOptVal sameBoxProblem 2 = 0 ∧
      mipLBOptVal sameBoxProblem 2 M₁ M₂ M₃ = 0 ∧
      mipUBOptVal sameBoxProblem 2 M₁ M₂ M₃ α = 0 ∧
      IsOptimalSC sameBoxProblem 2 (Finset.univ.filter fun k ↦ u k · = true) c := by
  have hfact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let u : Fin 2 → Fin 2 → Bool := fun k ℓ ↦ decide (k = ℓ)
  let v : Fin 2 → Fin 4 → Bool := fun k ↦ if k = 0 then ![false, true, true, false]
    else ![true, false, false, true]
  let x : Fin 2 → (Fin 2 → ℝ) := fun k ↦ if k = 0 then ![1, 0] else ![0, 1]
  let lam : Fin 2 → Fin 4 → ℝ := fun k ↦ if k = 0 then ![0, 1 / 2, 1 / 2, 0]
    else ![1 / 2, 0, 0, 1 / 2]
  let c : Fin 2 → Fin 2 → ℝ := fun ℓ ↦ if ℓ = 0 then ![-(1 / 2), 1 / 2]
    else ![1 / 2, -(1 / 2)]
  let cPos : Fin 2 → Fin 2 → ℝ := fun ℓ ↦ if ℓ = 0 then ![0, 1 / 2] else ![1 / 2, 0]
  let cNeg : Fin 2 → Fin 2 → ℝ := fun ℓ ↦ if ℓ = 0 then ![1 / 2, 0] else ![0, 1 / 2]
  let z : Fin 2 → Fin 2 → Bool := fun ℓ ↦ if ℓ = 0 then ![false, true] else ![true, false]
  have hLB : IsMIPLBFeasible sameBoxProblem 2 1 1 u v x lam c cPos cNeg z := by
    rw [isMIPLBFeasible_iff]
    refine ⟨fun ℓ k j ↦ ?_, fun k i ↦ ?_, fun k i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun ℓ ↦ ?_, fun k i ↦ ?_⟩
    · fin_cases ℓ <;> fin_cases k <;> fin_cases j <;>
        norm_num [sameBoxProblem_dm, boxDM_one_transpose_mulVec, u, lam, c,
          boolToReal_true, boolToReal_false]
    · fin_cases k <;> fin_cases i <;> norm_num [lam, v, boolToReal_true, boolToReal_false]
    · fin_cases k <;> fin_cases i <;>
        norm_num [sameBoxProblem_dm, boxDM_one_mulVec, boxDM_one_rhs_apply, x, v,
          boolToReal_true, boolToReal_false]
    · rw [Fin.sum_univ_four]; fin_cases k <;> norm_num [v, boolToReal_true, boolToReal_false]
    · rw [Fin.sum_univ_two]; fin_cases k <;> norm_num [u, boolToReal_true, boolToReal_false]
    · rw [isL1Decomp_iff]
      refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · ext j; fin_cases ℓ <;> fin_cases j <;> norm_num [c, cPos, cNeg]
      · fin_cases ℓ <;> fin_cases j <;> norm_num [cPos, z, boolToReal_true, boolToReal_false]
      · fin_cases ℓ <;> fin_cases j <;> norm_num [cNeg, z, boolToReal_true, boolToReal_false]
      · fin_cases ℓ <;> norm_num [Fin.sum_univ_two, cPos, cNeg]
      · fin_cases ℓ <;> fin_cases j <;> norm_num [cPos]
      · fin_cases ℓ <;> fin_cases j <;> norm_num [cNeg]
    · fin_cases k <;> fin_cases i <;> norm_num [lam]
  have halpha : ∀ k i, boolToReal (v k i) * (1 / 2) ≤ lam k i := fun k i ↦ by
    fin_cases k <;> fin_cases i <;> norm_num [v, lam, boolToReal_true, boolToReal_false]
  have hli : ∀ k, LinearIndependent ℝ
      (fun i : {i // v k i = true} ↦ (sameBoxProblem.dm k).constraints i.1) :=
    linearIndependent_selected_of_isMIPLBFeasible_of_card_le_three
      sameBoxProblem_isWellPosed (by decide : Fintype.card (Fin 2) ≤ 3) hLB
  have hUB : IsMIPUBFeasible sameBoxProblem 2 1 1 (1 / 2) u v x lam c cPos cNeg z :=
    ⟨⟨hLB, halpha⟩, hli⟩
  have hobj_zero : mipObj sameBoxProblem 2 x = 0 := by
    rw [mipObj_def]
    have hzero : Set.range (fun k ↦ lpDist 2 (sameBoxProblem.observed k) (x k)) = {0} := by
      ext r
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k <;> simp [sameBoxProblem_observed, x]
      · rintro rfl
        exact ⟨0, by simp [sameBoxProblem_observed, x]⟩
    rw [hzero, csSup_singleton]
  have hoptLB : IsOptimalMIPLB sameBoxProblem 2 2 1 1 u v x lam c cPos cNeg z :=
    ⟨hLB, fun _ _ x' _ _ _ _ _ _ ↦ hobj_zero.symm ▸ mipObj_nonneg sameBoxProblem 2 x'⟩
  have hoptUB : IsOptimalMIPUB sameBoxProblem 2 2 1 1 (1 / 2) u v x lam c cPos cNeg z :=
    ⟨hUB, fun _ _ x' _ _ _ _ _ _ ↦ hobj_zero.symm ▸ mipObj_nonneg sameBoxProblem 2 x'⟩
  obtain ⟨_, h1, h2, h3, h4⟩ :=
    scOpt_eq_of_mipLBOpt_eq_mipUBOpt sameBoxProblem_isWellPosed sameBox_sufficientBigM
      (by norm_num : (0 : ℝ) < 1 / 2) hoptLB hoptUB rfl
  refine ⟨2, 1, 1, 1 / 2, u, v, x, lam, c, cPos, cNeg, z, sameBox_sufficientBigM,
    by norm_num, hoptLB, hoptUB, hobj_zero, ?_, ?_, ?_, h4⟩
  · exact h1.symm.trans hobj_zero
  · exact h2.trans (h1.symm.trans hobj_zero)
  · exact h3.trans (h1.symm.trans hobj_zero)

/-- Small-`\alpha` feasibility threshold on the unit square `[0, 1]^2`: for any clustering problem
over `boxDM 1 1` with `Nonempty K` and `Fintype L`, the literal upper-bound MIP `SC-UB` becomes
infeasible whenever `1 / 2 < α`, illustrating why `∃ u v ..., IsMIPUBFeasible` is required as an
explicit domain hypothesis in `proposition_strict_MIP_ub`. -/
theorem unitBox_mipUB_infeasible_of_half_lt_alpha {K L : Type*} [Nonempty K] [Fintype L]
    {P : ClusteringProblem K L (fun _ ↦ Fin 4) (Fin 2)} (hdm : ∀ k, P.dm k = boxDM 1 1)
    {M₁ M₂ M₃ α : ℝ} (hα : 1 / 2 < α) :
    ¬ ∃ u v x lam c cPos cNeg z,
      IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z := by
  classical
  rintro ⟨u, v, x, lam, c, cPos, cNeg, z, hLB, hlow⟩
  obtain ⟨k₀⟩ := ‹Nonempty K›
  obtain ⟨ℓ₀, hℓ₀, _⟩ := (sum_boolToReal_eq_one_iff (u k₀)).mp (hLB.sum_u_eq_one k₀)
  have hdual : (boxDM 1 1).constraintsᵀ *ᵥ lam k₀ = c ℓ₀ := by
    simpa [hdm k₀] using hLB.dualFeasible_transpose_eq hℓ₀
  have hc_sph : c ℓ₀ ∈ unitSphereL1 (Fin 2) := hLB.mem_unitSphereL1 ℓ₀
  have hc_sum : |c ℓ₀ 0| + |c ℓ₀ 1| = 1 := by
    simpa [Fin.sum_univ_two] using (norm_toLp_one_eq_sum_abs (c ℓ₀)).symm.trans hc_sph
  have hc0 : c ℓ₀ 0 = lam k₀ 0 - lam k₀ 2 := by
    have h0 := (congrFun hdual 0).symm
    norm_num [boxDM_one_transpose_mulVec] at h0
    linarith
  have hc1 : c ℓ₀ 1 = lam k₀ 1 - lam k₀ 3 := by
    have h1 := (congrFun hdual 1).symm
    norm_num [boxDM_one_transpose_mulVec] at h1
    linarith
  have hact (i : Fin 4) (hv : v k₀ i = true) : ((boxDM 1 1).constraints *ᵥ x k₀) i =
      (boxDM 1 1).rhs i := by
    simpa [hdm k₀] using hLB.active_eq hv
  have hnot02 : ¬ (v k₀ 0 = true ∧ v k₀ 2 = true) := by
    rintro ⟨hv0, hv2⟩
    have ha0 := hact 0 hv0
    have ha2 := hact 2 hv2
    norm_num [boxDM_one_mulVec, boxDM_one_rhs_apply] at ha0 ha2
    linarith
  have hnot13 : ¬ (v k₀ 1 = true ∧ v k₀ 3 = true) := by
    rintro ⟨hv1, hv3⟩
    have ha1 := hact 1 hv1
    have ha3 := hact 3 hv3
    norm_num [boxDM_one_mulVec, boxDM_one_rhs_apply] at ha1 ha3
    linarith
  have hlam02 : lam k₀ 0 = 0 ∨ lam k₀ 2 = 0 := by
    by_cases hv0 : v k₀ 0 = true
    · right
      have hv2 : v k₀ 2 = false := Bool.eq_false_iff.mpr fun h2 ↦ hnot02 ⟨hv0, h2⟩
      have hle := hLB.lam_le_mul_boolToReal k₀ 2
      rw [hv2, boolToReal_false, mul_zero] at hle
      exact le_antisymm hle (hLB.lam_nonneg k₀ 2)
    · left
      have hv0f : v k₀ 0 = false := Bool.eq_false_iff.mpr hv0
      have hle := hLB.lam_le_mul_boolToReal k₀ 0
      rw [hv0f, boolToReal_false, mul_zero] at hle
      exact le_antisymm hle (hLB.lam_nonneg k₀ 0)
  have hlam13 : lam k₀ 1 = 0 ∨ lam k₀ 3 = 0 := by
    by_cases hv1 : v k₀ 1 = true
    · right
      have hv3 : v k₀ 3 = false := Bool.eq_false_iff.mpr fun h3 ↦ hnot13 ⟨hv1, h3⟩
      have hle := hLB.lam_le_mul_boolToReal k₀ 3
      rw [hv3, boolToReal_false, mul_zero] at hle
      exact le_antisymm hle (hLB.lam_nonneg k₀ 3)
    · left
      have hv1f : v k₀ 1 = false := Bool.eq_false_iff.mpr hv1
      have hle := hLB.lam_le_mul_boolToReal k₀ 1
      rw [hv1f, boolToReal_false, mul_zero] at hle
      exact le_antisymm hle (hLB.lam_nonneg k₀ 1)
  have hsum_lam_eq : lam k₀ 0 + lam k₀ 1 + lam k₀ 2 + lam k₀ 3 = 1 := by
    have h0 : |c ℓ₀ 0| = lam k₀ 0 + lam k₀ 2 := by
      rcases hlam02 with h0 | h2
      · rw [hc0, h0, zero_sub, zero_add, abs_neg, abs_of_nonneg (hLB.lam_nonneg k₀ 2)]
      · rw [hc0, h2, sub_zero, add_zero, abs_of_nonneg (hLB.lam_nonneg k₀ 0)]
    have h1 : |c ℓ₀ 1| = lam k₀ 1 + lam k₀ 3 := by
      rcases hlam13 with h1 | h3
      · rw [hc1, h1, zero_sub, zero_add, abs_neg, abs_of_nonneg (hLB.lam_nonneg k₀ 3)]
      · rw [hc1, h3, sub_zero, add_zero, abs_of_nonneg (hLB.lam_nonneg k₀ 1)]
    linarith
  have hsum_v : ∑ i : Fin 4, boolToReal (v k₀ i) = 2 := by
    simpa using hLB.sum_v_eq_card k₀
  have hsum_lam_lb :
      (∑ i : Fin 4, boolToReal (v k₀ i)) * α ≤ ∑ i : Fin 4, lam k₀ i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hlow k₀ i
  have hsum_lam_val : ∑ i : Fin 4, lam k₀ i = 1 := by
    simpa [Fin.sum_univ_four] using hsum_lam_eq
  rw [hsum_v, hsum_lam_val] at hsum_lam_lb
  linarith

end Witnesses

end OptimalityClustering

end Papers.arxiv_2107_05351
