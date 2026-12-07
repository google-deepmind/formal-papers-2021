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

public import Papers.arxiv_2107_05351.SolutionStructure

/-!
# Mixed-Integer Formulations for Stability-Driven Optimality-Based Clustering

This module defines and develops the basic properties of the big-$M$ constants, worst-case MIP
objective, mixed-integer linear/convex lower-bound formulation `SC-LB`, pooled strict-conic
condition, literal and repaired upper-bound formulations `SC-UB`, and clusterwise `Unit`-cluster
subproblems for stability-driven optimality-based clustering.

## Main declarations

All declarations live in `Papers.arxiv_2107_05351.OptimalityClustering`:
- `IsSufficientBigM`, `exists_isSufficientBigM`: sufficient positive big-$M$ triples `(M₁, M₂, M₃)`
  bounding cost differences on `unitSphereL1 n`, basic dual multipliers, and constraint slacks, with
  existence for every finite well-posed clustering problem.
- `mipObj`, `continuous_mipObj`, `scKKTObj_eq_mipObj`: worst-case $\ell^p$ MIP objective,
  continuity for `1 ≤ p`, and equality with `scKKTObj` on any cluster partition.
- `IsMIPLBFeasible`, `mipLBOptVal`, `IsOptimalMIPLB`, `IsPooledStrictConic`: feasibility, optimal
  value, optimality, projections, and pooled strict-conic predicate for the lower-bound formulation
  `SC-LB`.
- `IsMIPUBLiteralFeasible`, `mipUBLiteralOptVal`, `IsMIPUBFeasible`, `mipUBOptVal`,
  `IsOptimalMIPUB`, `mipUBLiteralOptVal_le_mipUBOptVal`: literal and linearly independent
  upper-bound formulations `SC-UB` and their projections.
- `ClusteringProblem.subproblem`, `ClusteringProblem.IsWellPosed.subproblem`,
  `IsSufficientBigM.subproblem`: single-cluster subproblem restrictions preserving well-posedness
  and big-$M$ sufficiency.

## Source correspondence

Corresponds to Shahmoradi & Lee (`arXiv:2107.05351v3`):
- Eq. (7) (`SC-LB`): `IsSufficientBigM`, `exists_isSufficientBigM`,
  `mipObj`, `IsMIPLBFeasible`, `mipLBOptVal`, `IsOptimalMIPLB`.
- Proposition 4: `IsPooledStrictConic`.
- Eq. (8) (`SC-UB`): `IsMIPUBLiteralFeasible`, `mipUBLiteralOptVal`,
  `IsMIPUBFeasible`, `mipUBOptVal`, `IsOptimalMIPUB`.
- Appendix A: `ClusteringProblem.subproblem`,
  `ClusteringProblem.IsWellPosed.subproblem`, `IsSufficientBigM.subproblem`.

## Formalization Notes

In the source paper:
1. Constraint (7k) writes $\mathbf{v}^k \in \{0, 1\}^n$ rather than
   $\mathbf{v}^k \in \{0, 1\}^{m_k}$, whereas `v^k` indexes the $m_k$ constraints of
   $\mathrm{DMP}_k$.
2. Formulations Eq. (8) and Proposition 5 omit per-$k$
   linear independence of the $n$ selected active rows; `IsMIPUBLiteralFeasible` captures the
   literal constraints while `IsMIPUBFeasible` adds per-$k$ active-row linear independence.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2107_05351

namespace OptimalityClustering

/-! ### Private continuity and summation helpers -/

section Helpers

private lemma continuous_sum_univ {ι α E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a from by
      ext a; exact Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_mulVec_apply {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    Continuous fun x : n → ℝ ↦ (A *ᵥ x) i := by
  simpa [Matrix.mulVec, dotProduct] using continuous_sum_univ Finset.univ
    (fun j (x : n → ℝ) ↦ A i j * x j) fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma transpose_mulVec_eq_sum {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (y : m → ℝ) :
    Aᵀ *ᵥ y = ∑ i : m, y i • A i := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_eq_sum_subtype_true {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (p : ι → Bool) (f : ι → E) (hf : ∀ i, p i = false → f i = 0) :
    ∑ i : ι, f i = ∑ i : {i : ι // p i = true}, f i.1 := by
  classical
  have hsub : ∑ i ∈ Finset.univ.filter (fun i ↦ p i = true), f i = ∑ i : ι, f i :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦
      hf i (Bool.eq_false_iff.mpr fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩))
  rw [← hsub, Finset.sum_subtype (Finset.univ.filter fun i ↦ p i = true)
    (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))]

end Helpers

/-! ### Big-$M$ sufficiency and the MIP objective -/

section BigMAndMIPObjective

/-- Sufficiency conditions on positive big-$M$ parameters `(M₁, M₂, M₃)` for `SC-LB` and `SC-UB`:
`M₁` bounds coordinatewise differences on `unitSphereL1 n`, `M₂` bounds nonnegative dual
multipliers supported on linearly independent row subsets for unit-$L^1$ costs, and `M₃` bounds
constraint slacks over every feasible set `(P.dm k).feasibleSet`. -/
def IsSufficientBigM {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] (P : ClusteringProblem K L m n) (M₁ M₂ M₃ : ℝ) : Prop :=
  0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧
    (∀ c₁ c₂ : n → ℝ, c₁ ∈ unitSphereL1 n → c₂ ∈ unitSphereL1 n → ∀ j, |c₁ j - c₂ j| ≤ M₁) ∧
    (∀ (k : K) (I : Finset (m k)) (c : n → ℝ) (y : m k → ℝ),
      LinearIndependent ℝ (fun i : I ↦ (P.dm k).constraints i.1) →
      c ∈ unitSphereL1 n → (∀ i, 0 ≤ y i) → (∀ i ∉ I, y i = 0) →
      (P.dm k).constraintsᵀ *ᵥ y = c → ∀ i, y i ≤ M₂) ∧
    (∀ (k : K) (x : n → ℝ) (i : m k),
      x ∈ (P.dm k).feasibleSet → ((P.dm k).constraints *ᵥ x) i - (P.dm k).rhs i ≤ M₃)

lemma isSufficientBigM_def {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] (P : ClusteringProblem K L m n) (M₁ M₂ M₃ : ℝ) :
    IsSufficientBigM P M₁ M₂ M₃ = (0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧
      (∀ c₁ c₂ : n → ℝ, c₁ ∈ unitSphereL1 n → c₂ ∈ unitSphereL1 n → ∀ j, |c₁ j - c₂ j| ≤ M₁) ∧
      (∀ (k : K) (I : Finset (m k)) (c : n → ℝ) (y : m k → ℝ),
        LinearIndependent ℝ (fun i : I ↦ (P.dm k).constraints i.1) →
        c ∈ unitSphereL1 n → (∀ i, 0 ≤ y i) → (∀ i ∉ I, y i = 0) →
        (P.dm k).constraintsᵀ *ᵥ y = c → ∀ i, y i ≤ M₂) ∧
      (∀ (k : K) (x : n → ℝ) (i : m k),
        x ∈ (P.dm k).feasibleSet → ((P.dm k).constraints *ᵥ x) i - (P.dm k).rhs i ≤ M₃)) := rfl

@[simp, grind =]
lemma isSufficientBigM_iff {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] {P : ClusteringProblem K L m n} {M₁ M₂ M₃ : ℝ} :
    IsSufficientBigM P M₁ M₂ M₃ ↔ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧
      (∀ c₁ c₂ : n → ℝ, c₁ ∈ unitSphereL1 n → c₂ ∈ unitSphereL1 n → ∀ j, |c₁ j - c₂ j| ≤ M₁) ∧
      (∀ (k : K) (I : Finset (m k)) (c : n → ℝ) (y : m k → ℝ),
        LinearIndependent ℝ (fun i : I ↦ (P.dm k).constraints i.1) →
        c ∈ unitSphereL1 n → (∀ i, 0 ≤ y i) → (∀ i ∉ I, y i = 0) →
        (P.dm k).constraintsᵀ *ᵥ y = c → ∀ i, y i ≤ M₂) ∧
      (∀ (k : K) (x : n → ℝ) (i : m k),
        x ∈ (P.dm k).feasibleSet → ((P.dm k).constraints *ᵥ x) i - (P.dm k).rhs i ≤ M₃) := .rfl

section BigMProjections
variable {K L : Type*} {m : K → Type*} {n : Type*} [∀ k, Fintype (m k)] [Fintype n]
  {P : ClusteringProblem K L m n} {M₁ M₂ M₃ : ℝ}

/-- Positivity projection for `M₁` from `IsSufficientBigM`. -/
theorem IsSufficientBigM.pos₁ (h : IsSufficientBigM P M₁ M₂ M₃) : 0 < M₁ := h.1

/-- Positivity projection for `M₂` from `IsSufficientBigM`. -/
theorem IsSufficientBigM.pos₂ (h : IsSufficientBigM P M₁ M₂ M₃) : 0 < M₂ := h.2.1

/-- Positivity projection for `M₃` from `IsSufficientBigM`. -/
theorem IsSufficientBigM.pos₃ (h : IsSufficientBigM P M₁ M₂ M₃) : 0 < M₃ := h.2.2.1

/-- Coordinatewise difference bound between `unitSphereL1 n` vectors from `IsSufficientBigM`. -/
theorem IsSufficientBigM.abs_sub_le (h : IsSufficientBigM P M₁ M₂ M₃) {c₁ c₂ : n → ℝ}
    (hc₁ : c₁ ∈ unitSphereL1 n) (hc₂ : c₂ ∈ unitSphereL1 n) (j : n) : |c₁ j - c₂ j| ≤ M₁ :=
  h.2.2.2.1 c₁ c₂ hc₁ hc₂ j

/-- Dual multiplier bound from `IsSufficientBigM` for linearly independent active bases. -/
theorem IsSufficientBigM.dual_le (h : IsSufficientBigM P M₁ M₂ M₃) {k : K}
    {I : Finset (m k)} {c : n → ℝ} {y : m k → ℝ}
    (hli : LinearIndependent ℝ (fun i : I ↦ (P.dm k).constraints i.1))
    (hc : c ∈ unitSphereL1 n) (hy0 : ∀ i, 0 ≤ y i) (hyOut : ∀ i ∉ I, y i = 0)
    (hyc : (P.dm k).constraintsᵀ *ᵥ y = c) (i : m k) : y i ≤ M₂ :=
  h.2.2.2.2.1 k I c y hli hc hy0 hyOut hyc i

/-- Primal constraint slack bound from `IsSufficientBigM`. -/
theorem IsSufficientBigM.slack_le (h : IsSufficientBigM P M₁ M₂ M₃) {k : K} {x : n → ℝ}
    (hx : x ∈ (P.dm k).feasibleSet) (i : m k) :
    ((P.dm k).constraints *ᵥ x) i - (P.dm k).rhs i ≤ M₃ :=
  h.2.2.2.2.2 k x i hx

end BigMProjections

private lemma exists_dual_bound_of_finset {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (I : Finset m) :
    ∃ M : ℝ, 0 < M ∧ ∀ (c : n → ℝ) (y : m → ℝ),
      LinearIndependent ℝ (fun i : I ↦ A i.1) → c ∈ unitSphereL1 n →
      (∀ i, 0 ≤ y i) → (∀ i ∉ I, y i = 0) → Aᵀ *ᵥ y = c → ∀ i, y i ≤ M := by
  classical
  by_cases hIne : I.Nonempty
  · by_cases hli : LinearIndependent ℝ (fun i : I ↦ A i.1)
    · let f : (I → ℝ) → ℝ := fun w ↦ ‖WithLp.toLp 1 (∑ i : I, w i • A i.1)‖
      have hf_cont : Continuous f :=
        continuous_norm.comp ((PiLp.continuous_toLp 1 (fun _ : n ↦ ℝ)).comp
          (continuous_sum_univ Finset.univ (fun i (w : I → ℝ) ↦ w i • A i.1) fun i _ ↦
            (continuous_apply i).smul continuous_const))
      obtain ⟨i₀, hi₀⟩ := hIne
      have hne_sph : (Metric.sphere (0 : I → ℝ) 1).Nonempty :=
        ⟨Pi.single ⟨i₀, hi₀⟩ (1 : ℝ),
          by rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]⟩
      obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
        (isCompact_sphere (0 : I → ℝ) 1).exists_isMinOn hne_sph hf_cont.continuousOn
      have hw₀_norm : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw₀_mem
      have hδ_pos : 0 < f w₀ := by
        refine lt_of_le_of_ne (norm_nonneg _) fun hzero ↦ ?_
        have hsum0 : ∑ i : I, w₀ i • A i.1 = 0 := by
          have hlp : WithLp.toLp 1 (∑ i : I, w₀ i • A i.1) = 0 := norm_eq_zero.mp hzero.symm
          ext j; simpa using congrArg (fun v : PiLp 1 (fun _ : n ↦ ℝ) ↦ v j) hlp
        have hw₀0 : w₀ = 0 := funext ((Fintype.linearIndependent_iff.mp hli) w₀ hsum0)
        rw [hw₀0, norm_zero] at hw₀_norm; norm_num at hw₀_norm
      refine ⟨(f w₀)⁻¹, inv_pos.mpr hδ_pos, fun c y _ hc _ hyOut hyc i ↦ ?_⟩
      let yI : I → ℝ := fun a ↦ y a.1
      have hyI_ne : yI ≠ 0 := fun h0 ↦ ne_zero_of_mem_unitSphereL1 hc (by
        rw [← hyc, show y = 0 from funext fun a ↦
          if ha : a ∈ I then congrFun h0 ⟨a, ha⟩ else hyOut a ha, Matrix.mulVec_zero])
      have hyI_norm_pos : 0 < ‖yI‖ := norm_pos_iff.mpr hyI_ne
      let w : I → ℝ := ‖yI‖⁻¹ • yI
      have hw_mem : w ∈ Metric.sphere (0 : I → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hyI_norm_pos.le), inv_mul_cancel₀ hyI_norm_pos.ne']
      have hsum_yI : ∑ a : I, y a.1 • A a.1 = c := by
        have hsub : ∑ a ∈ I, y a • A a = ∑ a : m, y a • A a :=
          Finset.sum_subset (Finset.subset_univ I) fun a _ ha ↦ by simp [hyOut a ha]
        rw [← hyc, transpose_mulVec_eq_sum, ← hsub, Finset.sum_subtype I fun _ ↦ Iff.rfl]
      have hw_sum : ∑ a : I, w a • A a.1 = ‖yI‖⁻¹ • c := by
        calc ∑ a : I, (‖yI‖⁻¹ * y a.1) • A a.1
              = ‖yI‖⁻¹ • ∑ a : I, y a.1 • A a.1 := by simp only [mul_smul, Finset.smul_sum]
          _ = ‖yI‖⁻¹ • c := by rw [hsum_yI]
      have hfw : f w = ‖yI‖⁻¹ := by
        dsimp only [f]
        rw [hw_sum, WithLp.toLp_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hyI_norm_pos.le), mem_unitSphereL1_iff.mp hc, mul_one]
      have hle_inv : f w₀ ≤ ‖yI‖⁻¹ := by rw [← hfw]; exact hw₀_min hw_mem
      have hnorm_le : ‖yI‖ ≤ (f w₀)⁻¹ := by
        have hmul : ‖yI‖ * f w₀ ≤ 1 := by
          simpa [mul_inv_cancel₀ hyI_norm_pos.ne'] using
            mul_le_mul_of_nonneg_left hle_inv hyI_norm_pos.le
        rw [← one_div, le_div_iff₀ hδ_pos]; exact hmul
      by_cases hi : i ∈ I
      · have hcoord : |yI ⟨i, hi⟩| ≤ ‖yI‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm yI ⟨i, hi⟩
        exact (le_abs_self (yI ⟨i, hi⟩)).trans (hcoord.trans hnorm_le)
      · rw [hyOut i hi]; exact (inv_pos.mpr hδ_pos).le
    · exact ⟨1, one_pos, fun _ _ hli' ↦ absurd hli' hli⟩
  · refine ⟨1, one_pos, fun _ y _ _ _ hyOut _ i ↦ ?_⟩
    rw [hyOut i fun hmem ↦ hIne ⟨i, hmem⟩]; exact zero_le_one

/-- For every finite well-posed clustering problem, there exist positive constants `(M₁, M₂, M₃)`
satisfying `IsSufficientBigM P M₁ M₂ M₃`. -/
theorem exists_isSufficientBigM {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [∀ k, Fintype (m k)] [Fintype n] {P : ClusteringProblem K L m n}
    (hP : P.IsWellPosed) : ∃ M₁ M₂ M₃ : ℝ, IsSufficientBigM P M₁ M₂ M₃ := by
  classical
  let _ := Fintype.ofFinite K
  choose M₂_ki hM₂_pos hM₂_le using
    fun k (I : Finset (m k)) ↦ exists_dual_bound_of_finset (P.dm k).constraints I
  let M₂ : ℝ := 1 + ∑ k : K, ∑ I : Finset (m k), M₂_ki k I
  have hM₂_gt : 0 < M₂ := by
    have hnn : 0 ≤ ∑ k : K, ∑ I : Finset (m k), M₂_ki k I :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun I _ ↦ (hM₂_pos k I).le
    linarith
  have hbound₃ : ∀ (k : K) (i : m k), ∃ M : ℝ,
      ∀ x ∈ (P.dm k).feasibleSet, ((P.dm k).constraints *ᵥ x) i - (P.dm k).rhs i ≤ M := by
    intro k i
    have hcont : Continuous fun x : n → ℝ ↦ ((P.dm k).constraints *ᵥ x) i - (P.dm k).rhs i :=
      (continuous_mulVec_apply (P.dm k).constraints i).sub continuous_const
    obtain ⟨x₀, _, hx₀⟩ := (hP.dm_isWellPosed k).isCompactPolyhedron.isCompact.exists_isMaxOn
      (hP.dm_isWellPosed k).nonempty hcont.continuousOn
    exact ⟨((P.dm k).constraints *ᵥ x₀) i - (P.dm k).rhs i, fun x hx ↦ hx₀ hx⟩
  choose M₃_ki hM₃_le using hbound₃
  let M₃ : ℝ := 1 + ∑ k : K, ∑ i : m k, max 0 (M₃_ki k i)
  have hM₃_gt : 0 < M₃ := by
    have hnn : 0 ≤ ∑ k : K, ∑ i : m k, max 0 (M₃_ki k i) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    linarith
  refine ⟨2, M₂, M₃, by norm_num, hM₂_gt, hM₃_gt, ?_, ?_, ?_⟩
  · intro c₁ c₂ hc₁ hc₂ j
    have hb : ∀ c : n → ℝ, c ∈ unitSphereL1 n → |c j| ≤ 1 := fun c hc ↦
      (Finset.single_le_sum (f := fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)).trans_eq
        ((norm_toLp_one_eq_sum_abs c).symm.trans (mem_unitSphereL1_iff.mp hc))
    calc |c₁ j - c₂ j| ≤ |c₁ j| + |c₂ j| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hb c₁ hc₁) (hb c₂ hc₂)
      _ = 2 := by norm_num
  · intro k I c y hli hc hy0 hyOut hyc i
    have h1 := hM₂_le k I c y hli hc hy0 hyOut hyc i
    have h2 : M₂_ki k I ≤ ∑ J : Finset (m k), M₂_ki k J := Finset.single_le_sum
      (f := fun J ↦ M₂_ki k J) (fun J _ ↦ (hM₂_pos k J).le) (Finset.mem_univ I)
    have h3 : ∑ J : Finset (m k), M₂_ki k J ≤ ∑ k' : K, ∑ J : Finset (m k'), M₂_ki k' J :=
      Finset.single_le_sum (f := fun k' ↦ ∑ J : Finset (m k'), M₂_ki k' J)
        (fun k' _ ↦ Finset.sum_nonneg fun J _ ↦ (hM₂_pos k' J).le) (Finset.mem_univ k)
    linarith
  · intro k x i hx
    have h1 : ((P.dm k).constraints *ᵥ x) i - (P.dm k).rhs i ≤ max 0 (M₃_ki k i) :=
      (hM₃_le k i x hx).trans (le_max_right _ _)
    have h2 : max 0 (M₃_ki k i) ≤ ∑ i' : m k, max 0 (M₃_ki k i') := Finset.single_le_sum
      (f := fun i' ↦ max 0 (M₃_ki k i')) (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i)
    have h3 : ∑ i' : m k, max 0 (M₃_ki k i') ≤ ∑ k' : K, ∑ i' : m k', max 0 (M₃_ki k' i') :=
      Finset.single_le_sum (f := fun k' ↦ ∑ i' : m k', max 0 (M₃_ki k' i'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (Finset.mem_univ k)
    linarith

/-- Worst-case $\ell^p$ objective of the MIP formulations `SC-LB` and `SC-UB`. -/
noncomputable def mipObj {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (x : K → (n → ℝ)) : ℝ :=
  sSup (Set.range fun k ↦ lpDist p (P.observed k) (x k))

lemma mipObj_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (x : K → (n → ℝ)) :
    mipObj P p x = sSup (Set.range fun k ↦ lpDist p (P.observed k) (x k)) := rfl

/-- Nonnegativity of `mipObj`. -/
theorem mipObj_nonneg {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (x : K → (n → ℝ)) : 0 ≤ mipObj P p x := by
  rw [mipObj_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨k, rfl⟩; exact lpDist_nonneg p _ _

/-- Decision-maker lower bound for `mipObj`. -/
theorem le_mipObj_of_mem {K L : Type*} {m : K → Type*} {n : Type*} [Finite K] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (x : K → (n → ℝ)) (k : K) :
    lpDist p (P.observed k) (x k) ≤ mipObj P p x := by
  rw [mipObj_def]; exact le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩

/-- Upper-bound characterization of `mipObj` on nonempty finite `K`. -/
theorem mipObj_le_iff {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Nonempty K] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (x : K → (n → ℝ)) {r : ℝ} :
    mipObj P p x ≤ r ↔ ∀ k, lpDist p (P.observed k) (x k) ≤ r := by
  rw [mipObj_def, csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Continuity of `x ↦ mipObj P p x` when `K` is finite and `1 ≤ p`. -/
theorem continuous_mipObj {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype n] (P : ClusteringProblem K L m n) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (fun x : K → (n → ℝ) ↦ mipObj P p x) := by
  classical
  by_cases hK : Nonempty K
  · let _ := Fintype.ofFinite K
    have heq : (fun x : K → (n → ℝ) ↦ mipObj P p x) =
        fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ lpDist p (P.observed k) (x k) := by
      ext x
      refine le_antisymm ?_ (Finset.sup'_le _ _ fun k _ ↦ le_mipObj_of_mem P p x k)
      rw [mipObj_le_iff]; intro k
      exact Finset.le_sup' (fun k' ↦ lpDist p (P.observed k') (x k')) (Finset.mem_univ k)
    rw [heq]
    have hk (k : K) : Continuous (fun x : K → (n → ℝ) ↦ lpDist p (P.observed k) (x k)) :=
      Continuous.comp (g := fun q : (n → ℝ) × (n → ℝ) ↦ lpDist p q.1 q.2)
        (f := fun x : K → (n → ℝ) ↦ (P.observed k, x k))
        (continuous_lpDist p) (continuous_const.prodMk (continuous_apply k))
    exact Continuous.finset_sup'_apply
      (f := fun (k : K) (x : K → (n → ℝ)) ↦ lpDist p (P.observed k) (x k))
      Finset.univ_nonempty fun k _ ↦ hk k
  · have hEmpty : IsEmpty K := not_nonempty_iff.mp hK
    rw [show (fun x : K → (n → ℝ) ↦ mipObj P p x) = fun _ ↦ 0 from by
      ext x
      rw [mipObj_def, Set.range_eq_empty (fun k : K ↦ lpDist p (P.observed k) (x k)),
        Real.sSup_empty]]
    exact continuous_const

/-- For any cluster partition `G`, the KKT objective `scKKTObj p P G x` coincides with
`mipObj P p x`. -/
theorem scKKTObj_eq_mipObj {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype n] (p : ℝ≥0∞) (P : ClusteringProblem K L m n)
    {G : L → Finset K} (hG : IsClusterPartition G) (x : K → (n → ℝ)) :
    scKKTObj p P G x = mipObj P p x := by
  have hcluster_le : ∀ ℓ : L,
      sSup ((fun k ↦ lpDist p (P.observed k) (x k)) '' (G ℓ : Set K)) ≤ mipObj P p x := by
    intro ℓ; refine Real.sSup_le ?_ (mipObj_nonneg P p x)
    rintro _ ⟨k, _, rfl⟩; exact le_mipObj_of_mem P p x k
  refine le_antisymm ?_ ?_
  · rw [scKKTObj_def]; refine Real.sSup_le ?_ (mipObj_nonneg P p x)
    rintro _ ⟨ℓ, rfl⟩; exact hcluster_le ℓ
  · rw [mipObj_def]; refine Real.sSup_le ?_ (scKKTObj_nonneg p P G x)
    rintro _ ⟨k, rfl⟩
    let ℓ := assignOfPartition hG k
    have hbddG : BddAbove ((fun k' ↦ lpDist p (P.observed k') (x k')) '' (G ℓ : Set K)) :=
      ((G ℓ).finite_toSet.image (fun k' ↦ lpDist p (P.observed k') (x k'))).bddAbove
    have h1 := le_csSup hbddG ⟨k, assignOfPartition_spec hG k, rfl⟩
    have hbddL : BddAbove (Set.range fun ℓ' ↦
        sSup ((fun k' ↦ lpDist p (P.observed k') (x k')) '' (G ℓ' : Set K))) :=
      ⟨mipObj P p x, by rintro _ ⟨ℓ', rfl⟩; exact hcluster_le ℓ'⟩
    have h2 : sSup ((fun k' ↦ lpDist p (P.observed k') (x k')) '' (G ℓ : Set K)) ≤
        scKKTObj p P G x := by rw [scKKTObj_def]; exact le_csSup hbddL ⟨ℓ, rfl⟩
    exact h1.trans h2

end BigMAndMIPObjective

/-! ### Lower-bound MIP formulation `SC-LB` and pooled strict-conic predicate -/

section MIPLBDefs
variable {K L : Type*} {m : K → Type*} {n : Type*}
  [Fintype L] [∀ k, Fintype (m k)] [Fintype n]

/-- Feasibility predicate for the lower-bound MIP formulation `SC-LB`
(Eq. (7)) on binary variables `u`, `v`, `z` and continuous variables
`x`, `lam`, `c`, `cPos`, `cNeg`. -/
def IsMIPLBFeasible (P : ClusteringProblem K L m n) (M₁ M₂ M₃ : ℝ)
    (u : K → L → Bool) (v : (k : K) → m k → Bool) (x : K → (n → ℝ))
    (lam : (k : K) → (m k → ℝ)) (c cPos cNeg : L → (n → ℝ)) (z : L → (n → Bool)) : Prop :=
  (∀ ℓ k j,
    ((P.dm k).constraintsᵀ *ᵥ lam k) j - M₁ * (1 - boolToReal (u k ℓ)) ≤ c ℓ j ∧
    c ℓ j ≤ ((P.dm k).constraintsᵀ *ᵥ lam k) j + M₁ * (1 - boolToReal (u k ℓ))) ∧
  (∀ k i, lam k i ≤ M₂ * boolToReal (v k i)) ∧
  (∀ k i, (P.dm k).rhs i ≤ ((P.dm k).constraints *ᵥ x k) i ∧
    ((P.dm k).constraints *ᵥ x k) i ≤ (P.dm k).rhs i + M₃ * (1 - boolToReal (v k i))) ∧
  (∀ k, ∑ i : m k, boolToReal (v k i) = (Fintype.card n : ℝ)) ∧
  (∀ k, ∑ ℓ : L, boolToReal (u k ℓ) = 1) ∧
  (∀ ℓ, IsL1Decomp (c ℓ) (cPos ℓ) (cNeg ℓ) (z ℓ)) ∧
  (∀ k i, 0 ≤ lam k i)

section MIPLBVars
variable {P : ClusteringProblem K L m n} {M₁ M₂ M₃ : ℝ}
  {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
  {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}

lemma isMIPLBFeasible_def : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z =
    ((∀ ℓ k j, ((P.dm k).constraintsᵀ *ᵥ lam k) j - M₁ * (1 - boolToReal (u k ℓ)) ≤ c ℓ j ∧
        c ℓ j ≤ ((P.dm k).constraintsᵀ *ᵥ lam k) j + M₁ * (1 - boolToReal (u k ℓ))) ∧
      (∀ k i, lam k i ≤ M₂ * boolToReal (v k i)) ∧
      (∀ k i, (P.dm k).rhs i ≤ ((P.dm k).constraints *ᵥ x k) i ∧
        ((P.dm k).constraints *ᵥ x k) i ≤ (P.dm k).rhs i + M₃ * (1 - boolToReal (v k i))) ∧
      (∀ k, ∑ i : m k, boolToReal (v k i) = (Fintype.card n : ℝ)) ∧
      (∀ k, ∑ ℓ : L, boolToReal (u k ℓ) = 1) ∧
      (∀ ℓ, IsL1Decomp (c ℓ) (cPos ℓ) (cNeg ℓ) (z ℓ)) ∧ (∀ k i, 0 ≤ lam k i)) := rfl

@[simp, grind =]
lemma isMIPLBFeasible_iff : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ↔
    (∀ ℓ k j, ((P.dm k).constraintsᵀ *ᵥ lam k) j - M₁ * (1 - boolToReal (u k ℓ)) ≤ c ℓ j ∧
      c ℓ j ≤ ((P.dm k).constraintsᵀ *ᵥ lam k) j + M₁ * (1 - boolToReal (u k ℓ))) ∧
    (∀ k i, lam k i ≤ M₂ * boolToReal (v k i)) ∧
    (∀ k i, (P.dm k).rhs i ≤ ((P.dm k).constraints *ᵥ x k) i ∧
      ((P.dm k).constraints *ᵥ x k) i ≤ (P.dm k).rhs i + M₃ * (1 - boolToReal (v k i))) ∧
    (∀ k, ∑ i : m k, boolToReal (v k i) = (Fintype.card n : ℝ)) ∧
    (∀ k, ∑ ℓ : L, boolToReal (u k ℓ) = 1) ∧
    (∀ ℓ, IsL1Decomp (c ℓ) (cPos ℓ) (cNeg ℓ) (z ℓ)) ∧ (∀ k i, 0 ≤ lam k i) := .rfl

/-- Big-$M$ dual-cost linking projection from `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.abs_sub_mulVec_le
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (ℓ : L) (k : K) (j : n) :
    ((P.dm k).constraintsᵀ *ᵥ lam k) j - M₁ * (1 - boolToReal (u k ℓ)) ≤ c ℓ j ∧
      c ℓ j ≤ ((P.dm k).constraintsᵀ *ᵥ lam k) j + M₁ * (1 - boolToReal (u k ℓ)) :=
  h.1 ℓ k j

/-- Dual multiplier upper-bound projection from `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.lam_le_mul_boolToReal
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (k : K) (i : m k) :
    lam k i ≤ M₂ * boolToReal (v k i) := h.2.1 k i

/-- Primal constraint slack projection from `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.slack_bounds
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (k : K) (i : m k) :
    (P.dm k).rhs i ≤ ((P.dm k).constraints *ᵥ x k) i ∧
      ((P.dm k).constraints *ᵥ x k) i ≤ (P.dm k).rhs i + M₃ * (1 - boolToReal (v k i)) :=
  h.2.2.1 k i

/-- Selected active-row cardinality projection `∑ i, boolToReal (v k i) = card n` from
`IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.sum_v_eq_card
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (k : K) :
    ∑ i : m k, boolToReal (v k i) = (Fintype.card n : ℝ) := h.2.2.2.1 k

/-- Assignment-row sum projection `∑ ℓ, boolToReal (u k ℓ) = 1` from `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.sum_u_eq_one
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (k : K) :
    ∑ ℓ : L, boolToReal (u k ℓ) = 1 := h.2.2.2.2.1 k

/-- $L^1$ decomposition projection from `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.isL1Decomp
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (ℓ : L) :
    IsL1Decomp (c ℓ) (cPos ℓ) (cNeg ℓ) (z ℓ) := h.2.2.2.2.2.1 ℓ

/-- Dual multiplier nonnegativity projection from `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.lam_nonneg
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (k : K) (i : m k) :
    0 ≤ lam k i := h.2.2.2.2.2.2 k i

/-- Unit-$L^1$-sphere projection for each cluster cost vector from `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.mem_unitSphereL1 (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z)
    (ℓ : L) : c ℓ ∈ unitSphereL1 n := mem_unitSphereL1_of_isL1Decomp (h.isL1Decomp ℓ)

/-- Cluster partition induced by the binary assignment variables `u` of `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.isClusterPartition_assign [Fintype K]
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) :
    IsClusterPartition (fun ℓ ↦ Finset.univ.filter fun k ↦ u k ℓ = true) := by
  intro k
  obtain ⟨ℓ₀, hℓ₀, huniq⟩ := (sum_boolToReal_eq_one_iff (u k)).mp (h.sum_u_eq_one k)
  exact ⟨ℓ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hℓ₀⟩,
    fun ℓ hℓ ↦ huniq ℓ (Finset.mem_filter.mp hℓ).2⟩

/-- Selected constraints (`v k i = true`) are active at `x k`. -/
theorem IsMIPLBFeasible.active_eq (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z)
    {k : K} {i : m k} (hv : v k i = true) : ((P.dm k).constraints *ᵥ x k) i = (P.dm k).rhs i := by
  obtain ⟨hlo, hhi⟩ := h.slack_bounds k i
  rw [hv, boolToReal_true, sub_self, mul_zero, add_zero] at hhi
  exact le_antisymm hhi hlo

/-- Primal feasibility projection for each decision maker `k` from `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.isPrimalFeasible
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (k : K) :
    (P.dm k).IsFeasible (x k) := DecisionProblem.isFeasible_iff.mpr fun i ↦ (h.slack_bounds k i).1

/-- Dual equality constraint `(P.dm k).constraintsᵀ *ᵥ lam k = c ℓ` when `u k ℓ = true`. -/
theorem IsMIPLBFeasible.dualFeasible_transpose_eq
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) {k : K} {ℓ : L} (hu : u k ℓ = true) :
    (P.dm k).constraintsᵀ *ᵥ lam k = c ℓ := by
  ext j; obtain ⟨hlo, hhi⟩ := h.abs_sub_mulVec_le ℓ k j
  rw [hu, boolToReal_true, sub_self, mul_zero, sub_zero] at hlo
  rw [hu, boolToReal_true, sub_self, mul_zero, add_zero] at hhi
  exact (le_antisymm hhi hlo).symm

/-- Dual feasibility projection `(P.dm k).IsDualFeasible (c ℓ) (lam k)` when `u k ℓ = true`. -/
theorem IsMIPLBFeasible.isDualFeasible_of_assign
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) {k : K} {ℓ : L} (hu : u k ℓ = true) :
    (P.dm k).IsDualFeasible (c ℓ) (lam k) :=
  DecisionProblem.isDualFeasible_iff.mpr ⟨h.dualFeasible_transpose_eq hu, h.lam_nonneg k⟩

/-- Complementary slackness projection from `IsMIPLBFeasible`. -/
theorem IsMIPLBFeasible.complementary_slackness
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (k : K) (i : m k) :
    (((P.dm k).constraints *ᵥ x k) i - (P.dm k).rhs i) * lam k i = 0 := by
  cases hv : v k i
  · have hle : lam k i ≤ 0 := by
      have hl := h.lam_le_mul_boolToReal k i
      rwa [hv, boolToReal_false, mul_zero] at hl
    simp [le_antisymm hle (h.lam_nonneg k i)]
  · simp [h.active_eq hv]

/-- Primal and dual optimality for `(P.dm k)` under `c ℓ` when `u k ℓ = true`. -/
theorem IsMIPLBFeasible.isOptimal_of_assign
    (h : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) {k : K} {ℓ : L} (hu : u k ℓ = true) :
    x k ∈ (P.dm k).optSet (c ℓ) ∧ (P.dm k).IsDualOptimal (c ℓ) (lam k) := by
  have hpf := h.isPrimalFeasible k
  have hdf := h.isDualFeasible_of_assign hu
  have hgap := ((P.dm k).complementary_slackness_iff hpf hdf).mpr (h.complementary_slackness k)
  exact ⟨DecisionProblem.mem_optSet_iff.mpr
      (DecisionProblem.isOptimal_iff_exists_dualFeasible.mpr ⟨hpf, lam k, hdf, hgap⟩),
    DecisionProblem.isDualOptimal_iff_exists_isFeasible.mpr ⟨hdf, x k, hpf, hgap⟩⟩

end MIPLBVars

/-- Optimal objective value of the lower-bound MIP formulation `SC-LB`. -/
noncomputable def mipLBOptVal (P : ClusteringProblem K L m n) (p : ℝ≥0∞)
    (M₁ M₂ M₃ : ℝ) : ℝ :=
  sInf {r | ∃ u v x lam c cPos cNeg z,
    IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧ mipObj P p x = r}

lemma mipLBOptVal_def (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (M₁ M₂ M₃ : ℝ) :
    mipLBOptVal P p M₁ M₂ M₃ = sInf {r | ∃ u v x lam c cPos cNeg z,
      IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧ mipObj P p x = r} := rfl

/-- Nonnegativity of `mipLBOptVal`. -/
theorem mipLBOptVal_nonneg (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (M₁ M₂ M₃ : ℝ) :
    0 ≤ mipLBOptVal P p M₁ M₂ M₃ := by
  rw [mipLBOptVal_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact mipObj_nonneg P p _

/-- Optimality predicate for the lower-bound MIP formulation `SC-LB`. -/
def IsOptimalMIPLB (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (M₁ M₂ M₃ : ℝ)
    (u : K → L → Bool) (v : (k : K) → m k → Bool) (x : K → (n → ℝ))
    (lam : (k : K) → (m k → ℝ)) (c cPos cNeg : L → (n → ℝ)) (z : L → (n → Bool)) : Prop :=
  IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
    ∀ u' v' x' lam' c' cPos' cNeg' z',
      IsMIPLBFeasible P M₁ M₂ M₃ u' v' x' lam' c' cPos' cNeg' z' → mipObj P p x ≤ mipObj P p x'

section OptVars
variable {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {M₁ M₂ M₃ : ℝ}
  {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
  {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}

lemma isOptimalMIPLB_def : IsOptimalMIPLB P p M₁ M₂ M₃ u v x lam c cPos cNeg z =
    (IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
      ∀ u' v' x' lam' c' cPos' cNeg' z',
        IsMIPLBFeasible P M₁ M₂ M₃ u' v' x' lam' c' cPos' cNeg' z' →
          mipObj P p x ≤ mipObj P p x') := rfl

@[simp, grind =]
lemma isOptimalMIPLB_iff : IsOptimalMIPLB P p M₁ M₂ M₃ u v x lam c cPos cNeg z ↔
    IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
      ∀ u' v' x' lam' c' cPos' cNeg' z',
        IsMIPLBFeasible P M₁ M₂ M₃ u' v' x' lam' c' cPos' cNeg' z' →
          mipObj P p x ≤ mipObj P p x' := .rfl

/-- Feasibility projection from `IsOptimalMIPLB`. -/
theorem IsOptimalMIPLB.isMIPLBFeasible
    (h : IsOptimalMIPLB P p M₁ M₂ M₃ u v x lam c cPos cNeg z) :
    IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z := h.1

/-- Objective-optimality projection from `IsOptimalMIPLB`. -/
theorem IsOptimalMIPLB.le_mipObj (h : IsOptimalMIPLB P p M₁ M₂ M₃ u v x lam c cPos cNeg z)
    {u' : K → L → Bool} {v' : (k : K) → m k → Bool} {x' : K → (n → ℝ)}
    {lam' : (k : K) → (m k → ℝ)} {c' cPos' cNeg' : L → (n → ℝ)} {z' : L → (n → Bool)}
    (h' : IsMIPLBFeasible P M₁ M₂ M₃ u' v' x' lam' c' cPos' cNeg' z') :
    mipObj P p x ≤ mipObj P p x' := h.2 u' v' x' lam' c' cPos' cNeg' z' h'

/-- Characterization of `IsOptimalMIPLB` via feasibility and attaining `mipLBOptVal`. -/
theorem isOptimalMIPLB_iff_eq_mipLBOptVal :
    IsOptimalMIPLB P p M₁ M₂ M₃ u v x lam c cPos cNeg z ↔
      IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
        mipObj P p x = mipLBOptVal P p M₁ M₂ M₃ := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hfeas, heq⟩ ↦ ?_⟩
  · have hleast : IsLeast {r | ∃ u' v' x' lam' c' cPos' cNeg' z',
        IsMIPLBFeasible P M₁ M₂ M₃ u' v' x' lam' c' cPos' cNeg' z' ∧ mipObj P p x' = r}
        (mipObj P p x) :=
      ⟨⟨u, v, x, lam, c, cPos, cNeg, z, h.1, rfl⟩,
        by rintro _ ⟨u', v', x', lam', c', cPos', cNeg', z', h', rfl⟩
           exact h.2 u' v' x' lam' c' cPos' cNeg' z' h'⟩
    exact hleast.csInf_eq.symm
  · refine ⟨hfeas, fun u' v' x' lam' c' cPos' cNeg' z' h' ↦ ?_⟩
    rw [heq, mipLBOptVal_def]
    refine csInf_le ⟨0, ?_⟩ ⟨u', v', x', lam', c', cPos', cNeg', z', h', rfl⟩
    rintro _ ⟨_, _, x'', _, _, _, _, _, _, rfl⟩; exact mipObj_nonneg P p x''

end OptVars
end MIPLBDefs

/-- Pooled strict-conic hull condition from Proposition 4(ii): for each cluster `ℓ`,
`c ℓ` is a strictly positive combination of rows `(P.dm k).constraints i` over all pairs `(k, i)`
with `v k i = true` and `u k ℓ = true`. -/
def IsPooledStrictConic {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype K] [∀ k, Fintype (m k)]
    (P : ClusteringProblem K L m n) (u : K → L → Bool) (v : (k : K) → m k → Bool)
    (c : L → (n → ℝ)) : Prop :=
  ∀ ℓ : L, ∃ w : (k : K) → m k → ℝ,
    (∀ k i, v k i = true → u k ℓ = true → 0 < w k i) ∧
    (∀ k i, ¬ (v k i = true ∧ u k ℓ = true) → w k i = 0) ∧
    ∑ k : K, ∑ i : m k, w k i • (P.dm k).constraints i = c ℓ

lemma isPooledStrictConic_def {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype K] [∀ k, Fintype (m k)] (P : ClusteringProblem K L m n) (u : K → L → Bool)
    (v : (k : K) → m k → Bool) (c : L → (n → ℝ)) :
    IsPooledStrictConic P u v c = (∀ ℓ : L, ∃ w : (k : K) → m k → ℝ,
      (∀ k i, v k i = true → u k ℓ = true → 0 < w k i) ∧
      (∀ k i, ¬ (v k i = true ∧ u k ℓ = true) → w k i = 0) ∧
      ∑ k : K, ∑ i : m k, w k i • (P.dm k).constraints i = c ℓ) := rfl

@[simp, grind =]
lemma isPooledStrictConic_iff {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype K] [∀ k, Fintype (m k)] {P : ClusteringProblem K L m n}
    {u : K → L → Bool} {v : (k : K) → m k → Bool} {c : L → (n → ℝ)} :
    IsPooledStrictConic P u v c ↔ ∀ ℓ : L, ∃ w : (k : K) → m k → ℝ,
      (∀ k i, v k i = true → u k ℓ = true → 0 < w k i) ∧
      (∀ k i, ¬ (v k i = true ∧ u k ℓ = true) → w k i = 0) ∧
      ∑ k : K, ∑ i : m k, w k i • (P.dm k).constraints i = c ℓ := .rfl

/-! ### Upper-bound MIP formulations `SC-UB` (literal and linearly independent) -/

section MIPUBDefs
variable {K L : Type*} {m : K → Type*} {n : Type*}
  [Fintype L] [∀ k, Fintype (m k)] [Fintype n]

/-- Literal feasibility predicate for `SC-UB` (Eq. (8)), adding the
multiplier lower bound `boolToReal (v k i) * α ≤ lam k i` (Eq. (8c)) to
`IsMIPLBFeasible`. -/
def IsMIPUBLiteralFeasible (P : ClusteringProblem K L m n) (M₁ M₂ M₃ α : ℝ)
    (u : K → L → Bool) (v : (k : K) → m k → Bool) (x : K → (n → ℝ))
    (lam : (k : K) → (m k → ℝ)) (c cPos cNeg : L → (n → ℝ)) (z : L → (n → Bool)) : Prop :=
  IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
    ∀ k i, boolToReal (v k i) * α ≤ lam k i

section LiteralVars
variable {P : ClusteringProblem K L m n} {M₁ M₂ M₃ α : ℝ}
  {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
  {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}

lemma isMIPUBLiteralFeasible_def : IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z =
    (IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
      ∀ k i, boolToReal (v k i) * α ≤ lam k i) := rfl

@[simp, grind =]
lemma isMIPUBLiteralFeasible_iff : IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ↔
    IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧
      ∀ k i, boolToReal (v k i) * α ≤ lam k i := .rfl

/-- Underlying `SC-LB` feasibility projection from `IsMIPUBLiteralFeasible`. -/
theorem IsMIPUBLiteralFeasible.isMIPLBFeasible
    (h : IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) :
    IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z := h.1

/-- Dual lower-bound projection `boolToReal (v k i) * α ≤ lam k i`. -/
theorem IsMIPUBLiteralFeasible.le_lam
    (h : IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) (k : K) (i : m k) :
    boolToReal (v k i) * α ≤ lam k i := h.2 k i

/-- Strict positivity of active dual multipliers when `0 < α`. -/
theorem IsMIPUBLiteralFeasible.strictPos_lam_of_true
    (h : IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z)
    (hα : 0 < α) {k : K} {i : m k} (hv : v k i = true) : 0 < lam k i := by
  have hle := h.le_lam k i; rw [hv, boolToReal_true, one_mul] at hle; exact hα.trans_le hle

end LiteralVars

/-- Optimal objective value of the literal upper-bound MIP `SC-UB` without explicit
linear-independence constraints on selected active rows. -/
noncomputable def mipUBLiteralOptVal (P : ClusteringProblem K L m n) (p : ℝ≥0∞)
    (M₁ M₂ M₃ α : ℝ) : ℝ :=
  sInf {r | ∃ u v x lam c cPos cNeg z,
    IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧ mipObj P p x = r}

lemma mipUBLiteralOptVal_def (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (M₁ M₂ M₃ α : ℝ) :
    mipUBLiteralOptVal P p M₁ M₂ M₃ α = sInf {r | ∃ u v x lam c cPos cNeg z,
      IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧ mipObj P p x = r} := rfl

/-- Nonnegativity of `mipUBLiteralOptVal`. -/
theorem mipUBLiteralOptVal_nonneg (P : ClusteringProblem K L m n) (p : ℝ≥0∞)
    (M₁ M₂ M₃ α : ℝ) : 0 ≤ mipUBLiteralOptVal P p M₁ M₂ M₃ α := by
  rw [mipUBLiteralOptVal_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact mipObj_nonneg P p _

/-- Repaired feasibility predicate for `SC-UB` (Eq. (8)), strengthening
`IsMIPUBLiteralFeasible` with per-$k$ linear independence of the active rows selected by `v k`. -/
def IsMIPUBFeasible (P : ClusteringProblem K L m n) (M₁ M₂ M₃ α : ℝ)
    (u : K → L → Bool) (v : (k : K) → m k → Bool) (x : K → (n → ℝ))
    (lam : (k : K) → (m k → ℝ)) (c cPos cNeg : L → (n → ℝ)) (z : L → (n → Bool)) : Prop :=
  IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
    ∀ k, LinearIndependent ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1)

section UBVars
variable {P : ClusteringProblem K L m n} {M₁ M₂ M₃ α : ℝ}
  {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
  {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}

lemma isMIPUBFeasible_def : IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z =
    (IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
      ∀ k, LinearIndependent ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1)) := rfl

@[simp, grind =]
lemma isMIPUBFeasible_iff : IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ↔
    IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
      ∀ k, LinearIndependent ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1) := .rfl

/-- Underlying literal `SC-UB` feasibility projection from `IsMIPUBFeasible`. -/
theorem IsMIPUBFeasible.isMIPUBLiteralFeasible
    (h : IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) :
    IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z := h.1

/-- Underlying `SC-LB` feasibility projection from `IsMIPUBFeasible`. -/
theorem IsMIPUBFeasible.isMIPLBFeasible
    (h : IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) :
    IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z := h.1.1

/-- Per-decision-maker active-row linear independence projection from `IsMIPUBFeasible`. -/
theorem IsMIPUBFeasible.linearIndependent
    (h : IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) (k : K) :
    LinearIndependent ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1) := h.2 k

/-- When `0 < α` and `u k ℓ = true`, `c ℓ` lies in `strictConicHull` of the selected active rows
of decision maker `k`. -/
theorem IsMIPUBFeasible.strictConicHull_of_assign
    (h : IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z)
    (hα : 0 < α) {k : K} {ℓ : L} (hu : u k ℓ = true) :
    c ℓ ∈ LinearProgramming.strictConicHull ℝ
      (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1) := by
  rw [LinearProgramming.mem_strictConicHull_iff]
  refine ⟨fun i ↦ lam k i.1, fun i ↦ h.isMIPUBLiteralFeasible.strictPos_lam_of_true hα i.2, ?_⟩
  have hsum : ∑ i : m k, lam k i • (P.dm k).constraints i =
      ∑ i : {i // v k i = true}, lam k i.1 • (P.dm k).constraints i.1 := by
    refine sum_eq_sum_subtype_true (v k) (fun i ↦ lam k i • (P.dm k).constraints i) fun i hi ↦ ?_
    have hle : lam k i ≤ 0 := by
      have hl := h.isMIPLBFeasible.lam_le_mul_boolToReal k i
      rwa [hi, boolToReal_false, mul_zero] at hl
    simp [le_antisymm hle (h.isMIPLBFeasible.lam_nonneg k i)]
  rw [← hsum, ← transpose_mulVec_eq_sum]; exact h.isMIPLBFeasible.dualFeasible_transpose_eq hu

end UBVars

/-- Optimal objective value of the repaired upper-bound MIP `SC-UB`. -/
noncomputable def mipUBOptVal (P : ClusteringProblem K L m n) (p : ℝ≥0∞)
    (M₁ M₂ M₃ α : ℝ) : ℝ :=
  sInf {r | ∃ u v x lam c cPos cNeg z,
    IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧ mipObj P p x = r}

lemma mipUBOptVal_def (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (M₁ M₂ M₃ α : ℝ) :
    mipUBOptVal P p M₁ M₂ M₃ α = sInf {r | ∃ u v x lam c cPos cNeg z,
      IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧ mipObj P p x = r} := rfl

/-- Nonnegativity of `mipUBOptVal`. -/
theorem mipUBOptVal_nonneg (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (M₁ M₂ M₃ α : ℝ) :
    0 ≤ mipUBOptVal P p M₁ M₂ M₃ α := by
  rw [mipUBOptVal_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact mipObj_nonneg P p _

/-- The literal `SC-UB` optimal value never exceeds `mipUBOptVal` when `IsMIPUBFeasible` is
inhabited. -/
theorem mipUBLiteralOptVal_le_mipUBOptVal {P : ClusteringProblem K L m n} (p : ℝ≥0∞)
    {M₁ M₂ M₃ α : ℝ}
    (hfeas : ∃ u v x lam c cPos cNeg z, IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) :
    mipUBLiteralOptVal P p M₁ M₂ M₃ α ≤ mipUBOptVal P p M₁ M₂ M₃ α := by
  rw [mipUBLiteralOptVal_def, mipUBOptVal_def]
  obtain ⟨u, v, x, lam, c, cPos, cNeg, z, h⟩ := hfeas
  refine csInf_le_csInf ⟨0, ?_⟩ ⟨mipObj P p x, u, v, x, lam, c, cPos, cNeg, z, h, rfl⟩ ?_
  · rintro _ ⟨_, _, x', _, _, _, _, _, _, rfl⟩; exact mipObj_nonneg P p x'
  · rintro _ ⟨u', v', x', lam', c', cPos', cNeg', z', h', rfl⟩
    exact ⟨u', v', x', lam', c', cPos', cNeg', z', h'.isMIPUBLiteralFeasible, rfl⟩

/-- Optimality predicate for the repaired upper-bound MIP `SC-UB`. -/
def IsOptimalMIPUB (P : ClusteringProblem K L m n) (p : ℝ≥0∞) (M₁ M₂ M₃ α : ℝ)
    (u : K → L → Bool) (v : (k : K) → m k → Bool) (x : K → (n → ℝ))
    (lam : (k : K) → (m k → ℝ)) (c cPos cNeg : L → (n → ℝ)) (z : L → (n → Bool)) : Prop :=
  IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
    ∀ u' v' x' lam' c' cPos' cNeg' z',
      IsMIPUBFeasible P M₁ M₂ M₃ α u' v' x' lam' c' cPos' cNeg' z' → mipObj P p x ≤ mipObj P p x'

section UBOptVars
variable {P : ClusteringProblem K L m n} {p : ℝ≥0∞} {M₁ M₂ M₃ α : ℝ}
  {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
  {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}

lemma isOptimalMIPUB_def : IsOptimalMIPUB P p M₁ M₂ M₃ α u v x lam c cPos cNeg z =
    (IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
      ∀ u' v' x' lam' c' cPos' cNeg' z',
        IsMIPUBFeasible P M₁ M₂ M₃ α u' v' x' lam' c' cPos' cNeg' z' →
          mipObj P p x ≤ mipObj P p x') := rfl

@[simp, grind =]
lemma isOptimalMIPUB_iff : IsOptimalMIPUB P p M₁ M₂ M₃ α u v x lam c cPos cNeg z ↔
    IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
      ∀ u' v' x' lam' c' cPos' cNeg' z',
        IsMIPUBFeasible P M₁ M₂ M₃ α u' v' x' lam' c' cPos' cNeg' z' →
          mipObj P p x ≤ mipObj P p x' := .rfl

/-- Feasibility projection from `IsOptimalMIPUB`. -/
theorem IsOptimalMIPUB.isMIPUBFeasible
    (h : IsOptimalMIPUB P p M₁ M₂ M₃ α u v x lam c cPos cNeg z) :
    IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z := h.1

/-- Objective-optimality projection from `IsOptimalMIPUB`. -/
theorem IsOptimalMIPUB.le_mipObj (h : IsOptimalMIPUB P p M₁ M₂ M₃ α u v x lam c cPos cNeg z)
    {u' : K → L → Bool} {v' : (k : K) → m k → Bool} {x' : K → (n → ℝ)}
    {lam' : (k : K) → (m k → ℝ)} {c' cPos' cNeg' : L → (n → ℝ)} {z' : L → (n → Bool)}
    (h' : IsMIPUBFeasible P M₁ M₂ M₃ α u' v' x' lam' c' cPos' cNeg' z') :
    mipObj P p x ≤ mipObj P p x' := h.2 u' v' x' lam' c' cPos' cNeg' z' h'

/-- Characterization of `IsOptimalMIPUB` via feasibility and attaining `mipUBOptVal`. -/
theorem isOptimalMIPUB_iff_eq_mipUBOptVal :
    IsOptimalMIPUB P p M₁ M₂ M₃ α u v x lam c cPos cNeg z ↔
      IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z ∧
        mipObj P p x = mipUBOptVal P p M₁ M₂ M₃ α := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hfeas, heq⟩ ↦ ?_⟩
  · have hleast : IsLeast {r | ∃ u' v' x' lam' c' cPos' cNeg' z',
        IsMIPUBFeasible P M₁ M₂ M₃ α u' v' x' lam' c' cPos' cNeg' z' ∧ mipObj P p x' = r}
        (mipObj P p x) :=
      ⟨⟨u, v, x, lam, c, cPos, cNeg, z, h.1, rfl⟩,
        by rintro _ ⟨u', v', x', lam', c', cPos', cNeg', z', h', rfl⟩
           exact h.2 u' v' x' lam' c' cPos' cNeg' z' h'⟩
    exact hleast.csInf_eq.symm
  · refine ⟨hfeas, fun u' v' x' lam' c' cPos' cNeg' z' h' ↦ ?_⟩
    rw [heq, mipUBOptVal_def]
    refine csInf_le ⟨0, ?_⟩ ⟨u', v', x', lam', c', cPos', cNeg', z', h', rfl⟩
    rintro _ ⟨_, _, x'', _, _, _, _, _, _, rfl⟩; exact mipObj_nonneg P p x''

end UBOptVars
end MIPUBDefs

/-! ### Cluster subproblem restriction (Appendix A) -/

section Subproblem

/-- Single-cluster restriction of `P` to the subset `S : Finset K` with `Unit` cluster index. -/
def ClusteringProblem.subproblem {K L : Type*} {m : K → Type*} {n : Type*}
    (P : ClusteringProblem K L m n) (S : Finset K) :
    ClusteringProblem {k : K // k ∈ S} Unit (fun k ↦ m k.1) n :=
  ⟨fun k ↦ P.dm k.1, fun k ↦ P.observed k.1⟩

lemma ClusteringProblem.subproblem_def {K L : Type*} {m : K → Type*} {n : Type*}
    (P : ClusteringProblem K L m n) (S : Finset K) :
    P.subproblem S = ⟨fun k ↦ P.dm k.1, fun k ↦ P.observed k.1⟩ := rfl

@[simp, grind =]
lemma ClusteringProblem.subproblem_dm {K L : Type*} {m : K → Type*} {n : Type*}
    (P : ClusteringProblem K L m n) (S : Finset K) (k : {k : K // k ∈ S}) :
    (P.subproblem S).dm k = P.dm k.1 := rfl

@[simp, grind =]
lemma ClusteringProblem.subproblem_observed {K L : Type*} {m : K → Type*} {n : Type*}
    (P : ClusteringProblem K L m n) (S : Finset K) (k : {k : K // k ∈ S}) :
    (P.subproblem S).observed k = P.observed k.1 := rfl

/-- Well-posedness of `P` restricts to any cluster subproblem `P.subproblem S`. -/
theorem ClusteringProblem.IsWellPosed.subproblem {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype n] {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (S : Finset K) :
    (P.subproblem S).IsWellPosed := fun k ↦ hP.dm_isWellPosed k.1

/-- Sufficient big-$M$ parameters for `P` remain sufficient for any cluster subproblem
`P.subproblem S`. -/
theorem IsSufficientBigM.subproblem {K L : Type*} {m : K → Type*} {n : Type*}
    [∀ k, Fintype (m k)] [Fintype n] {P : ClusteringProblem K L m n} {M₁ M₂ M₃ : ℝ}
    (hM : IsSufficientBigM P M₁ M₂ M₃) (S : Finset K) :
    IsSufficientBigM (P.subproblem S) M₁ M₂ M₃ :=
  ⟨hM.pos₁, hM.pos₂, hM.pos₃, hM.2.2.2.1,
    fun _k _I _c _y hli hc hy0 hyOut hyc i ↦ hM.dual_le hli hc hy0 hyOut hyc i,
    fun _k _x i hx ↦ hM.slack_le hx i⟩

end Subproblem

end OptimalityClustering

end Papers.arxiv_2107_05351
