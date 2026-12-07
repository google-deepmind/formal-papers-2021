module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Hung Hubert Tsai, Martin Q. Ma, Muqiao
   Yang, Han Zhao, Louis-Philippe Morency, Ruslan Salakhutdinov, "Self-supervised Representation
   Learning with Relative Predictive Coding", arXiv:2103.11275 (v3),
   https://arxiv.org/abs/2103.11275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11275.LocalizedEmpiricalProcess

import Papers.arxiv_2103_11275.ConsistencyBounds

/-!
# Non-Asymptotic Second-Moment Linearization Bound for Relative Predictive Coding

Non-asymptotic `O(1 / min(n, m)²)` second-moment linearization bound for the supremum Relative
Predictive Coding estimator `Ĵ^{m,n}_{RPC} - Ĵ^{m,n}_{RPC,θStar}` via multiscale dyadic shell
peeling (`arXiv:2103.11275v3`), together with `MemLp 2` integrability bounds for the supremum
and fixed-critic empirical scores.

## Main declarations

- `Papers.arxiv_2103_11275.memLp_two_rpcEmpiricalScore`,
  `Papers.arxiv_2103_11275.memLp_two_jRPCEmpirical`:
  `MemLp 2` integrability under `rpcSampleMeasure n m P_XY` for fixed-critic and supremum
  empirical RPC scores over bounded compact continuous critic families.
- `Papers.arxiv_2103_11275.integral_sq_jRPCEmpirical_sub_optimal_le`:
  `O(1 / min(n, m)²)` second-moment linearization bound for
  `jRPCEmpirical - rpcEmpiricalScore (F θStar)` under compactness, parameter smoothness,
  well-specification `F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY`, and
  quadratic `L²(P_X ⊗ P_Y)` identifiability.

## Source correspondence

- `sections/proofs/proof_prop2_asymp.tex` (``, ``) in
  `arXiv:2103.11275v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11275

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Second-Moment Integrability and Shell-Peeling Elementary Lemmas -/

section Helpers

private lemma abs_posQuadTerm_le_bound {α β γ u : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-α / γ) (1 / β)) :
    |posQuadTerm β u| ≤ max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) := by
  have hmem := posQuadTerm_mem_Icc hα hβ hγ hu
  have hlo : -((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) ≤ posQuadTerm β u := by
    rw [neg_div] at hmem; exact hmem.1
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans hlo, hmem.2.trans (le_max_right _ _)⟩

private lemma abs_negQuadTerm_le_bound {α β γ u : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-α / γ) (1 / β)) :
    |negQuadTerm α γ u| ≤ max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)) := by
  have hmem := negQuadTerm_mem_Icc hα hβ hγ hu
  have hlo : -(α ^ 2 / (2 * γ)) ≤ negQuadTerm α γ u := by
    rw [neg_div] at hmem; exact hmem.1
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans hlo, hmem.2.trans (le_max_right _ _)⟩

private lemma abs_rpcEmpiricalScore_le_bound {𝒳 𝒴 : Type*} {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 < β) (hγ : 0 < γ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) {f : 𝒳 × 𝒴 → ℝ}
    (hf_bdd : ∀ z, f z ∈ Set.Icc (-α / γ) (1 / β)) :
    |rpcEmpiricalScore α β γ s.1 s.2 f| ≤
      max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) +
        max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [rpcEmpiricalScore_eq_quadTerms]
  have hpos_b : |(n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (f (s.1 i))| ≤
      max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, posQuadTerm β (f (s.1 i))|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |posQuadTerm β (f (s.1 i))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n,
            max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            abs_posQuadTerm_le_bound hα hβ hγ (hf_bdd (s.1 i))) (by positivity)
      _ = max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have hneg_b : |(m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (f (s.2 j))| ≤
      max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (m : ℝ)⁻¹ * |∑ j : Fin m, negQuadTerm α γ (f (s.2 j))|
        ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |negQuadTerm α γ (f (s.2 j))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m,
            max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            abs_negQuadTerm_le_bound hα hβ hγ (hf_bdd (s.2 j))) (by positivity)
      _ = max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  exact (abs_sub _ _).trans (add_le_add hpos_b hneg_b)

/-- Any bounded measurable critic `f : 𝒳 × 𝒴 → ℝ` valued in `[-α / γ, 1 / β]` yields a
`MemLp 2` empirical RPC score under `rpcSampleMeasure n m P_XY`. -/
theorem memLp_two_rpcEmpiricalScore {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] {f : 𝒳 × 𝒴 → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ z, f z ∈ Set.Icc (-α / γ) (1 / β))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    MemLp (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦ rpcEmpiricalScore α β γ s.1 s.2 f) 2
      (rpcSampleMeasure n m P_XY) := by
  have hm_emp : Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      rpcEmpiricalScore α β γ s.1 s.2 f) := by
    simp only [rpcEmpiricalScore_def]; fun_prop
  set B_tot : ℝ := max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) +
    max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2))
  refine MemLp.of_bound hm_emp.aestronglyMeasurable B_tot (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_rpcEmpiricalScore_le_bound hα hβ hγ hn hm s hf_bdd

/-- On a compact nonempty metric parameter space with a bounded smooth critic family valued in
`[-α / γ, 1 / β]`, the supremum estimator `jRPCEmpirical` is `MemLp 2` under
`rpcSampleMeasure n m P_XY`. -/
theorem memLp_two_jRPCEmpirical {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    MemLp (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      jRPCEmpirical α β γ Θ F s.1 s.2) 2 (rpcSampleMeasure n m P_XY) := by
  have hm_j := measurable_jRPCEmpirical hα hβ.le hγ.le hρ hΘ_comp hΘ_ne hBounded hSmooth n m
  set B_tot : ℝ := max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) +
    max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2))
  refine MemLp.of_bound hm_j.aestronglyMeasurable B_tot (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, jRPCEmpirical_def, abs_le]
  have hpt : ∀ θ ∈ Θ, |rpcEmpiricalScore α β γ s.1 s.2 (F θ)| ≤ B_tot := fun θ hθ ↦
    abs_rpcEmpiricalScore_le_bound hα hβ hγ hn hm s (isBoundedCriticFamily_iff.mp hBounded θ hθ).2
  refine ⟨?_, csSup_le (hΘ_ne.image _) fun _ ⟨θ, hθ, h_eq⟩ ↦ h_eq ▸ (abs_le.mp (hpt θ hθ)).2⟩
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
  exact (abs_le.mp (hpt θ₀ hθ₀)).1.trans (le_csSup ⟨B_tot, fun _ ⟨θ, hθ, h_eq⟩ ↦
    h_eq ▸ (abs_le.mp (hpt θ hθ)).2⟩ ⟨θ₀, hθ₀, rfl⟩)

private lemma exists_shell_index {r₀ R_max : ℝ} (hr₀ : 0 < r₀) :
    ∀ {x : ℝ}, 0 ≤ x → x ≤ R_max →
      ∃ m ∈ Finset.range (⌈R_max / r₀⌉₊ + 1),
        x ≤ (2 : ℝ) ^ m * r₀ ∧ (m = 0 ∨ (2 : ℝ) ^ (m - 1) * r₀ < x) := by
  set K := ⌈R_max / r₀⌉₊
  suffices hstep : ∀ k : ℕ, ∀ {x : ℝ}, x ≤ (2 : ℝ) ^ k * r₀ →
      ∃ m ≤ k, x ≤ (2 : ℝ) ^ m * r₀ ∧ (m = 0 ∨ (2 : ℝ) ^ (m - 1) * r₀ < x) by
    intro x _ hxR
    have hxK : x ≤ (2 : ℝ) ^ K * r₀ := by
      have h1 : x / r₀ ≤ (K : ℝ) :=
        (div_le_div_of_nonneg_right hxR hr₀.le).trans (Nat.le_ceil (R_max / r₀))
      have h2 : (K : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
      exact (div_le_iff₀ hr₀).mp (h1.trans h2)
    obtain ⟨m, hmK, hmx, hlow⟩ := hstep K hxK
    exact ⟨m, Finset.mem_range.mpr (by omega), hmx, hlow⟩
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨0, le_rfl, hx, Or.inl rfl⟩
  | succ j ih =>
    intro x hx
    by_cases hle : x ≤ (2 : ℝ) ^ j * r₀
    · obtain ⟨m, hmj, hmx, hlow⟩ := ih hle
      exact ⟨m, by omega, hmx, hlow⟩
    · exact ⟨j + 1, le_rfl, hx, Or.inr (lt_of_not_ge hle)⟩

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (E : ι → Set Ω) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le (E a) (⋃ i ∈ s, E i)).trans (add_le_add le_rfl ih)

private lemma nat_add_one_le_four_pow (m : ℕ) : m + 1 ≤ 4 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    calc k + 1 + 1 ≤ 4 * (k + 1) := by omega
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1) := by rw [pow_succ']

private lemma sum_geom_lt_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, q ^ m ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [geom_sum_eq hq1.ne]
  have hpow : 0 ≤ q ^ N := pow_nonneg hq0 N
  have hrew : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    field_simp [h1q.ne', (sub_neg.mpr hq1).ne]; ring
  rw [hrew, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1q.le)).trans_eq (one_mul _)

private lemma sum_arith_geom_lt_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * q ^ k ≤ ((1 - q) ^ 2)⁻¹ := by
  have h1q : 0 < (1 - q) ^ 2 := sq_pos_of_pos (sub_pos.mpr hq1)
  have hid : (1 - q) ^ 2 * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * q ^ k =
      1 - q ^ K * (1 + (K : ℝ) * (1 - q)) := by
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have hrem : 0 ≤ q ^ K * (1 + (K : ℝ) * (1 - q)) :=
    mul_nonneg (pow_nonneg hq0 K) (add_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hq1.le)))
  have hmul : (1 - q) ^ 2 * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * q ^ k ≤ 1 := by linarith
  have hdiv : ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * q ^ k ≤ 1 / (1 - q) ^ 2 :=
    (le_div_iff₀' h1q).mpr hmul
  simpa only [one_div] using hdiv

private lemma add_sum_linear_eq_sq (M : ℝ) (m : ℕ) :
    M ^ 2 + ∑ k ∈ Finset.range m, (2 * (M + (k : ℝ)) + 1) = (M + (m : ℝ)) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    push_cast; ring

private lemma sq_le_add_sum_indicator {M y : ℝ} (hM : 1 ≤ M) (hy0 : 0 ≤ y) {K : ℕ}
    (hyK : y ≤ (K : ℝ)) :
    y ^ 2 ≤ M ^ 2 +
      ∑ k ∈ Finset.range K, (2 * (M + (k : ℝ)) + 1) * (if M + (k : ℝ) ≤ y then 1 else 0) := by
  by_cases hyM : y < M
  · have hsq : y ^ 2 ≤ M ^ 2 := (sq_le_sq₀ hy0 (by linarith)).mpr hyM.le
    have hsum : 0 ≤ ∑ k ∈ Finset.range K,
        (2 * (M + (k : ℝ)) + 1) * (if M + (k : ℝ) ≤ y then 1 else 0) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    linarith
  · push Not at hyM
    set k₀ := ⌊y - M⌋₊
    have hk₀_lt : k₀ < K := (Nat.floor_lt (by linarith)).mpr (by linarith)
    have hsub : Finset.range (k₀ + 1) ⊆ Finset.range K := Finset.range_mono (by omega)
    have hsum_ge : ∑ k ∈ Finset.range (k₀ + 1),
          (2 * (M + (k : ℝ)) + 1) * (if M + (k : ℝ) ≤ y then 1 else 0) ≤
        ∑ k ∈ Finset.range K,
          (2 * (M + (k : ℝ)) + 1) * (if M + (k : ℝ) ≤ y then 1 else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    have hsum_eq : ∑ k ∈ Finset.range (k₀ + 1),
          (2 * (M + (k : ℝ)) + 1) * (if M + (k : ℝ) ≤ y then 1 else 0) =
        ∑ k ∈ Finset.range (k₀ + 1), (2 * (M + (k : ℝ)) + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : ℝ) ≤ (k₀ : ℝ) :=
        Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hk₀_le : (k₀ : ℝ) ≤ y - M := Nat.floor_le (by linarith)
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith))), mul_one]
    have hy_lt : y ≤ M + ((k₀ + 1 : ℕ) : ℝ) := by
      have := (Nat.lt_floor_add_one (y - M)).le
      push_cast; linarith
    have hy_sq : y ^ 2 ≤ (M + ((k₀ + 1 : ℕ) : ℝ)) ^ 2 :=
      (sq_le_sq₀ hy0 (by positivity)).mpr hy_lt
    linarith [add_sum_linear_eq_sq M (k₀ + 1)]

end Helpers

/-! ### 2. Factored Dyadic Shell-Peeling Measure Bounds -/

section ShellPeeling

private lemma bddAbove_empProc_diff_on_ball {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [NormedAddCommGroup E]
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] {α β γ ρ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {Θ : Set E} (hΘ : IsCompact Θ) {θStar : E}
    {F : E → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ) {n m : ℕ}
    (s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) (r : ℝ) :
    BddAbove ((fun q : Θ ↦
      (rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1)) -
        (rpcEmpiricalScore α β γ s.1 s.2 (F θStar) -
          rpcPopulationScore α β γ P_XY (F θStar))) '' {q : Θ | dist q.1 θStar ≤ r}) := by
  have hcont := (continuousOn_rpcEmpiricalScore hα hβ hγ hBounded hSmooth s.1 s.2).sub
    (continuousOn_rpcPopulationScore hα hβ hγ P_XY hBounded hSmooth)
  have hK_comp : IsCompact {q : Θ | dist q.1 θStar ≤ r} :=
    have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ
    isCompact_univ.of_isClosed_subset
      (isClosed_le ((continuous_subtype_val).dist continuous_const) continuous_const)
      (Set.subset_univ _)
  have hcont_sub : ContinuousOn (fun q : Θ ↦
      (rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1)) -
        (rpcEmpiricalScore α β γ s.1 s.2 (F θStar) -
          rpcPopulationScore α β γ P_XY (F θStar))) {q : Θ | dist q.1 θStar ≤ r} :=
    (hcont.comp continuous_subtype_val.continuousOn fun _ _ ↦ Subtype.coe_prop _).sub
      continuousOn_const
  exact hK_comp.bddAbove_image hcont_sub

private lemma shellPeel_zero_le {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {α β γ ρ κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ)
    {Θ : Set E} (hΘ : IsCompact Θ) {θStar : E} (hθStar : θStar ∈ Θ)
    {F : E → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ)
    (hSpec : F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY)
    (hIdent : ∀ θ ∈ Θ, κ * dist θ θStar ^ 2 ≤ ∫ z, (F θ z - F θStar z) ^ 2 ∂marginalProd P_XY)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {t : ℝ}
    (ht_c₀ : γ * κ / 2 ≤ t)
    (ht_Csup : 4 * rpcLocalizedSupConst α β γ ρ (Module.finrank ℝ E) ≤ t) :
    let n' : ℝ := (min n m : ℝ)
    let σ_base : ℝ := rpcEmpDiffSigma α β γ ρ
    let c₀ : ℝ := γ * κ / 2
    let c_tail : ℝ := min c₀ (c₀ ^ 2) / (128 * σ_base ^ 2)
    ∃ E₀ : Set ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)),
      MeasurableSet E₀ ∧
      {s | ∃ q : Θ, dist q.1 θStar ≤ 1 / √n' ∧
          t / n' ≤ rpcEmpiricalScore α β γ s.1 s.2 (F q.1) -
            rpcEmpiricalScore α β γ s.1 s.2 (F θStar)} ⊆ E₀ ∧
      (rpcSampleMeasure n m P_XY).real E₀ ≤ Real.exp (-c_tail * t) := by
  intro n' σ_base c₀ c_tail
  set μ := rpcSampleMeasure n m P_XY
  set C_sup : ℝ := rpcLocalizedSupConst α β γ ρ (Module.finrank ℝ E)
  have hσ_pos : 0 < σ_base := rpcEmpDiffSigma_pos hα hβ hγ hρ
  have hc₀_pos : 0 < c₀ := by positivity
  have hctail_le : c_tail ≤ c₀ / (128 * σ_base ^ 2) :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn'_pos : 0 < n' := lt_min hn_pos hm_pos
  set r₀ : ℝ := 1 / √n'
  have hr₀_pos : 0 < r₀ := by positivity
  obtain ⟨hSup_meas, _, hExp_le, hTail⟩ := localized_rpcEmpiricalProcess_bounds (P_XY := P_XY)
    hα hβ hγ hρ hΘ hθStar hBounded hSmooth hn hm hr₀_pos
  set u₀ : ℝ := t / n' - C_sup * r₀ / √n'
  have hr₀_eq : C_sup * r₀ / √n' = C_sup / n' := by
    dsimp only [r₀]; rw [mul_one_div, div_div, Real.mul_self_sqrt hn'_pos.le]
  have ht0 : 0 ≤ t := le_trans hc₀_pos.le ht_c₀
  have hCsup_pos : 0 < C_sup := rpcLocalizedSupConst_pos hα hβ hγ hρ (Module.finrank ℝ E)
  have hu₀_ge : t / (2 * n') ≤ u₀ := by
    have h1 : C_sup / n' ≤ t / (2 * n') := by
      have h2t : 2 * C_sup ≤ t := by linarith only [ht_Csup, hCsup_pos]
      rw [div_le_div_iff₀ hn'_pos (by positivity)]
      nlinarith only [h2t, hn'_pos]
    have h2 : C_sup * r₀ / √n' ≤ t / (2 * n') := hr₀_eq.symm ▸ h1
    have h3 : t / n' - t / (2 * n') = t / (2 * n') := by field_simp [hn'_pos.ne']; ring
    dsimp only [u₀]; linarith only [h2, h3]
  have hu₀_pos : 0 ≤ u₀ := le_trans (div_nonneg ht0 (by positivity)) hu₀_ge
  let K₀ : Set Θ := {q : Θ | dist q.1 θStar ≤ r₀}
  let Sup₀ : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ := fun s ↦
    sSup ((fun q : Θ ↦
      (rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1)) -
        (rpcEmpiricalScore α β γ s.1 s.2 (F θStar) -
          rpcPopulationScore α β γ P_XY (F θStar))) '' K₀)
  refine ⟨{s | u₀ ≤ Sup₀ s - ∫ s', Sup₀ s' ∂μ},
    measurableSet_le measurable_const (hSup_meas.sub measurable_const), ?_, ?_⟩
  · intro s ⟨q, hq_le, hscore_ge⟩
    have hcurv := rpcPopulationScore_curv_of_ident hac hα hβ hγ hθStar hBounded hSpec hIdent q.2
    have hpop_nn : 0 ≤ rpcPopulationScore α β γ P_XY (F θStar) -
        rpcPopulationScore α β γ P_XY (F q.1) :=
      le_trans (by positivity) hcurv
    have he_ge : t / n' ≤
        (rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1)) -
          (rpcEmpiricalScore α β γ s.1 s.2 (F θStar) -
            rpcPopulationScore α β γ P_XY (F θStar)) := by
      linarith only [hscore_ge, hpop_nn]
    have hbdd := bddAbove_empProc_diff_on_ball P_XY hα.le hβ.le hγ.le hΘ
      (θStar := θStar) hBounded hSmooth s r₀
    have hsup_ge : t / n' ≤ Sup₀ s := he_ge.trans (le_csSup hbdd ⟨q, hq_le, rfl⟩)
    dsimp only [Set.mem_ofPred_eq, u₀]
    linarith only [hsup_ge, hExp_le]
  · refine (hTail u₀ hu₀_pos).trans (Real.exp_le_exp.mpr ?_)
    have hsq : (t / (2 * n')) ^ 2 ≤ u₀ ^ 2 :=
      (sq_le_sq₀ (div_nonneg ht0 (by positivity)) hu₀_pos).mpr hu₀_ge
    have hr0_sq : r₀ ^ 2 = 1 / n' := by
      dsimp only [r₀]; rw [div_pow, one_pow, Real.sq_sqrt hn'_pos.le]
    have he1 : -(u₀ ^ 2 * n' / (8 * σ_base ^ 2 * r₀ ^ 2)) ≤
        -((t / (2 * n')) ^ 2 * n' / (8 * σ_base ^ 2 * (1 / n'))) := by
      rw [← hr0_sq]
      exact neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq hn'_pos.le) (by positivity))
    have hsimp : -((t / (2 * n')) ^ 2 * n' / (8 * σ_base ^ 2 * (1 / n'))) =
        -(t ^ 2 / (32 * σ_base ^ 2)) := by
      field_simp [hn'_pos.ne', hσ_pos.ne']; ring
    have hcomp_t : c_tail * t ≤ t ^ 2 / (32 * σ_base ^ 2) := by
      have h1 : c_tail * t ≤ (c₀ / (128 * σ_base ^ 2)) * t :=
        mul_le_mul_of_nonneg_right hctail_le ht0
      have h2 : (c₀ / (128 * σ_base ^ 2)) * t ≤ t ^ 2 / (32 * σ_base ^ 2) := by
        rw [show (c₀ / (128 * σ_base ^ 2)) * t = c₀ * t / (128 * σ_base ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hc₀_le : c₀ ≤ t := ht_c₀
        have h_mul : c₀ * t ≤ 4 * t ^ 2 := by nlinarith only [hc₀_le, ht0]
        nlinarith only [h_mul, sq_nonneg σ_base]
      linarith only [h1, h2]
    have hgoal : -(u₀ ^ 2 * n' / (8 * σ_base ^ 2 * r₀ ^ 2)) ≤ -(c_tail * t) := by
      linarith only [he1, hsimp, hcomp_t]
    simpa only [n', σ_base, neg_mul, neg_div] using hgoal

private lemma shellPeel_succ_le {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {α β γ ρ κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ)
    {Θ : Set E} (hΘ : IsCompact Θ) {θStar : E} (hθStar : θStar ∈ Θ)
    {F : E → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ)
    (hSpec : F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY)
    (hIdent : ∀ θ ∈ Θ, κ * dist θ θStar ^ 2 ≤ ∫ z, (F θ z - F θStar z) ^ 2 ∂marginalProd P_XY)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {t : ℝ} (ht_ge1 : 1 ≤ t)
    (ht_Csup_sq : 8 * (rpcLocalizedSupConst α β γ ρ (Module.finrank ℝ E)) ^ 2 / (γ * κ / 2) ≤ t)
    {m_idx : ℕ} (hm_pos_idx : 0 < m_idx) :
    let n' : ℝ := (min n m : ℝ)
    let σ_base : ℝ := rpcEmpDiffSigma α β γ ρ
    let c₀ : ℝ := γ * κ / 2
    let c_tail : ℝ := min c₀ (c₀ ^ 2) / (128 * σ_base ^ 2)
    let q_tail : ℝ := Real.exp (-c_tail)
    ∃ E_m : Set ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)),
      MeasurableSet E_m ∧
      {s | ∃ q : Θ, dist q.1 θStar ≤ (2 : ℝ) ^ m_idx * (1 / √n') ∧
          (2 : ℝ) ^ (m_idx - 1) * (1 / √n') < dist q.1 θStar ∧
          t / n' ≤ rpcEmpiricalScore α β γ s.1 s.2 (F q.1) -
            rpcEmpiricalScore α β γ s.1 s.2 (F θStar)} ⊆ E_m ∧
      (rpcSampleMeasure n m P_XY).real E_m ≤ Real.exp (-c_tail * t) * q_tail ^ m_idx := by
  intro n' σ_base c₀ c_tail q_tail
  rcases Nat.exists_eq_succ_of_ne_zero hm_pos_idx.ne' with ⟨k, rfl⟩
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  set μ := rpcSampleMeasure n m P_XY
  set C_sup : ℝ := rpcLocalizedSupConst α β γ ρ (Module.finrank ℝ E)
  have hσ_pos : 0 < σ_base := rpcEmpDiffSigma_pos hα hβ hγ hρ
  have hc₀_pos : 0 < c₀ := by positivity
  have hctail_le_c0 : c_tail ≤ c₀ / (128 * σ_base ^ 2) :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hctail_le_c0_sq : c_tail ≤ c₀ ^ 2 / (128 * σ_base ^ 2) :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn'_pos : 0 < n' := lt_min hn_pos hm_pos
  set r₀ : ℝ := 1 / √n'
  set r_m : ℝ := (2 : ℝ) ^ (k + 1) * r₀
  set r_prev : ℝ := (2 : ℝ) ^ k * r₀
  have hr_m_pos : 0 < r_m := by positivity
  have hr_m_eq : r_m = 2 * r_prev := by dsimp only [r_m, r_prev]; rw [pow_succ]; ring
  set x : ℝ := (2 : ℝ) ^ k
  have hx_pos : (0 : ℝ) < x := by positivity
  have hr_prev_x : r_prev = x / √n' := by dsimp only [r_prev, r₀, x]; ring
  set gap : ℝ := t / n' + c₀ * r_prev ^ 2
  have hgap_pos : 0 < gap := by positivity
  set u_m : ℝ := gap - C_sup * r_m / √n'
  have hu_m_ge : gap / 2 ≤ u_m := by
    have hrew : 2 * (C_sup * r_m / √n') = 4 * C_sup * r_prev / √n' := by rw [hr_m_eq]; ring
    have hdiff_nn : 0 ≤ c₀ * (gap - 4 * C_sup * r_prev / √n') := by
      have hid : c₀ * (gap - 4 * C_sup * r_prev / √n') =
          (c₀ * r_prev - 2 * C_sup / √n') ^ 2 + (c₀ * t - 4 * C_sup ^ 2) / n' := by
        have hsn_sq : √n' ^ 2 = n' := Real.sq_sqrt hn'_pos.le
        have hsq_exp : (c₀ * r_prev - 2 * C_sup / √n') ^ 2 =
            c₀ ^ 2 * r_prev ^ 2 - 4 * c₀ * C_sup * r_prev / √n' + 4 * C_sup ^ 2 / n' := by
          rw [sub_sq, div_pow, hsn_sq]; ring
        dsimp only [gap]; rw [hsq_exp]; ring
      rw [hid]
      have h1' : 8 * C_sup ^ 2 ≤ c₀ * t := (div_le_iff₀' hc₀_pos).mp ht_Csup_sq
      have hct : 4 * C_sup ^ 2 ≤ c₀ * t := by nlinarith only [h1', sq_nonneg C_sup]
      exact add_nonneg (sq_nonneg _) (div_nonneg (by linarith only [hct]) hn'_pos.le)
    have hgnn : 0 ≤ gap - 4 * C_sup * r_prev / √n' := nonneg_of_mul_nonneg_right hdiff_nn hc₀_pos
    dsimp only [u_m]; linarith only [hrew, hgnn]
  have hu_m_pos : 0 ≤ u_m := le_trans (by positivity) hu_m_ge
  obtain ⟨hSup_meas, _, hExp_le, hTail⟩ := localized_rpcEmpiricalProcess_bounds (P_XY := P_XY)
    hα hβ hγ hρ hΘ hθStar hBounded hSmooth hn hm hr_m_pos
  let K_m : Set Θ := {q : Θ | dist q.1 θStar ≤ r_m}
  let Sup_m : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ := fun s ↦
    sSup ((fun q : Θ ↦
      (rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1)) -
        (rpcEmpiricalScore α β γ s.1 s.2 (F θStar) -
          rpcPopulationScore α β γ P_XY (F θStar))) '' K_m)
  refine ⟨{s | u_m ≤ Sup_m s - ∫ s', Sup_m s' ∂μ},
    measurableSet_le measurable_const (hSup_meas.sub measurable_const), ?_, ?_⟩
  · intro s ⟨q, hq_le, hq_gt, hscore_ge⟩
    have hcurv := rpcPopulationScore_curv_of_ident hac hα hβ hγ hθStar hBounded hSpec hIdent q.2
    have hsq : r_prev ^ 2 ≤ dist q.1 θStar ^ 2 :=
      (sq_le_sq₀ (by positivity) dist_nonneg).mpr hq_gt.le
    have hpop_ge : c₀ * r_prev ^ 2 ≤ rpcPopulationScore α β γ P_XY (F θStar) -
        rpcPopulationScore α β γ P_XY (F q.1) := by
      have hmul := mul_le_mul_of_nonneg_left hsq hc₀_pos.le
      dsimp only [c₀] at *; linarith only [hcurv, hmul]
    have he_ge : gap ≤
        (rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1)) -
          (rpcEmpiricalScore α β γ s.1 s.2 (F θStar) -
            rpcPopulationScore α β γ P_XY (F θStar)) := by
      dsimp only [gap]; linarith only [hscore_ge, hpop_ge]
    have hbdd := bddAbove_empProc_diff_on_ball P_XY hα.le hβ.le hγ.le hΘ
      (θStar := θStar) hBounded hSmooth s r_m
    have hsup_ge : gap ≤ Sup_m s := he_ge.trans (le_csSup hbdd ⟨q, hq_le, rfl⟩)
    dsimp only [Set.mem_ofPred_eq, u_m]
    linarith only [hsup_ge, hExp_le]
  · refine (hTail u_m hu_m_pos).trans ?_
    have hqpow : Real.exp (-c_tail * t) * q_tail ^ (k + 1) =
        Real.exp (-c_tail * t - c_tail * ((k + 1 : ℕ) : ℝ)) := by
      dsimp only [q_tail]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hqpow, Real.exp_le_exp]
    have hsq : (gap / 2) ^ 2 ≤ u_m ^ 2 := (sq_le_sq₀ (by positivity) hu_m_pos).mpr hu_m_ge
    have he1 : -(u_m ^ 2 * n' / (8 * σ_base ^ 2 * r_m ^ 2)) ≤
        -((gap / 2) ^ 2 * n' / (8 * σ_base ^ 2 * r_m ^ 2)) :=
      neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq hn'_pos.le) (by positivity))
    have hr_m_x : r_m = 2 * x / √n' := by rw [hr_m_eq, hr_prev_x]; ring
    have hgap_x : gap = (t + c₀ * x ^ 2) / n' := by
      dsimp only [gap]; rw [hr_prev_x, div_pow, Real.sq_sqrt hn'_pos.le]; ring
    have hsimp : (gap / 2) ^ 2 * n' / (8 * σ_base ^ 2 * r_m ^ 2) =
        ((t + c₀ * x ^ 2) ^ 2 / x ^ 2) / (128 * σ_base ^ 2) := by
      have hn_eq : √n' ^ 2 = n' := Real.sq_sqrt hn'_pos.le
      rw [hgap_x, hr_m_x]
      field_simp [hn'_pos.ne', hσ_pos.ne', hx_pos.ne', (Real.sqrt_pos.mpr hn'_pos).ne']
      rw [hn_eq]; ring
    have hk_le_x2 : ((k + 1 : ℕ) : ℝ) ≤ x ^ 2 := by
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by
        exact_mod_cast nat_add_one_le_four_pow k
      have hpow4 : ((4 ^ k : ℕ) : ℝ) = x ^ 2 := by
        dsimp only [x]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith only [hcast, hpow4]
    have hnum : c₀ * t + c₀ ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ (t + c₀ * x ^ 2) ^ 2 / x ^ 2 := by
      have h1 : (t + c₀ * x ^ 2) ^ 2 / x ^ 2 = t ^ 2 / x ^ 2 + 2 * c₀ * t + c₀ ^ 2 * x ^ 2 := by
        field_simp [hx_pos.ne']; ring
      have ht_nn : 0 ≤ t ^ 2 / x ^ 2 := by positivity
      have h2ct : c₀ * t ≤ 2 * c₀ * t := by nlinarith only [hc₀_pos, ht_ge1]
      have h3m : c₀ ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ c₀ ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_left hk_le_x2 (sq_nonneg c₀)
      linarith only [h1, ht_nn, h2ct, h3m]
    have hlow : c_tail * t + c_tail * ((k + 1 : ℕ) : ℝ) ≤
        ((t + c₀ * x ^ 2) ^ 2 / x ^ 2) / (128 * σ_base ^ 2) := by
      have ha : c_tail * t ≤ c₀ * t / (128 * σ_base ^ 2) := by
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hctail_le_c0 (by linarith only [ht_ge1])
      have hb : c_tail * ((k + 1 : ℕ) : ℝ) ≤ c₀ ^ 2 * ((k + 1 : ℕ) : ℝ) / (128 * σ_base ^ 2) := by
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hctail_le_c0_sq (Nat.cast_nonneg _)
      have hc : (c₀ * t + c₀ ^ 2 * ((k + 1 : ℕ) : ℝ)) / (128 * σ_base ^ 2) ≤
          ((t + c₀ * x ^ 2) ^ 2 / x ^ 2) / (128 * σ_base ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have hsplit : (c₀ * t + c₀ ^ 2 * ((k + 1 : ℕ) : ℝ)) / (128 * σ_base ^ 2) =
          c₀ * t / (128 * σ_base ^ 2) + c₀ ^ 2 * ((k + 1 : ℕ) : ℝ) / (128 * σ_base ^ 2) := by
        ring
      linarith only [ha, hb, hc, hsplit]
    have hgoal : -(u_m ^ 2 * n' / (8 * σ_base ^ 2 * r_m ^ 2)) ≤
        -c_tail * t - c_tail * ((k + 1 : ℕ) : ℝ) := by
      linarith only [he1, hsimp, hlow]
    simpa only [n', σ_base, neg_mul, neg_div] using hgoal

end ShellPeeling

/-! ### 3. Main Second-Moment Linearization Theorem (``) -/

section SecondMomentLinearization

/-- **Non-Asymptotic Second-Moment Linearization Bound (``).**
On a finite-dimensional real normed space `E`, if `Θ ⊆ E` is compact, `θStar ∈ Θ` is
well-specified (`F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY`), `F` is uniformly
bounded in `[-α / γ, 1 / β]` and `ρ`-Lipschitz on `Θ`, and `F` satisfies quadratic
`L²(P_X ⊗ P_Y)` identifiability with constant `κ > 0`, then there exists `C > 0` independent of
`n, m` such that `𝔼[(jRPCEmpirical - rpcEmpiricalScore (F θStar))²] ≤ C / (min n m)²` for all
`n, m > 0`. -/
theorem integral_sq_jRPCEmpirical_sub_optimal_le {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {α β γ ρ κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ)
    {Θ : Set E} (hΘ : IsCompact Θ) {θStar : E} (hθStar : θStar ∈ Θ)
    {F : E → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ)
    (hSpec : F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY)
    (hIdent : ∀ θ ∈ Θ, κ * dist θ θStar ^ 2 ≤ ∫ z, (F θ z - F θStar z) ^ 2 ∂marginalProd P_XY) :
    ∃ C > 0, ∀ {n m : ℕ}, 0 < n → 0 < m →
      ∫ s, (jRPCEmpirical α β γ Θ F s.1 s.2 - rpcEmpiricalScore α β γ s.1 s.2 (F θStar)) ^ 2
          ∂rpcSampleMeasure n m P_XY ≤
        C / (min n m : ℝ) ^ 2 := by
  set σ_base : ℝ := rpcEmpDiffSigma α β γ ρ
  have hσ_pos : 0 < σ_base := rpcEmpDiffSigma_pos hα hβ hγ hρ
  set C_sup : ℝ := rpcLocalizedSupConst α β γ ρ (Module.finrank ℝ E)
  have hCsup_pos : 0 < C_sup := rpcLocalizedSupConst_pos hα hβ hγ hρ (Module.finrank ℝ E)
  set c₀ : ℝ := γ * κ / 2
  have hc₀_pos : 0 < c₀ := by positivity
  set M_thresh : ℝ := max 1 (max c₀ (max (4 * C_sup) (8 * C_sup ^ 2 / c₀)))
  have hM_ge1 : 1 ≤ M_thresh := le_max_left _ _
  have hM_c₀ : c₀ ≤ M_thresh := (le_max_left _ _).trans (le_max_right _ _)
  have hM_Csup : 4 * C_sup ≤ M_thresh :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM_Csup_sq : 8 * C_sup ^ 2 / c₀ ≤ M_thresh :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set c_tail : ℝ := min c₀ (c₀ ^ 2) / (128 * σ_base ^ 2)
  have hctail_pos : 0 < c_tail := by positivity
  set q_tail : ℝ := Real.exp (-c_tail)
  have hq0 : 0 ≤ q_tail := (Real.exp_pos _).le
  have hq1 : q_tail < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set C_prob : ℝ := (1 - q_tail)⁻¹
  set C_tot : ℝ := M_thresh ^ 2 + (2 * M_thresh + 1) * C_prob * ((1 - q_tail) ^ 2)⁻¹ + 1
  have hCtot_pos : 0 < C_tot := by
    have : 0 < C_prob := inv_pos.mpr (sub_pos.mpr hq1)
    have : 0 < ((1 - q_tail) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hq1))
    positivity
  obtain ⟨R_Θ_raw, hR_Θ_raw⟩ := hΘ.isBounded.subset_closedBall θStar
  set R_Θ : ℝ := max 1 R_Θ_raw
  have hR_Θ_pos : 0 < R_Θ := by positivity
  have hΘ_ball : ∀ q : Θ, dist q.1 θStar ≤ R_Θ := fun q ↦
    (Metric.mem_closedBall.mp (hR_Θ_raw q.2)).trans (le_max_right _ _)
  refine ⟨C_tot, hCtot_pos, fun {n m} hn hm ↦ ?_⟩
  set μ := rpcSampleMeasure n m P_XY
  set n' : ℝ := (min n m : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn'_pos : 0 < n' := lt_min hn_pos hm_pos
  set L_lip : ℝ := rpcIncrementConst α β γ (-α / γ) (1 / β) ρ
  have hLlip_nn : 0 ≤ L_lip :=
    (rpcIncrementConst_pos hα hβ hγ hρ (cL := -α / γ) (cU := 1 / β)).le
  set Y : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ := fun s ↦
    n' * (jRPCEmpirical α β γ Θ F s.1 s.2 - rpcEmpiricalScore α β γ s.1 s.2 (F θStar))
  have hF_meas := (isBoundedCriticFamily_iff.mp hBounded θStar hθStar).1
  have hscore_meas : Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      rpcEmpiricalScore α β γ s.1 s.2 (F θStar)) := by
    simp only [rpcEmpiricalScore_def]; fun_prop
  have hj_meas : Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      jRPCEmpirical α β γ Θ F s.1 s.2) :=
    measurable_jRPCEmpirical hα.le hβ.le hγ.le hρ.le hΘ ⟨θStar, hθStar⟩ hBounded hSmooth n m
  have hY_meas : Measurable Y := measurable_const.mul (hj_meas.sub hscore_meas)
  have hY_bds : ∀ s, 0 ≤ Y s ∧ Y s ≤ n' * L_lip * R_Θ := fun s ↦ by
    have hcont := continuousOn_rpcEmpiricalScore hα.le hβ.le hγ.le hBounded hSmooth s.1 s.2
    have hbdd := hΘ.bddAbove_image hcont
    refine ⟨mul_nonneg hn'_pos.le (sub_nonneg.mpr ?_), ?_⟩
    · rw [jRPCEmpirical_def]; exact le_csSup hbdd ⟨θStar, hθStar, rfl⟩
    · have hle : jRPCEmpirical α β γ Θ F s.1 s.2 -
          rpcEmpiricalScore α β γ s.1 s.2 (F θStar) ≤ L_lip * R_Θ := by
        rw [jRPCEmpirical_def]
        refine sub_le_iff_le_add'.mpr
          (csSup_le (Set.Nonempty.image _ ⟨θStar, hθStar⟩) ?_)
        rintro _ ⟨θ, hθ, rfl⟩
        have hlip := abs_rpcEmpiricalScore_sub_le_lip hα.le hβ.le hγ.le hρ.le hBounded hSmooth
          s.1 s.2 hθ hθStar
        have hdiff := (le_abs_self _).trans hlip
        have hd : dist θ θStar ≤ R_Θ := hΘ_ball ⟨θ, hθ⟩
        linarith only [hdiff, mul_le_mul_of_nonneg_left hd hLlip_nn]
      calc n' * _ ≤ n' * (L_lip * R_Θ) := mul_le_mul_of_nonneg_left hle hn'_pos.le
        _ = n' * L_lip * R_Θ := by ring
  have hY_int : Integrable (fun s ↦ Y s ^ 2) μ :=
    (integrable_const ((n' * L_lip * R_Θ) ^ 2)).mono'
      (hY_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (sq_le_sq₀ (hY_bds s).1 (by positivity)).mpr (hY_bds s).2)
  set K_int := ⌈n' * L_lip * R_Θ⌉₊ + 1
  set r₀ : ℝ := 1 / √n'
  have hr₀_pos : 0 < r₀ := by positivity
  set M_shell := ⌈R_Θ / r₀⌉₊ + 1
  have hpeel : ∀ k : ℕ, μ.real {s | M_thresh + (k : ℝ) ≤ Y s} ≤ C_prob * q_tail ^ k := by
    intro k
    set t := M_thresh + (k : ℝ)
    have ht_ge : M_thresh ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg k)
    have ht_ge1 : 1 ≤ t := hM_ge1.trans ht_ge
    let B : ℕ → Set ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) := fun m_idx ↦
      {s | ∃ q : Θ, dist q.1 θStar ≤ (2 : ℝ) ^ m_idx * r₀ ∧
        (m_idx = 0 ∨ (2 : ℝ) ^ (m_idx - 1) * r₀ < dist q.1 θStar) ∧
        t / n' ≤ rpcEmpiricalScore α β γ s.1 s.2 (F q.1) -
          rpcEmpiricalScore α β γ s.1 s.2 (F θStar)}
    have hsubset : {s | t ≤ Y s} ⊆ ⋃ m_idx ∈ Finset.range M_shell, B m_idx := by
      intro s hs
      change t ≤ Y s at hs
      have hcont := continuousOn_rpcEmpiricalScore hα.le hβ.le hγ.le hBounded hSmooth s.1 s.2
      obtain ⟨θ_hat, hθ_hat, hmax_eq⟩ := hΘ.exists_isMaxOn ⟨θStar, hθStar⟩ hcont
      have hsup_eq : jRPCEmpirical α β γ Θ F s.1 s.2 =
          rpcEmpiricalScore α β γ s.1 s.2 (F θ_hat) := by
        rw [jRPCEmpirical_def]
        exact IsGreatest.csSup_eq ⟨⟨θ_hat, hθ_hat, rfl⟩, by
          rintro _ ⟨θ, hθ, rfl⟩; exact hmax_eq hθ⟩
      have hge_n' : t / n' ≤ rpcEmpiricalScore α β γ s.1 s.2 (F θ_hat) -
          rpcEmpiricalScore α β γ s.1 s.2 (F θStar) :=
        (div_le_iff₀' hn'_pos).mpr (by simpa only [Y, hsup_eq] using hs)
      obtain ⟨m_idx, hm_mem, hm_le, hm_gt⟩ := exists_shell_index hr₀_pos
        (dist_nonneg (x := θ_hat) (y := θStar)) (hΘ_ball ⟨θ_hat, hθ_hat⟩)
      exact Set.mem_iUnion₂.mpr ⟨m_idx, hm_mem, ⟨θ_hat, hθ_hat⟩, hm_le, hm_gt, hge_n'⟩
    have hB_meas : ∀ m_idx : ℕ, ∃ E_m : Set ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)),
        MeasurableSet E_m ∧ B m_idx ⊆ E_m ∧
        μ.real E_m ≤ Real.exp (-c_tail * t) * q_tail ^ m_idx := fun m_idx ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le m_idx) with rfl | hm_pos_idx
      · obtain ⟨E₀, hE₀_meas, hB₀_sub, hE₀_le⟩ := shellPeel_zero_le hac hα hβ hγ hρ hκ hΘ
          hθStar hBounded hSmooth hSpec hIdent hn hm (hM_c₀.trans ht_ge) (hM_Csup.trans ht_ge)
        refine ⟨E₀, hE₀_meas, fun s ⟨q, hq_le, _, hscore_ge⟩ ↦ ?_, ?_⟩
        · exact hB₀_sub ⟨q, by simpa only [pow_zero, one_mul] using hq_le, hscore_ge⟩
        · simpa only [pow_zero, mul_one] using hE₀_le
      · obtain ⟨E_m, hEm_meas, hBm_sub, hEm_le⟩ := shellPeel_succ_le hac hα hβ hγ hρ hκ hΘ
          hθStar hBounded hSmooth hSpec hIdent hn hm ht_ge1 (hM_Csup_sq.trans ht_ge) hm_pos_idx
        exact ⟨E_m, hEm_meas, fun s ⟨q, hq_le, hq_gt, hscore_ge⟩ ↦
          hBm_sub ⟨q, hq_le, hq_gt.resolve_left hm_pos_idx.ne', hscore_ge⟩, hEm_le⟩
    choose E_m _hE_meas hB_sub hE_le using hB_meas
    have hsub_E : {s | t ≤ Y s} ⊆ ⋃ m_idx ∈ Finset.range M_shell, E_m m_idx :=
      hsubset.trans (Set.iUnion₂_mono fun m_idx _ ↦ hB_sub m_idx)
    have hsum_E : μ.real (⋃ m_idx ∈ Finset.range M_shell, E_m m_idx) ≤
        Real.exp (-c_tail * t) * ∑ m_idx ∈ Finset.range M_shell, q_tail ^ m_idx := by
      rw [Finset.mul_sum]
      exact (measureReal_biUnion_finset_le μ (Finset.range M_shell) E_m).trans
        (Finset.sum_le_sum fun m_idx _ ↦ hE_le m_idx)
    have hgeom := mul_le_mul_of_nonneg_left (sum_geom_lt_one_le hq0 hq1 M_shell)
      (Real.exp_pos (-c_tail * t)).le
    have hexp_le : Real.exp (-c_tail * t) ≤ q_tail ^ k := by
      dsimp only [q_tail]
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith only [hctail_pos, hM_ge1]
    have hfin : Real.exp (-c_tail * t) * C_prob ≤ C_prob * q_tail ^ k := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (sub_pos.mpr hq1).le)
    exact (measureReal_mono hsub_E (measure_ne_top μ _)).trans (hsum_E.trans (hgeom.trans hfin))
  have hY_sq_le : ∀ s, Y s ^ 2 ≤ M_thresh ^ 2 +
      ∑ k ∈ Finset.range K_int,
        (2 * (M_thresh + (k : ℝ)) + 1) * (if M_thresh + (k : ℝ) ≤ Y s then 1 else 0) :=
    fun s ↦ sq_le_add_sum_indicator hM_ge1 (hY_bds s).1
      ((hY_bds s).2.trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
  have hInd_int : ∀ k ∈ Finset.range K_int,
      Integrable (fun s ↦ (2 * (M_thresh + (k : ℝ)) + 1) *
        (if M_thresh + (k : ℝ) ≤ Y s then (1 : ℝ) else 0)) μ := fun k _ ↦ by
    refine (integrable_const (2 * (M_thresh + (k : ℝ)) + 1)).mono' ?_ (ae_of_all _ fun s ↦ ?_)
    · have hm_ite : Measurable (fun s ↦ if M_thresh + (k : ℝ) ≤ Y s then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_le measurable_const hY_meas)
          measurable_const measurable_const
      exact (measurable_const.mul hm_ite).aestronglyMeasurable
    · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith only [hM_ge1, hk_nn])]
      split_ifs <;> simp
      linarith only [hM_ge1, hk_nn]
  have hSum_int : Integrable (fun s ↦ M_thresh ^ 2 + ∑ k ∈ Finset.range K_int,
      (2 * (M_thresh + (k : ℝ)) + 1) * (if M_thresh + (k : ℝ) ≤ Y s then 1 else 0)) μ :=
    (integrable_const _).add (integrable_finsetSum _ hInd_int)
  have hInt_le : ∫ s, Y s ^ 2 ∂μ ≤ C_tot := by
    calc ∫ s, Y s ^ 2 ∂μ
        ≤ ∫ s, (M_thresh ^ 2 + ∑ k ∈ Finset.range K_int,
            (2 * (M_thresh + (k : ℝ)) + 1) *
              (if M_thresh + (k : ℝ) ≤ Y s then 1 else 0)) ∂μ :=
          integral_mono hY_int hSum_int hY_sq_le
      _ = M_thresh ^ 2 + ∑ k ∈ Finset.range K_int, (2 * (M_thresh + (k : ℝ)) + 1) *
            μ.real {s | M_thresh + (k : ℝ) ≤ Y s} := by
          rw [integral_add (integrable_const _) (integrable_finsetSum _ hInd_int),
            integral_const, smul_eq_mul,
            show μ.real Set.univ = 1 by simp [Measure.real], one_mul,
            integral_finsetSum _ hInd_int]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul]
          congr 1
          have hset : (fun s ↦ if M_thresh + (k : ℝ) ≤ Y s then (1 : ℝ) else 0) =
              Set.indicator {s | M_thresh + (k : ℝ) ≤ Y s} 1 := by
            ext s; simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
          rw [hset, integral_indicator_one (measurableSet_le measurable_const hY_meas)]
      _ ≤ M_thresh ^ 2 + ∑ k ∈ Finset.range K_int,
            ((2 * M_thresh + 1) * ((k : ℝ) + 1)) * (C_prob * q_tail ^ k) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
          have hlin : 2 * (M_thresh + (k : ℝ)) + 1 ≤ (2 * M_thresh + 1) * ((k : ℝ) + 1) := by
            nlinarith only [hM_ge1, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
          exact mul_le_mul hlin (hpeel k) measureReal_nonneg (by positivity)
      _ = M_thresh ^ 2 + (2 * M_thresh + 1) * C_prob *
            ∑ k ∈ Finset.range K_int, ((k : ℝ) + 1) * q_tail ^ k := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ C_tot := by
          have harith := sum_arith_geom_lt_one_le hq0 hq1 K_int
          have hCprob : 0 ≤ C_prob := inv_nonneg.mpr (sub_pos.mpr hq1).le
          have hm_sum : (2 * M_thresh + 1) * C_prob *
                ∑ k ∈ Finset.range K_int, ((k : ℝ) + 1) * q_tail ^ k ≤
              (2 * M_thresh + 1) * C_prob * ((1 - q_tail) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left harith (by positivity)
          dsimp only [C_tot]; linarith only [hm_sum]
  have hY_sq_eq : (fun s ↦ (jRPCEmpirical α β γ Θ F s.1 s.2 -
        rpcEmpiricalScore α β γ s.1 s.2 (F θStar)) ^ 2) =
      fun s ↦ (n' ^ 2)⁻¹ * Y s ^ 2 := by
    ext s; dsimp only [Y]; field_simp [hn'_pos.ne']
  rw [hY_sq_eq, integral_const_mul, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hInt_le (by positivity)

end SecondMomentLinearization

end Papers.arxiv_2103_11275
