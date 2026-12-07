module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Camilli, Adriano Festa, "A system of
   of Hamilton-Jacobi equations characterizing geodesic centroidal tessellations",
   arXiv:2106.10663 (v3), https://arxiv.org/abs/2106.10663. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PowerDiagram
public import Papers.arxiv_2106_10663.VoronoiAndPower
public import Papers.arxiv_2106_10663.EuclideanExistence

/-!
# Lloyd Algorithm Convergence to Geodesic Centroidal Tessellations

Formalization of the Lloyd limit-point convergence results of Section 2
and Section 1 (`\eqref{HJ}`) in Camilli–Festa (`arXiv:2106.10663v3`), building on
`EuclideanExistence.lean`:

* Bridges connecting `Metric.lloydStep` and `Metric.marginalLaguerreEnergy` to
  `geodesicVoronoiPartition` (`lloydStep_densityMeasure_eq`,
  `marginalLaguerreEnergy_densityMeasure_eq`).
* Continuity of `Metric.lloydStep` (`continuousAt_lloydStep_of_pairwise_ne`), Euclidean Lloyd
  limit-point convergence to fixed points and `\eqref{HJ}` solutions
  (`euclidean_lloyd_limit_point_hj_solution`), and the non-convex exit counterexample
  (`euclidean_lloyd_nonconvex_counterexample`).
* General `(L, δ)`-admissible $L^1$/$L^2$ Lloyd limit-point convergence for both $\Omega$-global
  centroid steps (`geodesic_lloyd_limit_point_hj_solution`,
  `geodesic_l2_lloyd_limit_point_hj_solution`) and Definition-2.1 cell-restricted centroid steps
  (`geodesic_lloyd_limit_point_cell_hj_solution`,
  `geodesic_l2_lloyd_limit_point_cell_hj_solution`, with convex Euclidean regularity discharged by
  `euclideanVoronoiCell_subset_closure_strict`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section LloydConvergence

private lemma inter_lexLaguerreCell_eq_geodesicVoronoiPartition {d K : ℕ} [NeZero K]
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    Ω ∩ Metric.lexLaguerreCell y 0 k = geodesicVoronoiPartition euclideanControlField Ω y k := by
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_lexLaguerreCell_iff, Metric.mem_powerCell_iff,
    Pi.zero_apply, Metric.laguerrePower_zero, mem_geodesicVoronoiPartition_iff,
    ProbabilityTheory.genVoronoiAssign_eq_iff, ProbabilityTheory.isInGenVoronoiCell_iff]
  refine and_congr_right fun _ ↦ ?_
  have hsq : ∀ i j : Fin K, dist x (y i) ^ 2 ≤ dist x (y j) ^ 2 ↔
      geodesicDist euclideanControlField (y i) x ≤ geodesicDist euclideanControlField (y j) x := by
    intro i j
    rw [(geodesicDist_euclidean (y i) x).1, (geodesicDist_euclidean (y j) x).1,
      dist_comm (y i) x, dist_comm (y j) x, sq_le_sq₀ dist_nonneg dist_nonneg]
  refine ⟨fun ⟨hmin, hstrict⟩ ↦ ⟨fun j ↦ (hsq k j).mp (hmin j), fun j hj ↦ ?_⟩,
      fun ⟨hmin, hstrict⟩ ↦ ⟨fun j ↦ (hsq k j).mpr (hmin j), fun j hj hfor ↦ ?_⟩⟩
  · by_contra hnot
    have hle : geodesicDist euclideanControlField (y j) x ≤
        geodesicDist euclideanControlField (y k) x := not_lt.mp hnot
    exact hstrict j hj fun l ↦ (hsq j l).mpr (hle.trans ((hsq k l).mp (hmin l)))
  · have hlt := hstrict j hj
    have h1 := (hsq j k).mp (hfor k)
    linarith

/-- Bridge connecting `Metric.lloydStep (densityMeasure Ω ρ) 0 y k` to the cell centroid of
`geodesicVoronoiPartition euclideanControlField Ω y k`. -/
theorem lloydStep_densityMeasure_eq {d K : ℕ} [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    Metric.lloydStep (densityMeasure Ω ρ) 0 y k =
      Metric.cellCentroid (densityMeasure Ω ρ)
        (geodesicVoronoiPartition euclideanControlField Ω y k) (y k) := by
  rw [Metric.lloydStep_apply, Metric.cellCentroid_def, Metric.cellCentroid_def,
    ← inter_lexLaguerreCell_eq_geodesicVoronoiPartition Ω y k,
    ← densityMeasure_inter_eq hΩ ρ (Metric.lexLaguerreCell y 0 k),
    ← setIntegral_inter_eq_of_measurableSet hΩ ρ (Metric.lexLaguerreCell y 0 k) (fun x ↦ x)]
  simp only [Measure.real, densityMeasure_inter_eq hΩ ρ (Metric.lexLaguerreCell y 0 k)]

/-- Bridge connecting `Metric.marginalLaguerreEnergy (densityMeasure Ω ρ) y 0` to the
tie-broken geodesic $K$-means energy on `geodesicVoronoiPartition euclideanControlField Ω y`. -/
theorem marginalLaguerreEnergy_densityMeasure_eq {d K : ℕ} [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    Metric.marginalLaguerreEnergy (densityMeasure Ω ρ) y 0 =
      ∑ k : Fin K, ∫ x in geodesicVoronoiPartition euclideanControlField Ω y k,
        geodesicDist euclideanControlField x (y k) ^ 2 ∂(densityMeasure Ω ρ) := by
  rw [Metric.marginalLaguerreEnergy_def, Metric.laguerreDistortion_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_inter_eq_of_measurableSet hΩ ρ (Metric.lexLaguerreCell y 0 k),
    inter_lexLaguerreCell_eq_geodesicVoronoiPartition Ω y k]
  refine setIntegral_congr_fun
    (geodesicVoronoiPartition_measurableSet (isAdmissible_euclideanControlField (d := d)).1 hΩ y k)
    fun x _ ↦ ?_
  rw [Pi.zero_apply, Metric.laguerrePower_zero, (geodesicDist_euclidean x (y k)).1]

private lemma ae_strict_voronoi_of_null_ties {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {yStar : Fin K → EuclideanSpace ℝ (Fin d)}
    (hnull : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k) = 0) :
    ∀ᵐ x ∂(densityMeasure Ω ρ), x ∈ Ω ∧
      ∀ k : Fin K,
        (x ∈ geodesicVoronoiPartition C Ω yStar k →
          ∀ j : Fin K, j ≠ k → geodesicDist C (yStar k) x < geodesicDist C (yStar j) x) := by
  let μ := densityMeasure Ω ρ
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    Ωᶜ ∪ ⋃ k : Fin K, geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k
  have hB0 : μ B = 0 := by
    refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    rw [densityMeasure_compl_eq_zero hΩ ρ, zero_add]
    exact (measure_iUnion_null hnull).le
  have hB_ae : ∀ᵐ x ∂μ, x ∉ B := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hB0
  filter_upwards [hB_ae] with x hx
  have hxΩ : x ∈ Ω := by_contra fun hc ↦ hx (Or.inl hc)
  have hx_ties : ∀ k : Fin K,
      x ∉ geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k :=
    fun k hk ↦ hx (Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩))
  refine ⟨hxΩ, fun k hxk j hjk ↦ ?_⟩
  have hle := ((mem_geodesicVoronoiCell_iff C Ω yStar k x).mp
    (geodesicVoronoiPartition_subset_cell C Ω yStar k hxk)).2 j
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hxjV : x ∈ geodesicVoronoiCell C Ω yStar j := by
    rw [mem_geodesicVoronoiCell_iff]
    exact ⟨hxΩ, fun l ↦ heq.symm.le.trans (((mem_geodesicVoronoiCell_iff C Ω yStar k x).mp
      (geodesicVoronoiPartition_subset_cell C Ω yStar k hxk)).2 l)⟩
  have hxjR : x ∉ geodesicVoronoiPartition C Ω yStar j := fun hmem ↦
    hjk (((mem_geodesicVoronoiPartition_iff C Ω yStar j x).mp hmem).2.symm.trans
      ((mem_geodesicVoronoiPartition_iff C Ω yStar k x).mp hxk).2)
  exact hx_ties j ⟨hxjV, hxjR⟩

/-- Continuity of `Metric.lloydStep (densityMeasure Ω ρ) 0` at any configuration `y` with
pairwise distinct generators and positive Voronoi cell masses. -/
theorem continuousAt_lloydStep_of_pairwise_ne {d K : ℕ} [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    {y : Fin K → EuclideanSpace ℝ (Fin d)} (hy_inj : Pairwise fun i j ↦ y i ≠ y j)
    (hM_pos : ∀ k : Fin K,
      0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω y k)) :
    ContinuousAt (Metric.lloydStep (densityMeasure Ω ρ) 0) y := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  let μ := densityMeasure Ω ρ
  have hnull : ∀ k : Fin K, μ (geodesicVoronoiCell euclideanControlField Ω y k \
      geodesicVoronoiPartition euclideanControlField Ω y k) = 0 :=
    fun k ↦ euclidean_voronoi_tie_null Ω ρ y hy_inj k
  have hae := ae_strict_voronoi_of_null_ties hΩ_compact.measurableSet hnull
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := hΩ_compact.isBounded.exists_pos_norm_le
  have hae_mem_iff : ∀ k : Fin K, ∀ᵐ x ∂μ,
      ∀ᶠ w in 𝓝 y,
        (x ∈ Metric.lexLaguerreCell w 0 k ↔
          x ∈ geodesicVoronoiPartition euclideanControlField Ω y k) := fun k ↦ by
    filter_upwards [hae] with x ⟨hxΩ, hx_strict⟩
    let assign : (Fin K → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → Fin K :=
      ProbabilityTheory.genVoronoiAssign (fun u g ↦ geodesicDist euclideanControlField g u)
    let k₀ := assign y x
    have hxk₀ : x ∈ geodesicVoronoiPartition euclideanControlField Ω y k₀ := ⟨hxΩ, rfl⟩
    have hlt_all : ∀ j : Fin K, j ≠ k₀ → dist (y k₀) x < dist (y j) x := fun j hjk₀ ↦ by
      have h1 := hx_strict k₀ hxk₀ j hjk₀
      rwa [(geodesicDist_euclidean (y k₀) x).1, (geodesicDist_euclidean (y j) x).1] at h1
    have hev_all : ∀ᶠ w in 𝓝 y, ∀ j : Fin K, j ≠ k₀ → dist (w k₀) x < dist (w j) x :=
      eventually_all.mpr fun j ↦ by
        by_cases hjk₀ : j = k₀
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hjk₀ h
        · have hcont : Continuous (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
              dist (w j) x - dist (w k₀) x) :=
            ((continuous_apply j).dist continuous_const).sub
              ((continuous_apply k₀).dist continuous_const)
          have h0 : 0 < dist (y j) x - dist (y k₀) x := sub_pos.mpr (hlt_all j hjk₀)
          filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h0] with w hw _
          exact sub_pos.mp hw
    filter_upwards [hev_all] with w hw
    have hassign_w : assign w x = k₀ := by
      rw [ProbabilityTheory.genVoronoiAssign_eq_iff, ProbabilityTheory.isInGenVoronoiCell_iff]
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases hjk₀ : j = k₀
        · subst hjk₀; exact le_rfl
        · rw [(geodesicDist_euclidean (w k₀) x).1, (geodesicDist_euclidean (w j) x).1]
          exact (hw j hjk₀).le
      · rw [(geodesicDist_euclidean (w k₀) x).1, (geodesicDist_euclidean (w j) x).1]
        exact hw j (ne_of_lt hj)
    have hmem_lex : x ∈ Metric.lexLaguerreCell w 0 k ↔ k = k₀ := by
      have hpart_eq : x ∈ Ω ∩ Metric.lexLaguerreCell w 0 k ↔
          x ∈ geodesicVoronoiPartition euclideanControlField Ω w k := by
        rw [inter_lexLaguerreCell_eq_geodesicVoronoiPartition]
      constructor
      · intro h
        have h1 : x ∈ Ω ∩ Metric.lexLaguerreCell w 0 k := ⟨hxΩ, h⟩
        rw [hpart_eq, mem_geodesicVoronoiPartition_iff] at h1
        exact h1.2.symm.trans hassign_w
      · intro h
        subst h
        have h1 : x ∈ geodesicVoronoiPartition euclideanControlField Ω w k₀ := ⟨hxΩ, hassign_w⟩
        rw [← hpart_eq] at h1
        exact h1.2
    have hmem_R : x ∈ geodesicVoronoiPartition euclideanControlField Ω y k ↔ k = k₀ := by
      rw [mem_geodesicVoronoiPartition_iff]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hxΩ, h.symm⟩⟩
    rw [hmem_lex, hmem_R]
  rw [continuousAt_pi]
  intro k
  let Rk := geodesicVoronoiPartition euclideanControlField Ω y k
  have hRk_meas : MeasurableSet Rk :=
    geodesicVoronoiPartition_measurableSet hadm hΩ_compact.measurableSet y k
  have hRk_real_pos : 0 < μ.real Rk := by
    rw [← measureReal_eq_of_subset_ae_eq
      (geodesicVoronoiPartition_subset_cell euclideanControlField Ω y k) (hnull k)]
    exact hM_pos k
  have hRk_ne0 : μ Rk ≠ 0 := (ENNReal.toReal_pos_iff.mp hRk_real_pos).1.ne'
  have hm_tend : Tendsto (fun w ↦ μ.real (Metric.lexLaguerreCell w 0 k)) (𝓝 y) (𝓝 (μ.real Rk)) := by
    have heq_m : ∀ w, μ.real (Metric.lexLaguerreCell w 0 k) =
        ∫ x, (Metric.lexLaguerreCell w 0 k).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := fun w ↦ by
      rw [MeasureTheory.integral_indicator (Metric.measurableSet_lexLaguerreCell w 0 k),
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have htarget : μ.real Rk = ∫ x, Rk.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
      rw [MeasureTheory.integral_indicator hRk_meas, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_one]
    simp_rw [heq_m]
    rw [htarget]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun w ↦
        (aestronglyMeasurable_const).indicator (Metric.measurableSet_lexLaguerreCell w 0 k))
      (Filter.Eventually.of_forall fun w ↦ Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Metric.lexLaguerreCell w 0 k <;> simp [hx])
      (integrable_const (1 : ℝ)) ?_
    filter_upwards [hae_mem_iff k] with x hx_ev
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx_ev] with w hw
    dsimp only [Rk]
    by_cases hx : x ∈ Metric.lexLaguerreCell w 0 k
    · have hx' : x ∈ geodesicVoronoiPartition euclideanControlField Ω y k := hw.mp hx
      simp [hx, hx']
    · have hx' : x ∉ geodesicVoronoiPartition euclideanControlField Ω y k := fun h ↦ hx (hw.mpr h)
      simp [hx, hx']
  have hint_tend : Tendsto (fun w ↦ ∫ x in Metric.lexLaguerreCell w 0 k, x ∂μ)
      (𝓝 y) (𝓝 (∫ x in Rk, x ∂μ)) := by
    have heq_i : ∀ w, ∫ x in Metric.lexLaguerreCell w 0 k, x ∂μ =
        ∫ x, (Metric.lexLaguerreCell w 0 k).indicator (fun z ↦ z) x ∂μ := fun w ↦
      (MeasureTheory.integral_indicator (Metric.measurableSet_lexLaguerreCell w 0 k)).symm
    have htarget : ∫ x in Rk, x ∂μ = ∫ x, Rk.indicator (fun z ↦ z) x ∂μ :=
      (MeasureTheory.integral_indicator hRk_meas).symm
    simp_rw [heq_i]
    rw [htarget]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B₀)
      (Filter.Eventually.of_forall fun w ↦
        continuous_id.aestronglyMeasurable.indicator (Metric.measurableSet_lexLaguerreCell w 0 k))
      (Filter.Eventually.of_forall fun w ↦ by
        filter_upwards [hae] with x ⟨hxΩ, _⟩
        have hx_bd : ‖x‖ ≤ B₀ := by simpa [Metric.mem_closedBall] using hB₀ x hxΩ
        by_cases hx : x ∈ Metric.lexLaguerreCell w 0 k
        · simpa [Set.indicator_of_mem hx] using hx_bd
        · simpa [Set.indicator_of_notMem hx] using hB₀_pos.le)
      (integrable_const B₀) ?_
    filter_upwards [hae_mem_iff k] with x hx_ev
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx_ev] with w hw
    dsimp only [Rk]
    by_cases hx : x ∈ Metric.lexLaguerreCell w 0 k
    · have hx' : x ∈ geodesicVoronoiPartition euclideanControlField Ω y k := hw.mp hx
      simp [hx, hx']
    · have hx' : x ∉ geodesicVoronoiPartition euclideanControlField Ω y k := fun h ↦ hx (hw.mpr h)
      simp [hx, hx']
  have hev_pos : ∀ᶠ w in 𝓝 y, 0 < μ.real (Metric.lexLaguerreCell w 0 k) :=
    (hm_tend.eventually (lt_mem_nhds hRk_real_pos))
  have hval_y : Metric.lloydStep μ 0 y k = (μ.real Rk)⁻¹ • ∫ x in Rk, x ∂μ := by
    rw [lloydStep_densityMeasure_eq hΩ_compact.measurableSet ρ y k,
      Metric.cellCentroid_of_measure_ne_zero hRk_ne0]
  have hcomb : Tendsto (fun w ↦ (μ.real (Metric.lexLaguerreCell w 0 k))⁻¹ •
      ∫ x in Metric.lexLaguerreCell w 0 k, x ∂μ) (𝓝 y) (𝓝 (Metric.lloydStep μ 0 y k)) := by
    rw [hval_y]
    exact (hm_tend.inv₀ hRk_real_pos.ne').smul hint_tend
  refine hcomb.congr' ?_
  filter_upwards [hev_pos] with w hw
  have hne : μ (Metric.lexLaguerreCell w 0 k) ≠ 0 := (ENNReal.toReal_pos_iff.mp hw).1.ne'
  rw [Metric.lloydStep_apply, Metric.cellCentroid_of_measure_ne_zero hne]

private lemma cellCentroid_mem_of_isCompact_convex {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Ω)
    {s₀ : EuclideanSpace ℝ (Fin d)} (hs₀ : s₀ ∈ Ω) :
    Metric.cellCentroid μ A s₀ ∈ Ω := by
  by_cases hA0 : μ A = 0
  · rwa [Metric.cellCentroid_of_measure_eq_zero hA0]
  · rw [Metric.cellCentroid_of_measure_ne_zero hA0]
    let ybar := (μ.real A)⁻¹ • ∫ x in A, x ∂μ
    change ybar ∈ Ω
    by_contra hybar
    obtain ⟨f, u, hfu, hfb⟩ :=
      geometric_hahn_banach_point_closed hΩ_conv hΩ_compact.isClosed hybar
    have hM_pos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
    have hid_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) A μ :=
      (integrableOn_of_continuousOn_isCompact hΩ_compact continuous_id.continuousOn).mono_set hA_sub
    have hcomm : f (∫ x in A, x ∂μ) = ∫ x in A, f x ∂μ := (f.integral_comp_comm hid_int).symm
    have hle_int : ∫ _ in A, u ∂μ ≤ ∫ x in A, f x ∂μ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
        (f.integrable_comp hid_int) hA_meas fun x hx ↦ (hfb x (hA_sub hx)).le
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, ← hcomm] at hle_int
    have hfy : f ybar = (μ.real A)⁻¹ * f (∫ x in A, x ∂μ) := by
      dsimp only [ybar]; rw [f.map_smul, smul_eq_mul]
    have hu_le : u ≤ f ybar := by
      rw [hfy, le_inv_mul_iff₀ hM_pos, mul_comm]
      rwa [mul_comm] at hle_int
    linarith

private lemma continuous_marginalLaguerreEnergy {d K : ℕ} [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume) :
    Continuous (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
      Metric.marginalLaguerreEnergy (densityMeasure Ω ρ) w 0) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (densityMeasure Ω ρ) :=
    integrable_norm_sq_densityMeasure hΩ_compact hρ_int
  rw [continuous_iff_continuousAt]
  intro w₀
  have heq : (fun w ↦ Metric.marginalLaguerreEnergy (densityMeasure Ω ρ) w 0) =
      fun w ↦ ∫ x, Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin K ↦ Metric.laguerrePower (w j) 0 x) ∂(densityMeasure Ω ρ) :=
    funext fun w ↦ Metric.marginalLaguerreEnergy_eq_integral_inf hsq_int w 0
  rw [heq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ 2 * (‖x‖ ^ 2 + (‖w₀‖ + 1) ^ 2)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun w ↦
      (Metric.integrable_inf_laguerrePower_of_integrable_norm_sq hsq_int w 0).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds w₀ zero_lt_one] with w hw
    filter_upwards with x
    have hinf_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin K ↦ Metric.laguerrePower (w j) 0 x) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [Metric.laguerrePower_zero]
      exact sq_nonneg _
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin K ↦ Metric.laguerrePower (w j) 0 x) ≤ dist x (w 0) ^ 2 := by
      have h1 := Finset.inf'_le (fun j : Fin K ↦ Metric.laguerrePower (w j) 0 x) (Finset.mem_univ 0)
      simpa only [Metric.laguerrePower_zero] using h1
    have hw_bd : ‖w 0‖ ≤ ‖w₀‖ + 1 := by
      have h1 : ‖w 0‖ ≤ ‖w‖ := norm_le_pi_norm w 0
      have h2 : ‖w‖ ≤ ‖w₀‖ + 1 := by
        have := Metric.mem_ball.mp hw
        rw [dist_eq_norm] at this
        linarith [norm_sub_norm_le w w₀]
      linarith
    have hsq_bd : dist x (w 0) ^ 2 ≤ 2 * (‖x‖ ^ 2 + (‖w₀‖ + 1) ^ 2) := by
      rw [dist_eq_norm]
      have h1 := norm_sub_le x (w 0)
      have h2 : ‖x - w 0‖ ^ 2 ≤ (‖x‖ + (‖w₀‖ + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      nlinarith [sq_nonneg (‖x‖ - (‖w₀‖ + 1))]
    rw [Real.norm_of_nonneg hinf_nn]
    exact hinf_le.trans hsq_bd
  · exact ((hsq_int.add (integrable_const ((‖w₀‖ + 1) ^ 2))).const_mul 2)
  · filter_upwards with x
    have hcont : Continuous (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin K ↦ Metric.laguerrePower (w j) 0 x)) :=
      continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
        (fun (j : Fin K) (w : Fin K → EuclideanSpace ℝ (Fin d)) ↦ Metric.laguerrePower (w j) 0 x)
        fun j _ ↦ by
          simp only [Metric.laguerrePower_zero]
          exact (continuous_const.dist (continuous_apply j)).pow 2
    exact hcont.continuousAt.tendsto

/-- Euclidean Lloyd limit-point convergence (Theorem 2.3 part 2, Euclidean case):
every limit point `yStar` of `y_seq (n + 1) = Metric.lloydStep (densityMeasure Ω ρ) 0 (y_seq n)`
with `y_seq 0 k ∈ Ω` (for convex compact `Ω`) having pairwise distinct generators and positive
cell masses is a centroidal fixed point `Metric.IsCentroidalLaguerreConfig`, satisfies `IsL2GCVT`,
solves `IsL2GCVTHJSolution` and the Section 1 `\eqref{HJ}` center-of-mass system, and satisfies
uniform convergence of the eikonal value functions `x ↦ dist (y_seq (φ n) k) x`. -/
theorem euclidean_lloyd_limit_point_hj_solution {d K : ℕ} [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω) (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d))
    (hy₀ : ∀ k : Fin K, y_seq 0 k ∈ Ω)
    (hrec : ∀ n : ℕ, y_seq (n + 1) = Metric.lloydStep (densityMeasure Ω ρ) 0 (y_seq n))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (yStar : Fin K → EuclideanSpace ℝ (Fin d))
    (hlim : Tendsto (fun n ↦ y_seq (φ n)) atTop (𝓝 yStar))
    (hy_inj : Pairwise fun i j ↦ yStar i ≠ yStar j)
    (hM_pos : ∀ k : Fin K,
      0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω yStar k)) :
    (∀ k : Fin K, yStar k ∈ Ω) ∧
    Metric.IsCentroidalLaguerreConfig (densityMeasure Ω ρ) 0 yStar ∧
    IsL2GCVT euclideanControlField Ω ρ yStar ∧
    IsL2GCVTHJSolution euclideanControlField Ω ρ
      (fun k x ↦ geodesicDist euclideanControlField (yStar k) x) yStar
      (geodesicVoronoiCell euclideanControlField Ω yStar) ∧
    (let S := geodesicVoronoiCell euclideanControlField Ω yStar
     ∀ k : Fin K,
       IsEikonalValueSol euclideanControlField (yStar k) 0
         (fun x ↦ geodesicDist euclideanControlField (yStar k) x) ∧
       S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet
         (fun x j ↦ geodesicDist euclideanControlField (yStar j) x) id k ∧
       yStar k = ((densityMeasure Ω ρ).real (S k))⁻¹ •
         ∫ x in S k, x ∂(densityMeasure Ω ρ)) ∧
    (∀ k : Fin K, TendstoUniformly (fun n x ↦ dist (y_seq (φ n) k) x)
      (fun x ↦ dist (yStar k) x) atTop) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (densityMeasure Ω ρ) :=
    integrable_norm_sq_densityMeasure hΩ_compact hρ_int
  let μ := densityMeasure Ω ρ
  have hy_mem : ∀ n k, y_seq n k ∈ Ω := by
    intro n
    induction n with
    | zero => exact hy₀
    | succ n ih =>
      intro k
      rw [hrec n, lloydStep_densityMeasure_eq hΩ_compact.measurableSet ρ (y_seq n) k]
      exact cellCentroid_mem_of_isCompact_convex hΩ_compact hΩ_conv
        (geodesicVoronoiPartition_measurableSet hadm hΩ_compact.measurableSet (y_seq n) k)
        ((geodesicVoronoiPartition_subset_cell _ _ _ k).trans Set.inter_subset_left) (ih k)
  have hyStarΩ : ∀ k : Fin K, yStar k ∈ Ω := fun k ↦
    hΩ_compact.isClosed.mem_of_tendsto ((continuous_apply k).continuousAt.tendsto.comp hlim)
      (Filter.Eventually.of_forall fun n ↦ hy_mem (φ n) k)
  have hiter : ∀ n : ℕ, y_seq n = (Metric.lloydStep μ 0)^[n] (y_seq 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hrec n, ih, Function.iterate_succ_apply']
  let E : ℕ → ℝ := fun n ↦ Metric.marginalLaguerreEnergy μ (y_seq n) 0
  have hE_anti : Antitone E := by
    intro a b hab
    dsimp only [E]
    rw [hiter a, hiter b]
    exact Metric.antitone_marginalLaguerreEnergy_iterate_lloydStep hsq_int (y_seq 0) 0 hab
  have hE_bdd : BddBelow (Set.range E) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    dsimp only [E]
    rw [Metric.marginalLaguerreEnergy_def, Metric.laguerreDistortion_def]
    exact Finset.sum_nonneg fun k _ ↦
      setIntegral_nonneg (Metric.measurableSet_lexLaguerreCell _ _ _)
        fun x _ ↦ by rw [Pi.zero_apply, Metric.laguerrePower_zero]; exact sq_nonneg _⟩
  have hE_lim : Tendsto E atTop (𝓝 (⨅ n, E n)) := tendsto_atTop_ciInf hE_anti hE_bdd
  have hcont_E := continuous_marginalLaguerreEnergy (K := K) hΩ_compact hρ_int
  have hE_star : Tendsto (fun n ↦ E (φ n)) atTop (𝓝 (Metric.marginalLaguerreEnergy μ yStar 0)) :=
    hcont_E.continuousAt.tendsto.comp hlim
  have hE_eq1 : Metric.marginalLaguerreEnergy μ yStar 0 = ⨅ n, E n :=
    tendsto_nhds_unique hE_star (hE_lim.comp hφ)
  have hcont_lloyd := continuousAt_lloydStep_of_pairwise_ne hΩ_compact hρ_int hy_inj hM_pos
  have hlim_next : Tendsto (fun n ↦ y_seq (φ n + 1)) atTop (𝓝 (Metric.lloydStep μ 0 yStar)) := by
    have hcomp : Tendsto (fun n ↦ Metric.lloydStep μ 0 (y_seq (φ n))) atTop
        (𝓝 (Metric.lloydStep μ 0 yStar)) := hcont_lloyd.tendsto.comp hlim
    refine hcomp.congr fun n ↦ (hrec (φ n)).symm
  have hE_next : Tendsto (fun n ↦ E (φ n + 1)) atTop
      (𝓝 (Metric.marginalLaguerreEnergy μ (Metric.lloydStep μ 0 yStar) 0)) :=
    hcont_E.continuousAt.tendsto.comp hlim_next
  have hφ1 : Tendsto (fun n ↦ φ n + 1) atTop atTop := by
    rw [tendsto_atTop_atTop] at hφ ⊢
    intro b
    obtain ⟨N, hN⟩ := hφ b
    exact ⟨N, fun n hn ↦ (hN n hn).trans (Nat.le_succ _)⟩
  have hE_eq2 : Metric.marginalLaguerreEnergy μ (Metric.lloydStep μ 0 yStar) 0 = ⨅ n, E n :=
    tendsto_nhds_unique hE_next (hE_lim.comp hφ1)
  have hfix : Metric.IsCentroidalLaguerreConfig μ 0 yStar :=
    (Metric.isCentroidalLaguerreConfig_iff_marginalLaguerreEnergy_eq hsq_int).mpr
      (hE_eq2.trans hE_eq1.symm)
  have hnull : ∀ k : Fin K, μ (geodesicVoronoiCell euclideanControlField Ω yStar k \
      geodesicVoronoiPartition euclideanControlField Ω yStar k) = 0 :=
    fun k ↦ euclidean_voronoi_tie_null Ω ρ yStar hy_inj k
  have hcom : ∀ k : Fin K, yStar k =
    (μ.real (geodesicVoronoiCell euclideanControlField Ω yStar k))⁻¹ •
      ∫ x in geodesicVoronoiCell euclideanControlField Ω yStar k, x ∂μ := by
    intro k
    have hfix_k : Metric.lloydStep μ 0 yStar k = yStar k :=
      congr_fun (Metric.isCentroidalLaguerreConfig_iff.mp hfix) k
    rw [lloydStep_densityMeasure_eq hΩ_compact.measurableSet ρ yStar k] at hfix_k
    have hRk_pos : 0 < μ.real (geodesicVoronoiPartition euclideanControlField Ω yStar k) := by
      rw [← measureReal_eq_of_subset_ae_eq
        (geodesicVoronoiPartition_subset_cell _ _ _ k) (hnull k)]
      exact hM_pos k
    have hRk_ne0 : μ (geodesicVoronoiPartition euclideanControlField Ω yStar k) ≠ 0 :=
      (ENNReal.toReal_pos_iff.mp hRk_pos).1.ne'
    rw [Metric.cellCentroid_of_measure_ne_zero hRk_ne0] at hfix_k
    rw [measureReal_eq_of_subset_ae_eq
      (geodesicVoronoiPartition_subset_cell _ _ _ k) (hnull k),
      setIntegral_eq_of_subset_ae_eq
      (geodesicVoronoiPartition_subset_cell _ _ _ k) (hnull k) (fun x ↦ x)]
    exact hfix_k.symm
  have hV_meas : ∀ k : Fin K, MeasurableSet (geodesicVoronoiCell euclideanControlField Ω yStar k) :=
    fun k ↦ geodesicVoronoiCell_measurableSet hadm hΩ_compact.measurableSet yStar k
  have hid_int : ∀ k : Fin K, IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x)
      (geodesicVoronoiCell euclideanControlField Ω yStar k) μ :=
    fun k ↦ (integrableOn_of_continuousOn_isCompact hΩ_compact
      continuous_id.continuousOn).mono_set Set.inter_subset_left
  have hsq_cell_int : ∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun x ↦ ‖z - x‖ ^ 2)
        (geodesicVoronoiCell euclideanControlField Ω yStar k) μ :=
    fun k z ↦ (integrableOn_of_continuousOn_isCompact hΩ_compact
      ((continuous_const.sub continuous_id).norm.pow 2).continuousOn).mono_set
      Set.inter_subset_left
  have hsys_stmt : ∀ k : Fin K,
      IsEikonalValueSol euclideanControlField (yStar k) 0
        (fun x ↦ geodesicDist euclideanControlField (yStar k) x) ∧
      geodesicVoronoiCell euclideanControlField Ω yStar k =
        Ω ∩ ProbabilityTheory.genVoronoiCellSet
          (fun x j ↦ geodesicDist euclideanControlField (yStar j) x) id k ∧
      yStar k = (μ.real (geodesicVoronoiCell euclideanControlField Ω yStar k))⁻¹ •
        ∫ x in geodesicVoronoiCell euclideanControlField Ω yStar k, x ∂μ := fun k ↦
    ⟨by simpa only [neg_zero, zero_add] using isEikonalValueSol_geodesicDist hadm (yStar k) 0,
     by ext x; simp [mem_geodesicVoronoiCell_iff], hcom k⟩
  obtain ⟨hl2, hl2_hj⟩ :=
    (euclidean_hj_system_iff_l2_gcvt hΩ_conv hV_meas hM_pos hid_int hsq_cell_int hyStarΩ).mp
      hsys_stmt
  have hunif : ∀ k : Fin K, TendstoUniformly (fun n x ↦ dist (y_seq (φ n) k) x)
      (fun x ↦ dist (yStar k) x) atTop := fun k ↦ by
    have hstab := (eikonal_viscosity_stability hadm
      ((continuous_apply k).continuousAt.tendsto.comp hlim)
      (tendsto_const_nhds (x := (0 : ℝ)))).1
    simpa only [neg_zero, zero_add, Function.comp_apply, (geodesicDist_euclidean _ _).1] using hstab
  exact ⟨hyStarΩ, hfix, hl2, hl2_hj, hsys_stmt, hunif⟩

/-- Counterexample showing that unconstrained `Metric.lloydStep` can exit a smooth bounded
non-convex domain `Ω`: on the unit-mass 2D annulus `Ω = {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}` with uniform
density `ρ ≡ 1 / (3 * π)` and `y₀ 0 = (3/2, 0) ∈ Ω`, one Euclidean Lloyd update produces
`Metric.lloydStep μ 0 y₀ 0 = 0 ∉ Ω`. -/
theorem euclidean_lloyd_nonconvex_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / (3 * Real.pi)
    let y₀ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![3 / 2, 0]]
    let μ := densityMeasure Ω ρ
    IsCompact Ω ∧ ¬ Convex ℝ Ω ∧ (interior Ω).Nonempty ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) ρ ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
      μ.real Ω = 1 ∧ (∀ k : Fin 1, y₀ k ∈ Ω) ∧
      Metric.lloydStep μ 0 y₀ 0 = 0 ∧ Metric.lloydStep μ 0 y₀ 0 ∉ Ω := by
  intro Ω ρ y₀ μ
  have hΩ_eq : Ω = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 1 := by
    ext x
    simp only [Ω, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
      Set.mem_ofPred_eq, not_lt, and_comm]
  have hΩ_compact : IsCompact Ω := by
    rw [hΩ_eq]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).diff Metric.isOpen_ball
  have hnorm_x0 : ∀ a : ℝ, ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
    intro a
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs]
  have hΩ_not_conv : ¬ Convex ℝ Ω := by
    intro hconv
    have hp₁ : (WithLp.toLp 2 ![3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by
      rw [Set.mem_ofPred_eq, hnorm_x0, abs_of_pos (by norm_num)]
      norm_num
    have hp₂ : (WithLp.toLp 2 ![-(3 / 2), 0] : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by
      rw [Set.mem_ofPred_eq, hnorm_x0, abs_neg, abs_of_pos (by norm_num)]
      norm_num
    have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid0 : ((1 / 2 : ℝ) • (WithLp.toLp 2 ![3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) • (WithLp.toLp 2 ![-(3 / 2), 0] : EuclideanSpace ℝ (Fin 2))) = 0 := by
      ext i; fin_cases i <;> simp
    rw [hmid0] at hmid
    have h0 : 1 ≤ ‖(0 : EuclideanSpace ℝ (Fin 2))‖ := hmid.1
    rw [norm_zero] at h0
    linarith
  have hΩ_int : (interior Ω).Nonempty := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.closedBall 0 1
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hU_sub : U ⊆ Ω := fun x hx ↦ by
      simp only [U, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
        not_le] at hx
      exact ⟨hx.2.le, hx.1.le⟩
    have hp₁_U : (WithLp.toLp 2 ![3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ U := by
      simp only [U, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
        not_le, hnorm_x0, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      norm_num
    exact ⟨_, interior_maximal hU_sub hU_open hp₁_U⟩
  have hρ_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) ρ := contDiff_const
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun _ _ ↦ by dsimp only [ρ]; positivity
  have hvol_Ω : volume Ω = ENNReal.ofReal (3 * Real.pi) := by
    have hball_ne : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball_fin_two]
      simp
    rw [hΩ_eq, MeasureTheory.measure_sdiff
      (fun x hx ↦ Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans (by norm_num)))
      Metric.isOpen_ball.nullMeasurableSet hball_ne,
      EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two]
    have h4 : ENNReal.ofReal 2 ^ 2 * ENNReal.ofReal Real.pi = ENNReal.ofReal (4 * Real.pi) := by
      rw [← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    have h1 : ENNReal.ofReal 1 ^ 2 * ENNReal.ofReal Real.pi = ENNReal.ofReal Real.pi := by simp
    rw [h4, h1, ← ENNReal.ofReal_sub _ Real.pi_pos.le]
    ring_nf
  have hμ_eq : μ = ENNReal.ofReal (1 / (3 * Real.pi)) • volume.restrict Ω := by
    dsimp only [μ, ρ]
    rw [densityMeasure_def, MeasureTheory.withDensity_const]
  have hμ_Ω : μ Ω = 1 := by
    rw [hμ_eq, smul_apply, smul_eq_mul,
      Measure.restrict_apply hΩ_compact.measurableSet, Set.inter_self, hvol_Ω,
      ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity), ENNReal.ofReal_one]
  have hμ_real : μ.real Ω = 1 := by simp [Measure.real, hμ_Ω]
  have hy₀_mem : ∀ k : Fin 1, y₀ k ∈ Ω := by
    intro k
    fin_cases k
    change 1 ≤ ‖(WithLp.toLp 2 ![3 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(WithLp.toLp 2 ![3 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2
    rw [hnorm_x0, abs_of_pos (by norm_num)]
    norm_num
  have hpart_eq : geodesicVoronoiPartition euclideanControlField Ω y₀ 0 = Ω := by
    ext x
    simp only [mem_geodesicVoronoiPartition_iff, and_iff_left_iff_imp]
    intro _
    exact Subsingleton.elim _ 0
  have hstep_eq : Metric.lloydStep μ 0 y₀ 0 = ∫ x in Ω, x ∂μ := by
    have hne : μ Ω ≠ 0 := by rw [hμ_Ω]; exact one_ne_zero
    change Metric.lloydStep (densityMeasure Ω ρ) 0 y₀ 0 = ∫ x in Ω, x ∂(densityMeasure Ω ρ)
    rw [lloydStep_densityMeasure_eq hΩ_compact.measurableSet ρ y₀ 0,
      hpart_eq, Metric.cellCentroid_of_measure_ne_zero hne]
    change ((densityMeasure Ω ρ).real Ω)⁻¹ • ∫ x in Ω, x ∂(densityMeasure Ω ρ) = _
    rw [show (densityMeasure Ω ρ).real Ω = 1 from hμ_real, inv_one, one_smul]
  have hint_Ω : ∫ x in Ω, x ∂μ = 0 := by
    have hpre : (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))) ⁻¹' Ω = Ω := by
      ext x
      simp [Ω, norm_neg]
    have hvol_neg : ∫ x in Ω, (-x) ∂volume = ∫ x in Ω, x ∂volume := by
      have hsym := (Measure.measurePreserving_neg
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))).setIntegral_preimage_emb
        (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) Ω
      change ∫ x in (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))) ⁻¹' Ω, (-x) ∂volume =
        ∫ x in Ω, x ∂volume at hsym
      rwa [hpre] at hsym
    rw [integral_neg] at hvol_neg
    have hvol_zero : ∫ x in Ω, x ∂volume = 0 := by
      have hadd : (2 : ℝ) • ∫ x in Ω, x ∂volume = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hvol_neg.symm
      exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
    rw [hμ_eq, Measure.restrict_smul, Measure.restrict_restrict hΩ_compact.measurableSet,
      Set.inter_self, integral_smul_measure, hvol_zero, smul_zero]
  have hlloyd_zero : Metric.lloydStep μ 0 y₀ 0 = 0 := hstep_eq.trans hint_Ω
  have hlloyd_not_mem : Metric.lloydStep μ 0 y₀ 0 ∉ Ω := by
    rw [hlloyd_zero]
    intro h0
    have h1 : 1 ≤ ‖(0 : EuclideanSpace ℝ (Fin 2))‖ := h0.1
    rw [norm_zero] at h1
    linarith
  exact ⟨hΩ_compact, hΩ_not_conv, hΩ_int, hρ_smooth, hρ_pos, hμ_real, hy₀_mem,
    hlloyd_zero, hlloyd_not_mem⟩

private lemma continuous_geodesicDist_left {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ geodesicDist C w x) := by
  have hlip : LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hC.2.1.le⟩ (fun w ↦ geodesicDist C w x) := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    change |geodesicDist C w₁ x - geodesicDist C w₂ x| ≤ δ⁻¹ * dist w₁ w₂
    rw [abs_sub_le_iff]
    have h1 := geodesicDist_triangle hC w₁ w₂ x
    have h2 := geodesicDist_triangle hC w₂ w₁ x
    have u1 := geodesicDist_le_inv_mul_dist hC w₁ w₂
    have u2 := geodesicDist_le_inv_mul_dist hC w₂ w₁
    rw [dist_comm w₂ w₁] at u2
    exact ⟨by linarith, by linarith⟩
  exact hlip.continuous

private lemma lloyd_limit_point_centroid_of_cost_gen {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (cost : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcost_nn : ∀ x w, 0 ≤ cost x w)
    (hcost_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      cost p.1 p.2))
    (hassign : ∀ (w : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin K),
      cost x (w (ProbabilityTheory.genVoronoiAssign (fun u g ↦ geodesicDist C g u) w x)) ≤
        cost x (w j))
    (y_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d))
    (hyΩ : ∀ n : ℕ, ∀ k : Fin K, y_seq n k ∈ Ω)
    (Allowed : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → Prop)
    (hself : ∀ n : ℕ, ∀ k : Fin K, Allowed n k (y_seq n k))
    (hstep : ∀ n : ℕ, ∀ k : Fin K, ∀ z : EuclideanSpace ℝ (Fin d), Allowed n k z →
      ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, cost x (y_seq (n + 1) k)
          ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, cost x z ∂(densityMeasure Ω ρ))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (yStar : Fin K → EuclideanSpace ℝ (Fin d))
    (hlim : Tendsto (fun n ↦ y_seq (φ n)) atTop (𝓝 yStar))
    (hnull : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k) = 0)
    (Target : Fin K → EuclideanSpace ℝ (Fin d) → Prop)
    (htarget_Ω : ∀ k : Fin K, ∀ z : EuclideanSpace ℝ (Fin d), Target k z → z ∈ Ω)
    (htarget_ev : ∀ k : Fin K, ∀ z : EuclideanSpace ℝ (Fin d), Target k z →
      ∀ᶠ n in atTop, Allowed (φ n) k z) :
    (∀ k : Fin K, yStar k ∈ Ω) ∧
    (∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)), Target k z →
      ∫ x in geodesicVoronoiCell C Ω yStar k, cost x (yStar k) ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiCell C Ω yStar k, cost x z ∂(densityMeasure Ω ρ)) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  have hyStarΩ : ∀ k : Fin K, yStar k ∈ Ω := fun k ↦
    hΩ_compact.isClosed.mem_of_tendsto ((continuous_apply k).continuousAt.tendsto.comp hlim)
      (Filter.Eventually.of_forall fun n ↦ hyΩ (φ n) k)
  let R : (Fin K → EuclideanSpace ℝ (Fin d)) → Fin K → Set (EuclideanSpace ℝ (Fin d)) :=
    geodesicVoronoiPartition C Ω
  let Φ : (Fin K → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦
    ∑ k : Fin K, ∫ x in R w k, cost x (w k) ∂μ
  have hΦ_eq_inf : ∀ w, Φ w =
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ cost x (w k)) ∂μ := by
    intro w
    have hcont : Continuous
        (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ cost x (w k))) :=
      continuous_finset_inf'_real Finset.univ Finset.univ_nonempty (fun k x ↦ cost x (w k))
        fun k _ ↦ hcost_cont.comp (continuous_id.prodMk continuous_const)
    have hint : IntegrableOn
        (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ cost x (w k))) Ω μ :=
      integrableOn_of_continuousOn_isCompact hΩ_compact hcont.continuousOn
    have h1 := MeasureTheory.integral_iUnion
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet w)
      (geodesicVoronoiPartition_pairwiseDisjoint C Ω w)
      (by rw [geodesicVoronoiPartition_iUnion]; exact hint)
    rw [geodesicVoronoiPartition_iUnion, tsum_fintype] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ (setIntegral_congr_fun
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet w k) fun x hx ↦ ?_).symm
    have hxk := (mem_geodesicVoronoiPartition_iff C Ω w k x).mp hx |>.2
    refine le_antisymm (Finset.inf'_le (fun l : Fin K ↦ cost x (w l)) (Finset.mem_univ k))
      (Finset.le_inf' Finset.univ_nonempty (fun l : Fin K ↦ cost x (w l)) fun l _ ↦ ?_)
    have hmin := hassign w x l
    rwa [hxk] at hmin
  have hΦ_le_sum : ∀ w w', Φ w' ≤ ∑ j : Fin K, ∫ x in R w j, cost x (w' j) ∂μ := by
    intro w w'
    rw [hΦ_eq_inf w']
    have hcont : Continuous
        (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ cost x (w' j))) :=
      continuous_finset_inf'_real Finset.univ Finset.univ_nonempty (fun j x ↦ cost x (w' j))
        fun j _ ↦ hcost_cont.comp (continuous_id.prodMk continuous_const)
    have hint : IntegrableOn
        (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ cost x (w' j))) Ω μ :=
      integrableOn_of_continuousOn_isCompact hΩ_compact hcont.continuousOn
    have h1 := MeasureTheory.integral_iUnion
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet w)
      (geodesicVoronoiPartition_pairwiseDisjoint C Ω w)
      (by rw [geodesicVoronoiPartition_iUnion]; exact hint)
    rw [geodesicVoronoiPartition_iUnion, tsum_fintype] at h1
    rw [h1]
    refine Finset.sum_le_sum fun j _ ↦ setIntegral_mono_on
      (hint.mono_set ((geodesicVoronoiPartition_subset_cell C Ω w j).trans Set.inter_subset_left))
      ((integrableOn_of_continuousOn_isCompact hΩ_compact
        (hcost_cont.comp (continuous_id.prodMk continuous_const)).continuousOn).mono_set
        ((geodesicVoronoiPartition_subset_cell C Ω w j).trans Set.inter_subset_left))
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet w j)
      fun x _ ↦ Finset.inf'_le (fun l : Fin K ↦ cost x (w' l)) (Finset.mem_univ j)
  have hE_anti : Antitone (fun n : ℕ ↦ Φ (y_seq n)) := antitone_nat_of_succ_le fun n ↦
    (hΦ_le_sum (y_seq n) (y_seq (n + 1))).trans
      (Finset.sum_le_sum fun k _ ↦ hstep n k (y_seq n k) (hself n k))
  have hE_bdd : BddBelow (Set.range (fun n : ℕ ↦ Φ (y_seq n))) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact Finset.sum_nonneg fun k _ ↦ setIntegral_nonneg
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet (y_seq n) k)
      fun x _ ↦ hcost_nn x (y_seq n k)⟩
  have hE_lim : Tendsto (fun n : ℕ ↦ Φ (y_seq n)) atTop (𝓝 (⨅ n, Φ (y_seq n))) :=
    tendsto_atTop_ciInf hE_anti hE_bdd
  have hdrop : Tendsto (fun n ↦ Φ (y_seq (φ n)) - Φ (y_seq (φ n + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Φ (y_seq (φ n))) atTop (𝓝 (⨅ n, Φ (y_seq n))) := hE_lim.comp hφ
    have hφ_succ : Tendsto (fun n ↦ φ n + 1) atTop atTop := by
      rw [tendsto_atTop_atTop] at hφ ⊢
      intro b
      obtain ⟨N, hN⟩ := hφ b
      exact ⟨N, fun n hn ↦ (hN n hn).trans (Nat.le_succ _)⟩
    have h2 : Tendsto (fun n ↦ Φ (y_seq (φ n + 1))) atTop (𝓝 (⨅ n, Φ (y_seq n))) :=
      hE_lim.comp hφ_succ
    have hsub := h1.sub h2
    rwa [sub_self] at hsub
  have hae := ae_strict_voronoi_of_null_ties hΩ_compact.measurableSet hnull
  have hae_mem : ∀ k : Fin K, ∀ᵐ x ∂μ,
      ∀ᶠ n in atTop, (x ∈ R (y_seq (φ n)) k ↔ x ∈ geodesicVoronoiCell C Ω yStar k) := fun k ↦ by
    filter_upwards [hae] with x ⟨hxΩ, hx_strict⟩
    let assign : (Fin K → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → Fin K :=
      ProbabilityTheory.genVoronoiAssign (fun u g ↦ geodesicDist C g u)
    let k₀ := assign yStar x
    have hxk₀ : x ∈ R yStar k₀ := ⟨hxΩ, rfl⟩
    have hlt_all : ∀ j : Fin K, j ≠ k₀ →
        geodesicDist C (yStar k₀) x < geodesicDist C (yStar j) x := hx_strict k₀ hxk₀
    have hev_all : ∀ᶠ n in atTop, ∀ j : Fin K, j ≠ k₀ →
        geodesicDist C (y_seq (φ n) k₀) x < geodesicDist C (y_seq (φ n) j) x :=
      eventually_all.mpr fun j ↦ by
        by_cases hjk₀ : j = k₀
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hjk₀ h
        · have hcont : Continuous (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
              geodesicDist C (w j) x - geodesicDist C (w k₀) x) :=
            ((continuous_geodesicDist_left hC x).comp (continuous_apply j)).sub
              ((continuous_geodesicDist_left hC x).comp (continuous_apply k₀))
          have h0 : 0 < geodesicDist C (yStar j) x - geodesicDist C (yStar k₀) x :=
            sub_pos.mpr (hlt_all j hjk₀)
          have hev_w : ∀ᶠ w in 𝓝 yStar,
              0 < geodesicDist C (w j) x - geodesicDist C (w k₀) x :=
            (isOpen_lt continuous_const hcont).mem_nhds h0
          filter_upwards [hlim.eventually hev_w] with n hn _
          exact sub_pos.mp hn
    filter_upwards [hev_all] with n hn
    have hassign_n : assign (y_seq (φ n)) x = k₀ := by
      rw [ProbabilityTheory.genVoronoiAssign_eq_iff, ProbabilityTheory.isInGenVoronoiCell_iff]
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases hjk₀ : j = k₀
        · subst hjk₀; exact le_rfl
        · exact (hn j hjk₀).le
      · exact hn j (ne_of_lt hj)
    have hmem_Rn : x ∈ R (y_seq (φ n)) k ↔ k = k₀ := by
      simp only [R, mem_geodesicVoronoiPartition_iff]
      exact ⟨fun h ↦ h.2.symm.trans hassign_n, fun h ↦ ⟨hxΩ, h ▸ hassign_n⟩⟩
    have hmem_Vk : x ∈ geodesicVoronoiCell C Ω yStar k ↔ k = k₀ := by
      constructor
      · intro hV
        by_contra hne
        have hlt := hlt_all k hne
        have hle := (mem_geodesicVoronoiCell_iff C Ω yStar k x).mp hV |>.2 k₀
        linarith
      · intro h
        rw [h]
        exact geodesicVoronoiPartition_subset_cell C Ω yStar k₀ hxk₀
    rw [hmem_Rn, hmem_Vk]
  obtain ⟨B_c, hBc_bd⟩ := (hΩ_compact.prod hΩ_compact).exists_bound_of_continuousOn
    hcost_cont.continuousOn
  have hBc_nn : 0 ≤ B_c := by
    obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := ⟨yStar 0, hyStarΩ 0⟩
    exact (norm_nonneg _).trans (hBc_bd (x₀, x₀) ⟨hx₀, hx₀⟩)
  refine ⟨hyStarΩ, fun k z hz ↦ ?_⟩
  have hzΩ : z ∈ Ω := htarget_Ω k z hz
  have hVk_meas : MeasurableSet (geodesicVoronoiCell C Ω yStar k) :=
    geodesicVoronoiCell_measurableSet hC hΩ_compact.measurableSet yStar k
  have hRn_meas : ∀ n : ℕ, MeasurableSet (R (y_seq n) k) :=
    fun n ↦ geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet (y_seq n) k
  have hstep_ineq : ∀ᶠ n in atTop,
      (∫ x in R (y_seq (φ n)) k, cost x (y_seq (φ n) k) ∂μ) -
        (Φ (y_seq (φ n)) - Φ (y_seq (φ n + 1))) ≤
      ∫ x in R (y_seq (φ n)) k, cost x z ∂μ := by
    filter_upwards [htarget_ev k z hz] with n hn_allow
    have h1 := hΦ_le_sum (y_seq (φ n)) (y_seq (φ n + 1))
    have h2 : ∑ j : Fin K, ∫ x in R (y_seq (φ n)) j, cost x (y_seq (φ n + 1) j) ∂μ ≤
        (∫ x in R (y_seq (φ n)) k, cost x z ∂μ) +
          ∑ j ∈ Finset.univ.erase k,
            ∫ x in R (y_seq (φ n)) j, cost x (y_seq (φ n) j) ∂μ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      refine add_le_add (hstep (φ n) k z hn_allow) (Finset.sum_le_sum fun j _ ↦
        hstep (φ n) j (y_seq (φ n) j) (hself (φ n) j))
    have hsplit : Φ (y_seq (φ n)) =
        (∫ x in R (y_seq (φ n)) k, cost x (y_seq (φ n) k) ∂μ) +
          ∑ j ∈ Finset.univ.erase k,
            ∫ x in R (y_seq (φ n)) j, cost x (y_seq (φ n) j) ∂μ := by
      dsimp only [Φ]
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
    linarith
  have htend_lhs : Tendsto
      (fun n ↦ ∫ x in R (y_seq (φ n)) k, cost x (y_seq (φ n) k) ∂μ)
      atTop (𝓝 (∫ x in geodesicVoronoiCell C Ω yStar k, cost x (yStar k) ∂μ)) := by
    have hrew : ∀ n, ∫ x in R (y_seq (φ n)) k, cost x (y_seq (φ n) k) ∂μ =
        ∫ x, (R (y_seq (φ n)) k).indicator (fun u ↦ cost u (y_seq (φ n) k)) x ∂μ := fun n ↦
      (MeasureTheory.integral_indicator (hRn_meas (φ n))).symm
    have htar : ∫ x in geodesicVoronoiCell C Ω yStar k, cost x (yStar k) ∂μ =
        ∫ x, (geodesicVoronoiCell C Ω yStar k).indicator (fun u ↦ cost u (yStar k)) x ∂μ :=
      (MeasureTheory.integral_indicator hVk_meas).symm
    simp_rw [hrew]
    rw [htar]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B_c)
      (fun n ↦
        (hcost_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.indicator
          (hRn_meas (φ n)))
      (integrable_const B_c)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ R (y_seq (φ n)) k
        · rw [Set.indicator_of_mem hx]
          exact hBc_bd (x, y_seq (φ n) k)
            ⟨(geodesicVoronoiPartition_subset_cell C Ω (y_seq (φ n)) k hx).1, hyΩ (φ n) k⟩
        · simpa [Set.indicator_of_notMem hx] using hBc_nn)
      ?_
    filter_upwards [hae_mem k] with x hx_ev
    have hy_k : Tendsto (fun n ↦ y_seq (φ n) k) atTop (𝓝 (yStar k)) :=
      (continuous_apply k).continuousAt.tendsto.comp hlim
    have hc_tend : Tendsto (fun n ↦ cost x (y_seq (φ n) k)) atTop (𝓝 (cost x (yStar k))) :=
      (hcost_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hy_k
    by_cases hxV : x ∈ geodesicVoronoiCell C Ω yStar k
    · have hx_ev' : ∀ᶠ n in atTop, x ∈ R (y_seq (φ n)) k := by
        filter_upwards [hx_ev] with n hn; exact hn.mpr hxV
      rw [Set.indicator_of_mem hxV]
      refine hc_tend.congr' ?_
      filter_upwards [hx_ev'] with n hn
      exact (Set.indicator_of_mem hn (fun u ↦ cost u (y_seq (φ n) k))).symm
    · have hx_ev' : ∀ᶠ n in atTop, x ∉ R (y_seq (φ n)) k := by
        filter_upwards [hx_ev] with n hn; exact fun hc ↦ hxV (hn.mp hc)
      rw [Set.indicator_of_notMem hxV]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx_ev'] with n hn
      exact (Set.indicator_of_notMem hn (fun u ↦ cost u (y_seq (φ n) k))).symm
  have htend_rhs : Tendsto
      (fun n ↦ ∫ x in R (y_seq (φ n)) k, cost x z ∂μ)
      atTop (𝓝 (∫ x in geodesicVoronoiCell C Ω yStar k, cost x z ∂μ)) := by
    have hrew : ∀ n, ∫ x in R (y_seq (φ n)) k, cost x z ∂μ =
        ∫ x, (R (y_seq (φ n)) k).indicator (fun u ↦ cost u z) x ∂μ := fun n ↦
      (MeasureTheory.integral_indicator (hRn_meas (φ n))).symm
    have htar : ∫ x in geodesicVoronoiCell C Ω yStar k, cost x z ∂μ =
        ∫ x, (geodesicVoronoiCell C Ω yStar k).indicator (fun u ↦ cost u z) x ∂μ :=
      (MeasureTheory.integral_indicator hVk_meas).symm
    simp_rw [hrew]
    rw [htar]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B_c)
      (fun n ↦
        (hcost_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.indicator
          (hRn_meas (φ n)))
      (integrable_const B_c)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ R (y_seq (φ n)) k
        · rw [Set.indicator_of_mem hx]
          exact hBc_bd (x, z)
            ⟨(geodesicVoronoiPartition_subset_cell C Ω (y_seq (φ n)) k hx).1, hzΩ⟩
        · simpa [Set.indicator_of_notMem hx] using hBc_nn)
      ?_
    filter_upwards [hae_mem k] with x hx_ev
    by_cases hxV : x ∈ geodesicVoronoiCell C Ω yStar k
    · have hx_ev' : ∀ᶠ n in atTop, x ∈ R (y_seq (φ n)) k := by
        filter_upwards [hx_ev] with n hn; exact hn.mpr hxV
      rw [Set.indicator_of_mem hxV]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx_ev'] with n hn
      exact (Set.indicator_of_mem hn (fun u ↦ cost u z)).symm
    · have hx_ev' : ∀ᶠ n in atTop, x ∉ R (y_seq (φ n)) k := by
        filter_upwards [hx_ev] with n hn; exact fun hc ↦ hxV (hn.mp hc)
      rw [Set.indicator_of_notMem hxV]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx_ev'] with n hn
      exact (Set.indicator_of_notMem hn (fun u ↦ cost u z)).symm
  exact le_of_tendsto_of_tendsto (by simpa only [sub_zero] using htend_lhs.sub hdrop)
    htend_rhs hstep_ineq

private lemma lloyd_limit_point_centroid_of_cost {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (cost : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcost_nn : ∀ x w, 0 ≤ cost x w)
    (hcost_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      cost p.1 p.2))
    (hassign : ∀ (w : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin K),
      cost x (w (ProbabilityTheory.genVoronoiAssign (fun u g ↦ geodesicDist C g u) w x)) ≤
        cost x (w j))
    (y_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d))
    (hyΩ : ∀ n : ℕ, ∀ k : Fin K, y_seq n k ∈ Ω)
    (hstep : ∀ n : ℕ, ∀ k : Fin K, ∀ z ∈ Ω,
      ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, cost x (y_seq (n + 1) k)
          ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, cost x z ∂(densityMeasure Ω ρ))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (yStar : Fin K → EuclideanSpace ℝ (Fin d))
    (hlim : Tendsto (fun n ↦ y_seq (φ n)) atTop (𝓝 yStar))
    (hnull : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k) = 0) :
    (∀ k : Fin K, yStar k ∈ Ω) ∧
    (∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)), z ∈ geodesicVoronoiCell C Ω yStar k →
      ∫ x in geodesicVoronoiCell C Ω yStar k, cost x (yStar k) ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiCell C Ω yStar k, cost x z ∂(densityMeasure Ω ρ)) :=
  lloyd_limit_point_centroid_of_cost_gen hC hΩ_compact hρ_int cost hcost_nn hcost_cont hassign
    y_seq hyΩ (fun _ _ z ↦ z ∈ Ω) hyΩ hstep φ hφ yStar hlim hnull
    (fun k z ↦ z ∈ geodesicVoronoiCell C Ω yStar k) (fun _ _ hz ↦ hz.1)
    (fun _ _ hz ↦ Filter.Eventually.of_forall fun _ ↦ hz.1)

private lemma lloyd_limit_point_centroid_of_cell_cost {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (cost : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcost_nn : ∀ x w, 0 ≤ cost x w)
    (hcost_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      cost p.1 p.2))
    (hassign : ∀ (w : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin K),
      cost x (w (ProbabilityTheory.genVoronoiAssign (fun u g ↦ geodesicDist C g u) w x)) ≤
        cost x (w j))
    (y_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d))
    (hyΩ : ∀ n : ℕ, ∀ k : Fin K, y_seq n k ∈ Ω)
    (hstep_cell : ∀ n : ℕ, ∀ k : Fin K, ∀ z ∈ geodesicVoronoiCell C Ω (y_seq n) k,
      ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, cost x (y_seq (n + 1) k)
          ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, cost x z ∂(densityMeasure Ω ρ))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (yStar : Fin K → EuclideanSpace ℝ (Fin d))
    (hlim : Tendsto (fun n ↦ y_seq (φ n)) atTop (𝓝 yStar))
    (hnull : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k) = 0)
    (hreg : ∀ k : Fin K,
      geodesicVoronoiCell C Ω yStar k ⊆
        closure {w ∈ Ω | ∀ j : Fin K, j ≠ k →
          geodesicDist C (yStar k) w < geodesicDist C (yStar j) w}) :
    (∀ k : Fin K, yStar k ∈ Ω) ∧
    (∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)), z ∈ geodesicVoronoiCell C Ω yStar k →
      ∫ x in geodesicVoronoiCell C Ω yStar k, cost x (yStar k) ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiCell C Ω yStar k, cost x z ∂(densityMeasure Ω ρ)) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  let S_strict : Fin K → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    {w ∈ Ω | ∀ j : Fin K, j ≠ k → geodesicDist C (yStar k) w < geodesicDist C (yStar j) w}
  have hself : ∀ n : ℕ, ∀ k : Fin K, y_seq n k ∈ geodesicVoronoiCell C Ω (y_seq n) k :=
    fun n k ↦ (mem_geodesicVoronoiCell_iff C Ω (y_seq n) k (y_seq n k)).mpr ⟨hyΩ n k, fun j ↦ by
      rw [geodesicDist_self (hC.2.2.1 (y_seq n k))]
      exact geodesicDist_nonneg C (y_seq n j) (y_seq n k)⟩
  have htarget_ev : ∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)), z ∈ S_strict k →
      ∀ᶠ n in atTop, z ∈ geodesicVoronoiCell C Ω (y_seq (φ n)) k := by
    intro k z ⟨hzΩ, hz_strict⟩
    have hev_le : ∀ᶠ n in atTop, ∀ j : Fin K,
        geodesicDist C (y_seq (φ n) k) z ≤ geodesicDist C (y_seq (φ n) j) z :=
      eventually_all.mpr fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; exact Filter.Eventually.of_forall fun _ ↦ le_rfl
        · have hcont : Continuous (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
              geodesicDist C (w j) z - geodesicDist C (w k) z) :=
            ((continuous_geodesicDist_left hC z).comp (continuous_apply j)).sub
              ((continuous_geodesicDist_left hC z).comp (continuous_apply k))
          have h0 : 0 < geodesicDist C (yStar j) z - geodesicDist C (yStar k) z :=
            sub_pos.mpr (hz_strict j hjk)
          filter_upwards [hlim.eventually ((isOpen_lt continuous_const hcont).mem_nhds h0)]
            with n hn
          exact (sub_pos.mp hn).le
    filter_upwards [hev_le] with n hn
    exact (mem_geodesicVoronoiCell_iff C Ω (y_seq (φ n)) k z).mpr ⟨hzΩ, hn⟩
  obtain ⟨hyStarΩ, hstrict_min⟩ := lloyd_limit_point_centroid_of_cost_gen hC hΩ_compact hρ_int
    cost hcost_nn hcost_cont hassign y_seq hyΩ
    (fun n k z ↦ z ∈ geodesicVoronoiCell C Ω (y_seq n) k) hself hstep_cell
    φ hφ yStar hlim hnull (fun k z ↦ z ∈ S_strict k) (fun _ _ hz ↦ hz.1) htarget_ev
  refine ⟨hyStarΩ, fun k z hz ↦ ?_⟩
  let V_k := geodesicVoronoiCell C Ω yStar k
  have hVk_meas : MeasurableSet V_k :=
    geodesicVoronoiCell_measurableSet hC hΩ_compact.measurableSet yStar k
  have hF_cont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ ∫ x in V_k, cost x w ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨B_z, hBz_bd⟩ :=
      (hΩ_compact.prod (isCompact_closedBall z₀ 1)).exists_bound_of_continuousOn
      hcost_cont.continuousOn
    have hBz_nn : 0 ≤ B_z := by
      obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := ⟨yStar 0, hyStarΩ 0⟩
      exact (norm_nonneg _).trans
        (hBz_bd (x₀, z₀) ⟨hx₀, Metric.mem_closedBall_self zero_le_one⟩)
    have hrew : ∀ w, ∫ x in V_k, cost x w ∂μ =
        ∫ x, V_k.indicator (fun u ↦ cost u w) x ∂μ := fun w ↦
      (MeasureTheory.integral_indicator hVk_meas).symm
    simp_rw [hrew]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_z)
      (Filter.Eventually.of_forall fun w ↦
        (hcost_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.indicator
          hVk_meas)
      ?_ (integrable_const B_z) ?_
    · filter_upwards [Metric.closedBall_mem_nhds z₀ zero_lt_one] with w hw
      filter_upwards with x
      by_cases hx : x ∈ V_k
      · rw [Set.indicator_of_mem hx]
        exact hBz_bd (x, w) ⟨hx.1, hw⟩
      · simpa [Set.indicator_of_notMem hx] using hBz_nn
    · filter_upwards with x
      by_cases hx : x ∈ V_k
      · simp_rw [Set.indicator_of_mem hx]
        exact (hcost_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto
      · simp_rw [Set.indicator_of_notMem hx]
        exact tendsto_const_nhds
  have hclosed : IsClosed
      {w : EuclideanSpace ℝ (Fin d) | ∫ x in V_k, cost x (yStar k) ∂μ ≤ ∫ x in V_k, cost x w ∂μ} :=
    isClosed_le continuous_const hF_cont
  exact closure_minimal (fun w hw ↦ hstrict_min k w hw) hclosed (hreg k hz)

private lemma continuous_geodesicDist_pair {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      geodesicDist C p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  have hδ : 0 < δ := hC.2.1
  refine ⟨ε * δ / 2, by positivity, fun q hq ↦ ?_⟩
  have h1 := geodesicDist_triangle hC q.1 p.1 p.2
  have h2 := geodesicDist_triangle hC p.1 q.1 p.2
  have h3 := geodesicDist_triangle hC q.1 q.2 p.2
  have h4 := geodesicDist_triangle hC q.1 p.2 q.2
  have u1 := geodesicDist_le_inv_mul_dist hC q.1 p.1
  have u2 := geodesicDist_le_inv_mul_dist hC p.1 q.1
  have u3 := geodesicDist_le_inv_mul_dist hC q.2 p.2
  have u4 := geodesicDist_le_inv_mul_dist hC p.2 q.2
  rw [dist_comm p.1 q.1] at u2
  rw [dist_comm p.2 q.2] at u4
  have dq1 : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
  have dq2 : dist q.2 p.2 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hd : δ⁻¹ * dist q p < ε / 2 := by
    calc δ⁻¹ * dist q p < δ⁻¹ * (ε * δ / 2) := mul_lt_mul_of_pos_left hq (inv_pos.mpr hC.2.1)
      _ = ε / 2 := by field_simp [hC.2.1.ne']
  have hdiff : |geodesicDist C q.1 q.2 - geodesicDist C p.1 p.2| ≤
      δ⁻¹ * dist q.1 p.1 + δ⁻¹ * dist q.2 p.2 := by
    rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  rw [Real.dist_eq]
  linarith [mul_le_mul_of_nonneg_left dq1 (inv_nonneg.mpr hC.2.1.le),
    mul_le_mul_of_nonneg_left dq2 (inv_nonneg.mpr hC.2.1.le)]

/-- For convex `Ω`, pairwise distinct generators `y`, and positive cell masses, every Euclidean
Voronoi cell `V(y_k)` lies in the closure of its strict Voronoi interior
`{w ∈ Ω | ∀ j ≠ k, d(y_k, w) < d(y_j, w)}`, discharging the boundary-regularity hypothesis
`hreg` of `geodesic_lloyd_limit_point_cell_hj_solution` and
`geodesic_l2_lloyd_limit_point_cell_hj_solution`. -/
theorem euclideanVoronoiCell_subset_closure_strict {d K : ℕ} [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω) (hΩ_meas : MeasurableSet Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    {y : Fin K → EuclideanSpace ℝ (Fin d)} (hy_inj : Pairwise fun i j ↦ y i ≠ y j)
    (hM_pos : ∀ k : Fin K,
      0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω y k))
    (k : Fin K) :
    geodesicVoronoiCell euclideanControlField Ω y k ⊆
      closure {w ∈ Ω | ∀ j : Fin K, j ≠ k →
        geodesicDist euclideanControlField (y k) w <
          geodesicDist euclideanControlField (y j) w} := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  let V_k := geodesicVoronoiCell euclideanControlField Ω y k
  let R_k := geodesicVoronoiPartition euclideanControlField Ω y k
  let S_strict : Set (EuclideanSpace ℝ (Fin d)) :=
    {w ∈ Ω | ∀ j : Fin K, j ≠ k →
      geodesicDist euclideanControlField (y k) w < geodesicDist euclideanControlField (y j) w}
  have hnull : ∀ i : Fin K, μ (geodesicVoronoiCell euclideanControlField Ω y i \
      geodesicVoronoiPartition euclideanControlField Ω y i) = 0 :=
    fun i ↦ euclidean_voronoi_tie_null Ω ρ y hy_inj i
  have hae := ae_strict_voronoi_of_null_ties hΩ_meas hnull
  have hex_strict : ∃ x₀ ∈ Ω, ∀ j : Fin K, j ≠ k →
      geodesicDist euclideanControlField (y k) x₀ <
        geodesicDist euclideanControlField (y j) x₀ := by
    by_contra hnone
    push Not at hnone
    have hae_not_Rk : ∀ᵐ x ∂μ, x ∉ R_k := by
      filter_upwards [hae] with x ⟨hxΩ, hx_strict⟩ hxRk
      obtain ⟨j, hjk, hj_le⟩ := hnone x hxΩ
      exact absurd (hx_strict k hxRk j hjk) (not_lt.mpr hj_le)
    have hRk0 : μ R_k = 0 := measure_mono_null (fun _ hx ↦ not_not.mpr hx) (ae_iff.mp hae_not_Rk)
    have hVk_real0 : μ.real V_k = 0 := by
      rw [measureReal_eq_of_subset_ae_eq
        (geodesicVoronoiPartition_subset_cell euclideanControlField Ω y k) (hnull k)]
      change (μ R_k).toReal = 0
      rw [hRk0, ENNReal.toReal_zero]
    exact absurd (hM_pos k) (by rw [hVk_real0]; exact lt_irrefl 0)
  obtain ⟨x₀, hx₀Ω, hx₀_strict⟩ := hex_strict
  intro z hzVk
  obtain ⟨hzΩ, hz_le⟩ := (mem_geodesicVoronoiCell_iff euclideanControlField Ω y k z).mp hzVk
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • z + t • x₀
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have h0 : γ 0 = z := by simp [γ]
    exact h0 ▸ (hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S_strict := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine ⟨hΩ_conv hzΩ hx₀Ω (sub_nonneg.mpr ht.2.le) ht.1.le (by ring), fun j hjk ↦ ?_⟩
    have hsq_diff : ∀ w : EuclideanSpace ℝ (Fin d),
        ‖w - y k‖ ^ 2 - ‖w - y j‖ ^ 2 =
          2 * ⟪w, y j - y k⟫ - (‖y j‖ ^ 2 - ‖y k‖ ^ 2) := fun w ↦ by
      rw [norm_sub_sq_real w (y k), norm_sub_sq_real w (y j), inner_sub_right]
      ring
    have hz_sq : ‖z - y k‖ ^ 2 - ‖z - y j‖ ^ 2 ≤ 0 := by
      have h1 := hz_le j
      rw [(geodesicDist_euclidean (y k) z).1, (geodesicDist_euclidean (y j) z).1,
        dist_comm (y k) z, dist_comm (y j) z, dist_eq_norm, dist_eq_norm] at h1
      nlinarith [norm_nonneg (z - y k), norm_nonneg (z - y j)]
    have hx₀_sq : ‖x₀ - y k‖ ^ 2 - ‖x₀ - y j‖ ^ 2 < 0 := by
      have h1 := hx₀_strict j hjk
      rw [(geodesicDist_euclidean (y k) x₀).1, (geodesicDist_euclidean (y j) x₀).1,
        dist_comm (y k) x₀, dist_comm (y j) x₀, dist_eq_norm, dist_eq_norm] at h1
      nlinarith [norm_nonneg (x₀ - y k), norm_nonneg (x₀ - y j)]
    have hγ_sq : ‖γ t - y k‖ ^ 2 - ‖γ t - y j‖ ^ 2 =
        (1 - t) * (‖z - y k‖ ^ 2 - ‖z - y j‖ ^ 2) +
          t * (‖x₀ - y k‖ ^ 2 - ‖x₀ - y j‖ ^ 2) := by
      rw [hsq_diff (γ t), hsq_diff z, hsq_diff x₀]
      dsimp only [γ]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring
    have hγ_lt : ‖γ t - y k‖ ^ 2 < ‖γ t - y j‖ ^ 2 := by
      have h1 : (1 - t) * (‖z - y k‖ ^ 2 - ‖z - y j‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) hz_sq
      have h2 : t * (‖x₀ - y k‖ ^ 2 - ‖x₀ - y j‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg ht.1 hx₀_sq
      linarith
    rw [(geodesicDist_euclidean (y k) (γ t)).1, (geodesicDist_euclidean (y j) (γ t)).1,
      dist_comm (y k) (γ t), dist_comm (y j) (γ t), dist_eq_norm, dist_eq_norm,
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact hγ_lt
  exact mem_closure_of_tendsto htend hev_mem

private lemma tendstoUniformly_geodesicDist_subseq {d K : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {y_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d)}
    {φ : ℕ → ℕ} {yStar : Fin K → EuclideanSpace ℝ (Fin d)}
    (hlim : Tendsto (fun n ↦ y_seq (φ n)) atTop (𝓝 yStar)) :
    ∀ k : Fin K, TendstoUniformly (fun n x ↦ geodesicDist C (y_seq (φ n) k) x)
      (fun x ↦ geodesicDist C (yStar k) x) atTop := fun k ↦ by
  have hstab := (eikonal_viscosity_stability hC
    ((continuous_apply k).continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds (x := (0 : ℝ)))).1
  simpa only [neg_zero, zero_add, Function.comp_apply] using hstab

/-- General `(L, δ)`-admissible $L^1$ Lloyd limit-point convergence (Theorem 2.3 part 2):
for any $L^1$ Lloyd sequence `y_seq` in compact `Ω`, any limit point `yStar` at which Voronoi
boundary ties have `π`-measure zero yields an `IsGCVT`, a solution of `\eqref{eq:gendist_MFG}`
(`IsGCVTHJSolution`), and uniform convergence of the viscosity eikonal value functions
`u_{n, k}(x) = d_C(y_{seq}(\varphi(n))_k, x)`. -/
theorem geodesic_lloyd_limit_point_hj_solution {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d))
    (hyΩ : ∀ n : ℕ, ∀ k : Fin K, y_seq n k ∈ Ω)
    (hstep : ∀ n : ℕ, ∀ k : Fin K, ∀ z ∈ Ω,
      ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, geodesicDist C (y_seq (n + 1) k) x
          ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, geodesicDist C z x
          ∂(densityMeasure Ω ρ))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (yStar : Fin K → EuclideanSpace ℝ (Fin d))
    (hlim : Tendsto (fun n ↦ y_seq (φ n)) atTop (𝓝 yStar))
    (hnull_yStar : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k) = 0) :
    (∀ k : Fin K, yStar k ∈ Ω) ∧
    IsGCVT C Ω ρ yStar ∧
    IsGCVTHJSolution C Ω ρ (fun k x ↦ geodesicDist C (yStar k) x) yStar
      (geodesicVoronoiCell C Ω yStar) ∧
    (∀ k : Fin K, TendstoUniformly (fun n x ↦ geodesicDist C (y_seq (φ n) k) x)
      (fun x ↦ geodesicDist C (yStar k) x) atTop) := by
  have hcont_pair : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      geodesicDist C p.2 p.1) :=
    (continuous_geodesicDist_pair hC).comp continuous_swap
  obtain ⟨hyStarΩ, hcent⟩ := lloyd_limit_point_centroid_of_cost hC hΩ_compact hρ_int
    (fun x w ↦ geodesicDist C w x) (fun _ _ ↦ geodesicDist_nonneg C _ _) hcont_pair
    (fun w x j ↦ ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
      (fun u g ↦ geodesicDist C g u) w x j)
    y_seq hyΩ hstep φ hφ yStar hlim hnull_yStar
  have hgcvt : IsGCVT C Ω ρ yStar := fun k ↦ by
    refine ⟨?_, hcent k⟩
    rw [mem_geodesicVoronoiCell_iff]
    exact ⟨hyStarΩ k, fun j ↦ by
      rw [geodesicDist_self (hC.2.2.1 (yStar k))]; exact geodesicDist_nonneg C (yStar j) (yStar k)⟩
  exact ⟨hyStarΩ, hgcvt, prop_gendist_equivalence_forward hC Ω ρ yStar hgcvt,
    tendstoUniformly_geodesicDist_subseq hC hlim⟩

/-- General `(L, δ)`-admissible $L^2$ Lloyd limit-point convergence for centrally symmetric
control fields `C`: any limit point `yStar` of an $L^2$ Lloyd sequence in compact `Ω` with null
boundary ties at `yStar` yields an `IsL2GCVT`, a solution of `IsL2GCVTHJSolution`, and uniform
convergence of `x ↦ d_C(y_{seq}(\varphi(n))_k, x)`. -/
theorem geodesic_l2_lloyd_limit_point_hj_solution {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (hsym : IsCentrallySymmetricControl C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d))
    (hyΩ : ∀ n : ℕ, ∀ k : Fin K, y_seq n k ∈ Ω)
    (hstep : ∀ n : ℕ, ∀ k : Fin K, ∀ z ∈ Ω,
      ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, geodesicDist C x (y_seq (n + 1) k) ^ 2
          ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, geodesicDist C x z ^ 2
          ∂(densityMeasure Ω ρ))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (yStar : Fin K → EuclideanSpace ℝ (Fin d))
    (hlim : Tendsto (fun n ↦ y_seq (φ n)) atTop (𝓝 yStar))
    (hnull_yStar : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k) = 0) :
    (∀ k : Fin K, yStar k ∈ Ω) ∧
    IsL2GCVT C Ω ρ yStar ∧
    IsL2GCVTHJSolution C Ω ρ (fun k x ↦ geodesicDist C (yStar k) x) yStar
      (geodesicVoronoiCell C Ω yStar) ∧
    (∀ k : Fin K, TendstoUniformly (fun n x ↦ geodesicDist C (y_seq (φ n) k) x)
      (fun x ↦ geodesicDist C (yStar k) x) atTop) := by
  have hcont_pair : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      geodesicDist C p.1 p.2 ^ 2) := (continuous_geodesicDist_pair hC).pow 2
  obtain ⟨hyStarΩ, hcent⟩ := lloyd_limit_point_centroid_of_cost hC hΩ_compact hρ_int
    (fun x w ↦ geodesicDist C x w ^ 2) (fun _ _ ↦ sq_nonneg _) hcont_pair
    (fun w x j ↦ by
      have hmin := ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
        (fun u g ↦ geodesicDist C g u) w x j
      rw [geodesicDist_comm hsym x _, geodesicDist_comm hsym x (w j)]
      exact pow_le_pow_left₀ (geodesicDist_nonneg C _ _) hmin 2)
    y_seq hyΩ hstep φ hφ yStar hlim hnull_yStar
  have hl2 : IsL2GCVT C Ω ρ yStar := fun k ↦ by
    refine ⟨?_, hcent k⟩
    rw [mem_geodesicVoronoiCell_iff]
    exact ⟨hyStarΩ k, fun j ↦ by
      rw [geodesicDist_self (hC.2.2.1 (yStar k))]; exact geodesicDist_nonneg C (yStar j) (yStar k)⟩
  exact ⟨hyStarΩ, hl2, prop_l2_gendist_equivalence_forward hC Ω ρ yStar hl2,
    tendstoUniformly_geodesicDist_subseq hC hlim⟩

/-- Cell-restricted `(L, δ)`-admissible $L^1$ Lloyd limit-point convergence (Theorem 2.3 part 2
matching Definition 2.1 `\eqref{eq:gcvt_def}`): for any sequence `y_seq` in compact `Ω` whose
updates minimize `z ↦ ∫_{R_k(y_n)} d_C(z, x) dπ(x)` over `z ∈ V_k(y_n)`, any limit point `yStar`
with `π`-null boundary ties and `V_k(yStar) ⊆ closure {w ∈ Ω | ∀ j ≠ k, d_C(yStar k, w) <
d_C(yStar j, w)}` yields an `IsGCVT`, a solution of `IsGCVTHJSolution` (`\eqref{eq:gendist_MFG}`),
and uniform convergence of `x ↦ d_C(y_{seq}(\varphi(n))_k, x)`. -/
theorem geodesic_lloyd_limit_point_cell_hj_solution {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d))
    (hyΩ : ∀ n : ℕ, ∀ k : Fin K, y_seq n k ∈ Ω)
    (hstep_cell : ∀ n : ℕ, ∀ k : Fin K, ∀ z ∈ geodesicVoronoiCell C Ω (y_seq n) k,
      ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, geodesicDist C (y_seq (n + 1) k) x
          ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, geodesicDist C z x
          ∂(densityMeasure Ω ρ))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (yStar : Fin K → EuclideanSpace ℝ (Fin d))
    (hlim : Tendsto (fun n ↦ y_seq (φ n)) atTop (𝓝 yStar))
    (hnull_yStar : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k) = 0)
    (hreg : ∀ k : Fin K,
      geodesicVoronoiCell C Ω yStar k ⊆
        closure {w ∈ Ω | ∀ j : Fin K, j ≠ k →
          geodesicDist C (yStar k) w < geodesicDist C (yStar j) w}) :
    (∀ k : Fin K, yStar k ∈ Ω) ∧
    IsGCVT C Ω ρ yStar ∧
    IsGCVTHJSolution C Ω ρ (fun k x ↦ geodesicDist C (yStar k) x) yStar
      (geodesicVoronoiCell C Ω yStar) ∧
    (∀ k : Fin K, TendstoUniformly (fun n x ↦ geodesicDist C (y_seq (φ n) k) x)
      (fun x ↦ geodesicDist C (yStar k) x) atTop) := by
  have hcont_pair : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      geodesicDist C p.2 p.1) :=
    (continuous_geodesicDist_pair hC).comp continuous_swap
  obtain ⟨hyStarΩ, hcent⟩ := lloyd_limit_point_centroid_of_cell_cost hC hΩ_compact hρ_int
    (fun x w ↦ geodesicDist C w x) (fun _ _ ↦ geodesicDist_nonneg C _ _) hcont_pair
    (fun w x j ↦ ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
      (fun u g ↦ geodesicDist C g u) w x j)
    y_seq hyΩ hstep_cell φ hφ yStar hlim hnull_yStar hreg
  have hgcvt : IsGCVT C Ω ρ yStar := fun k ↦ by
    refine ⟨?_, hcent k⟩
    rw [mem_geodesicVoronoiCell_iff]
    exact ⟨hyStarΩ k, fun j ↦ by
      rw [geodesicDist_self (hC.2.2.1 (yStar k))]; exact geodesicDist_nonneg C (yStar j) (yStar k)⟩
  exact ⟨hyStarΩ, hgcvt, prop_gendist_equivalence_forward hC Ω ρ yStar hgcvt,
    tendstoUniformly_geodesicDist_subseq hC hlim⟩

/-- Cell-restricted `(L, δ)`-admissible $L^2$ Lloyd limit-point convergence for centrally symmetric
control fields `C`: for any sequence `y_seq` in compact `Ω` whose updates minimize
`z ↦ ∫_{R_k(y_n)} d_C(x, z)^2 dπ(x)` over `z ∈ V_k(y_n)`, any limit point `yStar` with `π`-null
boundary ties and `V_k(yStar) ⊆ closure {w ∈ Ω | ∀ j ≠ k, d_C(yStar k, w) < d_C(yStar j, w)}`
yields an `IsL2GCVT`, a solution of `IsL2GCVTHJSolution`, and uniform convergence of
`x ↦ d_C(y_{seq}(\varphi(n))_k, x)`. -/
theorem geodesic_l2_lloyd_limit_point_cell_hj_solution {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (hsym : IsCentrallySymmetricControl C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d))
    (hyΩ : ∀ n : ℕ, ∀ k : Fin K, y_seq n k ∈ Ω)
    (hstep_cell : ∀ n : ℕ, ∀ k : Fin K, ∀ z ∈ geodesicVoronoiCell C Ω (y_seq n) k,
      ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, geodesicDist C x (y_seq (n + 1) k) ^ 2
          ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω (y_seq n) k, geodesicDist C x z ^ 2
          ∂(densityMeasure Ω ρ))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (yStar : Fin K → EuclideanSpace ℝ (Fin d))
    (hlim : Tendsto (fun n ↦ y_seq (φ n)) atTop (𝓝 yStar))
    (hnull_yStar : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell C Ω yStar k \ geodesicVoronoiPartition C Ω yStar k) = 0)
    (hreg : ∀ k : Fin K,
      geodesicVoronoiCell C Ω yStar k ⊆
        closure {w ∈ Ω | ∀ j : Fin K, j ≠ k →
          geodesicDist C (yStar k) w < geodesicDist C (yStar j) w}) :
    (∀ k : Fin K, yStar k ∈ Ω) ∧
    IsL2GCVT C Ω ρ yStar ∧
    IsL2GCVTHJSolution C Ω ρ (fun k x ↦ geodesicDist C (yStar k) x) yStar
      (geodesicVoronoiCell C Ω yStar) ∧
    (∀ k : Fin K, TendstoUniformly (fun n x ↦ geodesicDist C (y_seq (φ n) k) x)
      (fun x ↦ geodesicDist C (yStar k) x) atTop) := by
  have hcont_pair : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      geodesicDist C p.1 p.2 ^ 2) := (continuous_geodesicDist_pair hC).pow 2
  obtain ⟨hyStarΩ, hcent⟩ := lloyd_limit_point_centroid_of_cell_cost hC hΩ_compact hρ_int
    (fun x w ↦ geodesicDist C x w ^ 2) (fun _ _ ↦ sq_nonneg _) hcont_pair
    (fun w x j ↦ by
      have hmin := ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
        (fun u g ↦ geodesicDist C g u) w x j
      rw [geodesicDist_comm hsym x _, geodesicDist_comm hsym x (w j)]
      exact pow_le_pow_left₀ (geodesicDist_nonneg C _ _) hmin 2)
    y_seq hyΩ hstep_cell φ hφ yStar hlim hnull_yStar hreg
  have hl2 : IsL2GCVT C Ω ρ yStar := fun k ↦ by
    refine ⟨?_, hcent k⟩
    rw [mem_geodesicVoronoiCell_iff]
    exact ⟨hyStarΩ k, fun j ↦ by
      rw [geodesicDist_self (hC.2.2.1 (yStar k))]; exact geodesicDist_nonneg C (yStar j) (yStar k)⟩
  exact ⟨hyStarΩ, hl2, prop_l2_gendist_equivalence_forward hC Ω ρ yStar hl2,
    tendstoUniformly_geodesicDist_subseq hC hlim⟩

end LloydConvergence

end Papers.arxiv_2106_10663
