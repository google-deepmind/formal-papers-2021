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

public import Papers.arxiv_2106_10663.GeodesicMetric

/-!
# Geodesic Power Diagrams and Capacity-Constrained Duality

Formalization of Section 3 of Camilli–Festa (`arXiv:2106.10663v3`)
covering geodesic power diagram cells and capacity-constrained convex duality (the $2K$-parameter
HJ equivalence, saddle-point characterization, and Euclidean capacity realization results live in
`PowerDiagramHJ.lean`):

* Covering, shift-invariance, central-symmetry target equivalence, and measurability of
  geodesic power diagram cells `V(y_k, w_k)` (`\eqref{eq:pw_def}`) and tie-broken partitions
  `geodesicPowerPartition`.
* Infimum representation, concavity, supergradient, and global maximizer existence for the
  capacity-constrained dual functional `\mathcal{F}(w)` (`\eqref{eq:pw_reg_func}`).
* First-order optimality (`\pi(V(y_i, w_i)) = c_i`) at dual maximizers with null boundary ties
  and capacity-constrained transport optimality (`\cite[Theorem 1]{levy_et_altri}`).

## Main declarations

* `geodesicPowerCell_iUnion`, `geodesicPowerCell_eq_voronoi_of_const_weights`,
  `geodesicPowerCell_shift_invariant`, `geodesicPowerCell_eq_target`,
  `geodesicPowerCell_measurableSet`, `mem_geodesicPowerCell_self_of_nonempty`,
  `exists_empty_geodesicPowerCell`: structural properties of geodesic power cells.
* `geodesicPowerPartition_subset_cell`, `geodesicPowerPartition_pairwiseDisjoint`,
  `geodesicPowerPartition_iUnion`, `geodesicPowerPartition_measurableSet`: measurability and
  partition properties of canonical tie-broken geodesic power cells.
* `powerDualFunctional_eq_inf_integral`, `concaveOn_powerDualFunctional`,
  `powerDualFunctional_supergradient_partition`, `powerDualFunctional_supergradient`,
  `exists_maximizer_powerDualFunctional`, `capacity_constraint_of_powerDualFunctional_max`:
  convex-duality analysis of `\mathcal{F}(w)`.
* `powerSaddleLagrangian_eq_cost_of_capacity`,
  `capacity_constrained_optimality_of_power_maximizer`: capacity-constrained transport optimality.

## Source correspondence

Read against `Camilli_Festa_17_5_22.tex` (`arXiv:2106.10663v3`):

* Section 3: `\eqref{eq:pw_def}`–`\eqref{eq:pw_reg_func}`,
  dual supergradient optimality, and capacity-constrained transport optimality
  (`\cite[Theorem 1]{levy_et_altri}`).

## Formalization notes

This module covers geodesic power-cell properties and the capacity-constrained dual variational
theory; the $2K$-parameter Hamilton–Jacobi equivalence, saddle-point characterization, and 1D/2D
Euclidean capacity realization results are separated into `PowerDiagramHJ.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section MeasureHelpers

private lemma integral_biUnion_finset {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Finset ι} {R : ι → Set α} {f : α → ℝ}
    (hdisj : (s : Set ι).PairwiseDisjoint R) (hmeas : ∀ i ∈ s, MeasurableSet (R i))
    (hint : IntegrableOn f (⋃ i ∈ s, R i) μ) :
    ∫ x in (⋃ i ∈ s, R i), f x ∂μ = ∑ i ∈ s, ∫ x in R i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsub_a : R a ⊆ ⋃ i ∈ insert a s, R i :=
      Set.subset_iUnion₂_of_subset a (Finset.mem_insert_self a s) Subset.rfl
    have hsub_s : (⋃ i ∈ s, R i) ⊆ ⋃ i ∈ insert a s, R i :=
      Set.iUnion₂_mono' fun i hi ↦ ⟨i, Finset.mem_insert_of_mem hi, Subset.rfl⟩
    have hdisj_as : Disjoint (R a) (⋃ i ∈ s, R i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (ne_of_mem_of_not_mem hi ha).symm
    have hmeas_s : MeasurableSet (⋃ i ∈ s, R i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    have hUnion : (⋃ i ∈ insert a s, R i) = R a ∪ ⋃ i ∈ s, R i := by ext x; simp
    rw [hUnion, MeasureTheory.setIntegral_union hdisj_as hmeas_s (hint.mono_set hsub_a)
      (hint.mono_set hsub_s), Finset.sum_insert ha,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)) (hint.mono_set hsub_s)]

private lemma integral_iUnion_fintype {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {R : ι → Set α} {f : α → ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j)) (hmeas : ∀ i : ι, MeasurableSet (R i))
    (hint : IntegrableOn f (⋃ i : ι, R i) μ) :
    ∫ x in (⋃ i : ι, R i), f x ∂μ = ∑ i : ι, ∫ x in R i, f x ∂μ := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset ι), R i) = ⋃ i : ι, R i := by simp
  rw [← huniv] at hint ⊢
  exact integral_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i) hint

private lemma setIntegral_eq_of_subset_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hsub : A ⊆ B) (_hB : MeasurableSet B) (hnull : μ (B \ A) = 0) (f : α → ℝ) :
    ∫ x in B, f x ∂μ = ∫ x in A, f x ∂μ := by
  have hae : A =ᵐ[μ] B := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull)
    change ¬(x ∈ A ↔ x ∈ B) at hx
    by_cases hA : x ∈ A
    · exact False.elim (hx ⟨fun _ ↦ hsub hA, fun _ ↦ hA⟩)
    · by_cases hB' : x ∈ B
      · exact ⟨hB', hA⟩
      · exact False.elim (hx ⟨fun h ↦ False.elim (hA h), fun h ↦ False.elim (hB' h)⟩)
  exact (MeasureTheory.setIntegral_congr_set hae).symm

private lemma measureReal_eq_of_subset_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hsub : A ⊆ B) (hB : MeasurableSet B) (hnull : μ (B \ A) = 0) :
    μ.real B = μ.real A := by
  simpa using setIntegral_eq_of_subset_ae_eq hsub hB hnull (fun _ ↦ (1 : ℝ))

private lemma isFiniteMeasure_densityMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_int : IntegrableOn ρ Ω volume) : IsFiniteMeasure (densityMeasure Ω ρ) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.setLIntegral_univ]
  exact lt_of_le_of_lt (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (ρ x)) hρ_int.2

private lemma integrableOn_of_continuousOn_isCompact {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hΩ : IsCompact Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f Ω) : IntegrableOn f Ω μ := by
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hf
  exact IntegrableOn.of_bound (measure_lt_top μ Ω) (hf.aestronglyMeasurable hΩ.measurableSet) C
    (ae_restrict_of_forall_mem hΩ.measurableSet hC)

private lemma continuous_finset_inf'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
      have hcongr : (fun x ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) := by
        ext x; exact Finset.inf'_cons hs (fun i ↦ f i x)
      rw [hcongr]
      exact (hf a (Finset.mem_cons_self a s)).min (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integrableOn_finset_inf_dist_sub {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) :
    IntegrableOn
      (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - w i))
      Ω μ :=
  integrableOn_of_continuousOn_isCompact hΩ_compact
    (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
      (fun i x ↦ geodesicDist C (y i) x - w i) fun i _ ↦
        (lipschitzWith_geodesicDist_right hC (y i)).continuous.sub continuous_const).continuousOn

private lemma integrableOn_geodesicDist_sub_const {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ Ω)
    (z : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    IntegrableOn (fun x ↦ geodesicDist C z x - a) S μ :=
  (integrableOn_of_continuousOn_isCompact hΩ_compact
    ((lipschitzWith_geodesicDist_right hC z).continuous.sub continuous_const).continuousOn).mono_set
    hS

private lemma setIntegral_geodesicDist_sub_const {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ Ω)
    (z : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    ∫ x in S, (geodesicDist C z x - a) ∂μ = (∫ x in S, geodesicDist C z x ∂μ) - μ.real S * a := by
  have hint_d : IntegrableOn (fun x ↦ geodesicDist C z x) S μ :=
    (integrableOn_of_continuousOn_isCompact hΩ_compact
      (lipschitzWith_geodesicDist_right hC z).continuous.continuousOn).mono_set hS
  rw [integral_sub hint_d (integrableOn_const : IntegrableOn (fun _ ↦ a) S μ),
    MeasureTheory.setIntegral_const, smul_eq_mul]

private lemma tendsto_measureReal_iInter_atTop {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : ℕ → Set α}
    (hs : ∀ n : ℕ, MeasurableSet (s n)) (hm : Antitone s) :
    Filter.Tendsto (fun n : ℕ ↦ μ.real (s n)) Filter.atTop (𝓝 (μ.real (⋂ n : ℕ, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ (⋂ n : ℕ, s n))).comp
    (MeasureTheory.tendsto_measure_iInter_atTop (fun n ↦ (hs n).nullMeasurableSet) hm
      ⟨0, measure_ne_top μ (s 0)⟩)

end MeasureHelpers

section PowerDiagramsAndDuality

variable {d K : ℕ}

/-- The geodesic power diagram cells `V(y_k, w_k)` cover `Ω` whenever `0 < K`. -/
theorem geodesicPowerCell_iUnion [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) :
    ⋃ k : Fin K, geodesicPowerCell C Ω y w k = Ω := by
  ext x; simp only [Set.mem_iUnion, mem_geodesicPowerCell_iff]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin K ↦ geodesicDist C (y j) x - w j)
  exact ⟨k, hx, fun j ↦ hk ▸
    Finset.inf'_le (fun l : Fin K ↦ geodesicDist C (y l) x - w l) (Finset.mem_univ j)⟩

/-- Equal weights reduce geodesic power cells to geodesic Voronoi cells (Section 3). -/
theorem geodesicPowerCell_eq_voronoi_of_const_weights
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w₀ : ℝ) (k : Fin K) :
    geodesicPowerCell C Ω y (fun _ ↦ w₀) k = geodesicVoronoiCell C Ω y k := by
  ext x; simp only [mem_geodesicPowerCell_iff, mem_geodesicVoronoiCell_iff, sub_le_sub_iff_right]

/-- Shifting all weights by a common constant leaves every geodesic power cell unchanged. -/
theorem geodesicPowerCell_shift_invariant
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) (c : ℝ) (k : Fin K) :
    geodesicPowerCell C Ω y (fun j ↦ w j + c) k = geodesicPowerCell C Ω y w k := by
  ext x; simp only [mem_geodesicPowerCell_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Under central symmetry of `C`, the power cell `V(y_k, w_k)` defined via `d_C(y_k, x) - w_k`
coincides with `{x ∈ Ω | ∀ j, d_C(x, y_k) - w_k ≤ d_C(x, y_j) - w_j}`. -/
theorem geodesicPowerCell_eq_target
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hsym : IsCentrallySymmetricControl C) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) (k : Fin K) :
    geodesicPowerCell C Ω y w k =
      {x ∈ Ω | ∀ j : Fin K, geodesicDist C x (y k) - w k ≤ geodesicDist C x (y j) - w j} := by
  ext x; simp only [mem_geodesicPowerCell_iff, Set.mem_ofPred_eq, geodesicDist_comm hsym]

/-- Under `(L, δ)`-admissibility, every geodesic power cell `V(y_k, w_k)` is measurable when `Ω`
is measurable. -/
theorem geodesicPowerCell_measurableSet
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) (k : Fin K) :
    MeasurableSet (geodesicPowerCell C Ω y w k) := by
  have heq : geodesicPowerCell C Ω y w k =
      Ω ∩ ⋂ j : Fin K, {x | geodesicDist C (y k) x - w k ≤ geodesicDist C (y j) x - w j} := by
    ext x; simp [mem_geodesicPowerCell_iff]
  rw [heq]
  exact hΩ.inter (MeasurableSet.iInter fun j ↦ (isClosed_le
    ((lipschitzWith_geodesicDist_right hC (y k)).continuous.sub continuous_const)
    ((lipschitzWith_geodesicDist_right hC (y j)).continuous.sub continuous_const)).measurableSet)

/-- Whenever a geodesic power cell `V(y_k, w_k)` is nonempty and `y_k ∈ Ω`, the generator `y_k`
belongs to `V(y_k, w_k)` (Section 3). -/
theorem mem_geodesicPowerCell_self_of_nonempty
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {y : Fin K → EuclideanSpace ℝ (Fin d)}
    {w : Fin K → ℝ} {k : Fin K} (hyΩ : y k ∈ Ω)
    (hne : (geodesicPowerCell C Ω y w k).Nonempty) :
    y k ∈ geodesicPowerCell C Ω y w k := by
  obtain ⟨x, hx⟩ := hne
  rw [mem_geodesicPowerCell_iff] at hx ⊢
  refine ⟨hyΩ, fun j ↦ ?_⟩
  linarith [hx.2 j, geodesicDist_triangle hC (y j) (y k) x, geodesicDist_self (hC.2.2.1 (y k))]

/-- Unlike geodesic Voronoi cells, geodesic power cells can be empty even when all generators
lie in `Ω`, with the generator of an empty cell belonging to another power cell (Section 3). -/
theorem exists_empty_geodesicPowerCell :
    ∃ (C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)))
      (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (y : Fin 2 → EuclideanSpace ℝ (Fin 1)) (w : Fin 2 → ℝ),
      IsAdmissibleControlField C 1 1 ∧ (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧
      geodesicPowerCell C Ω y w 1 = ∅ ∧ y 1 ∈ geodesicPowerCell C Ω y w 0 := by
  let B0 : ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Metric.closedBall 0 1, convex_closedBall 0 1, isCompact_closedBall 0 1,
      Metric.nonempty_closedBall.mpr zero_le_one⟩
  let C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ B0
  let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
  let w : Fin 2 → ℝ := ![0, -2]
  have hC : IsAdmissibleControlField C 1 1 := ⟨zero_lt_one, zero_lt_one,
    fun _ ↦ Metric.mem_closedBall_self zero_le_one, fun _ _ ↦ by simp [C], fun _ ↦ Subset.rfl⟩
  have hd_eq : ∀ u v : EuclideanSpace ℝ (Fin 1), geodesicDist C u v = dist u v := fun u v ↦
    le_antisymm (by simpa using geodesicDist_le_inv_mul_dist hC u v)
      (by simpa using dist_le_mul_geodesicDist_of_bounded hC zero_lt_one (fun _ ↦ Subset.rfl) u v)
  have hy1_norm : ‖y 1‖ = 1 := by
    have hsq : ‖y 1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp [y]
    nlinarith [norm_nonneg (y 1)]
  have hdist01 : dist (y 0) (y 1) = 1 := by rw [show y 0 = 0 from rfl, dist_zero_left, hy1_norm]
  refine ⟨C, Set.univ, y, w, hC, fun _ ↦ Set.mem_univ _, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    change (0 : ℝ) = 1 at h0; norm_num at h0
  · ext x
    simp only [mem_geodesicPowerCell_iff, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
    refine fun _ ↦ ⟨0, ?_⟩
    rw [hd_eq, hd_eq, show w 0 = 0 from rfl, show w 1 = -2 from rfl]
    linarith [dist_triangle (y 0) (y 1) x]
  · rw [mem_geodesicPowerCell_iff]
    refine ⟨Set.mem_univ _, fun j ↦ ?_⟩
    fin_cases j
    · exact le_rfl
    · rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, hd_eq, hd_eq, hdist01, dist_self,
        show w 0 = 0 from rfl, show w 1 = -2 from rfl]
      linarith

/-- Each canonical tie-broken power cell `geodesicPowerPartition C Ω y w k` is contained in
`geodesicPowerCell C Ω y w k`. -/
lemma geodesicPowerPartition_subset_cell [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) (k : Fin K) :
    geodesicPowerPartition C Ω y w k ⊆ geodesicPowerCell C Ω y w k := by
  intro x hx; rw [mem_geodesicPowerPartition_iff] at hx; rw [mem_geodesicPowerCell_iff]
  refine ⟨hx.1, ?_⟩; rw [← hx.2]
  exact ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
    (fun u (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 u - p.2)
    (fun j ↦ (y j, w j)) x

/-- The canonical tie-broken power cells `geodesicPowerPartition C Ω y w k` are pairwise
disjoint. -/
lemma geodesicPowerPartition_pairwiseDisjoint [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) :
    Pairwise fun k₁ k₂ ↦
      Disjoint (geodesicPowerPartition C Ω y w k₁) (geodesicPowerPartition C Ω y w k₂) :=
  fun _ _ hne ↦ ((ProbabilityTheory.isGenVoronoiSetPartition_preimage_genVoronoiAssign
    (fun x (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 x - p.2)
    (fun j ↦ (y j, w j))).2.1 hne).mono Set.inter_subset_right Set.inter_subset_right

/-- The canonical tie-broken power cells partition `Ω`. -/
lemma geodesicPowerPartition_iUnion [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) :
    ⋃ k : Fin K, geodesicPowerPartition C Ω y w k = Ω := by
  ext x; simp only [mem_geodesicPowerPartition_iff, Set.mem_iUnion]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩

/-- Each canonical tie-broken power cell is measurable when `Ω` is measurable and `C` is
`(L, δ)`-admissible. -/
lemma geodesicPowerPartition_measurableSet [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) (k : Fin K) :
    MeasurableSet (geodesicPowerPartition C Ω y w k) := by
  have heq : geodesicPowerPartition C Ω y w k =
      Ω ∩ ((⋂ j : Fin K, {x | geodesicDist C (y k) x - w k ≤ geodesicDist C (y j) x - w j}) ∩
        (⋂ j : Fin K, ⋂ (_ : j < k),
          {x | geodesicDist C (y k) x - w k < geodesicDist C (y j) x - w j})) := by
    ext x; simp only [mem_geodesicPowerPartition_iff, Set.mem_inter_iff,
      ProbabilityTheory.genVoronoiAssign_eq_iff, ProbabilityTheory.isInGenVoronoiCell_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact hΩ.inter (MeasurableSet.inter
    (MeasurableSet.iInter fun j ↦ (isClosed_le
      ((lipschitzWith_geodesicDist_right hC (y k)).continuous.sub continuous_const)
      ((lipschitzWith_geodesicDist_right hC (y j)).continuous.sub continuous_const)).measurableSet)
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (isOpen_lt
      ((lipschitzWith_geodesicDist_right hC (y k)).continuous.sub continuous_const)
      ((lipschitzWith_geodesicDist_right hC (y j)).continuous.sub continuous_const)).measurableSet))

private lemma setIntegral_geodesicPowerPartition_inf_dist_sub [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) (i : Fin K) :
    ∫ x in geodesicPowerPartition C Ω y w i,
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x - w j) ∂μ =
    ∫ x in geodesicPowerPartition C Ω y w i, (geodesicDist C (y i) x - w i) ∂μ := by
  refine setIntegral_congr_fun
    (geodesicPowerPartition_measurableSet hC hΩ_compact.measurableSet y w i) fun x hx ↦ ?_
  have hxi := (mem_geodesicPowerPartition_iff C Ω y w i x).mp hx |>.2
  rw [← hxi]
  exact (ProbabilityTheory.loss_genVoronoiAssign_eq_inf'
    (fun u (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 u - p.2)
    (fun j ↦ (y j, w j)) x).symm

/-- Infimum representation of the dual functional `\mathcal{F}(w)` (`\eqref{eq:pw_reg_func}`):
`\mathcal{F}(w) = \int_\Omega \min_i (d_C(y_i, x) - w_i)\,d\pi(x) + \sum_i c_i w_i`. -/
theorem powerDualFunctional_eq_inf_integral [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c w : Fin K → ℝ) :
    powerDualFunctional C Ω ρ y c w =
      (∫ x in Ω,
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - w i)
          ∂(densityMeasure Ω ρ)) + ∑ i : Fin K, c i * w i := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  have h1 := integral_iUnion_fintype (μ := μ) (geodesicPowerPartition_pairwiseDisjoint C Ω y w)
    (geodesicPowerPartition_measurableSet hC hΩ_compact.measurableSet y w)
    (by
      rw [geodesicPowerPartition_iUnion]
      exact integrableOn_finset_inf_dist_sub hC hΩ_compact y w)
  rw [geodesicPowerPartition_iUnion] at h1
  have hcell_int : ∀ i : Fin K,
      ∫ x in geodesicPowerPartition C Ω y w i,
        Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x - w j) ∂μ =
      (∫ x in geodesicPowerPartition C Ω y w i, geodesicDist C (y i) x ∂μ) -
        w i * μ.real (geodesicPowerPartition C Ω y w i) := fun i ↦ by
    have hsub_i := (geodesicPowerPartition_subset_cell C Ω y w i).trans Set.inter_subset_left
    rw [setIntegral_geodesicPowerPartition_inf_dist_sub hC hΩ_compact y w i,
      setIntegral_geodesicDist_sub_const hC hΩ_compact hsub_i (y i) (w i), mul_comm (μ.real _)]
  rw [powerDualFunctional_def, h1]
  simp_rw [hcell_int, mul_sub, Finset.sum_sub_distrib, mul_comm (w _) (c _)]
  ring

/-- Concavity of the dual functional `w ↦ \mathcal{F}(w)` (`\eqref{eq:pw_reg_func}`) on `ℝ^K`. -/
theorem concaveOn_powerDualFunctional [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    ConcaveOn ℝ Set.univ (powerDualFunctional C Ω ρ y c) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  rw [powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c (a • w₁ + b • w₂),
    powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c w₁,
    powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c w₂]
  have hint1 := integrableOn_finset_inf_dist_sub (μ := μ) hC hΩ_compact y w₁
  have hint2 := integrableOn_finset_inf_dist_sub (μ := μ) hC hΩ_compact y w₂
  have hint_comb := integrableOn_finset_inf_dist_sub (μ := μ) hC hΩ_compact y (a • w₁ + b • w₂)
  have hpt : ∀ x ∈ Ω,
      a * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - w₁ i) +
        b * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - w₂ i) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin K ↦ geodesicDist C (y i) x - (a • w₁ + b • w₂) i) := fun x _ ↦
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
      have hle1 := Finset.inf'_le (fun j : Fin K ↦ geodesicDist C (y j) x -
        w₁ j) (Finset.mem_univ i)
      have hle2 := Finset.inf'_le (fun j : Fin K ↦ geodesicDist C (y j) x -
        w₂ j) (Finset.mem_univ i)
      have hlin : a * (geodesicDist C (y i) x - w₁ i) + b * (geodesicDist C (y i) x - w₂ i) =
          geodesicDist C (y i) x - (a • w₁ + b • w₂) i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a * (geodesicDist C (y i) x - w₁ i) + b * (geodesicDist C (y i) x - w₂ i)
            = (a + b) * geodesicDist C (y i) x - (a * w₁ i + b * w₂ i) := by ring
          _ = geodesicDist C (y i) x - (a * w₁ i + b * w₂ i) := by rw [hab, one_mul]
      nlinarith
  have hint_ineq :
      a * (∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin K ↦ geodesicDist C (y i) x - w₁ i) ∂μ) +
        b * (∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin K ↦ geodesicDist C (y i) x - w₂ i) ∂μ) ≤
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin K ↦ geodesicDist C (y i) x - (a • w₁ + b • w₂) i) ∂μ := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add (hint1.const_mul a) (hint2.const_mul b)]
    exact setIntegral_mono_on ((hint1.const_mul a).add (hint2.const_mul b)) hint_comb
      hΩ_compact.measurableSet hpt
  have hsum_lin : a * (∑ i : Fin K, c i * w₁ i) + b * (∑ i : Fin K, c i * w₂ i) =
      ∑ i : Fin K, c i * (a • w₁ + b • w₂) i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [smul_eq_mul]; linarith

/-- Unconditional supergradient inequality for `\mathcal{F}(w)` on tie-broken power cells:
for all `w, w' : Fin K → ℝ`,
`\mathcal{F}(w') - \mathcal{F}(w) \le \sum_i (c_i - \pi(R_i(y, w))) (w'_i - w_i)`. -/
theorem powerDualFunctional_supergradient_partition [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c w w' : Fin K → ℝ) :
    powerDualFunctional C Ω ρ y c w' - powerDualFunctional C Ω ρ y c w ≤
      ∑ i : Fin K,
        (c i - (densityMeasure Ω ρ).real (geodesicPowerPartition C Ω y w i)) * (w' i - w i) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  rw [powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c w',
    powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c w]
  have hint_inf' := integrableOn_finset_inf_dist_sub (μ := μ) hC hΩ_compact y w'
  have h1 := integral_iUnion_fintype (μ := μ)
    (f := fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x -
      w' i))
    (geodesicPowerPartition_pairwiseDisjoint C Ω y w)
    (geodesicPowerPartition_measurableSet hC hΩ_compact.measurableSet y w)
    (by rwa [geodesicPowerPartition_iUnion])
  have h2 := integral_iUnion_fintype (μ := μ)
    (f := fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x -
      w i))
    (geodesicPowerPartition_pairwiseDisjoint C Ω y w)
    (geodesicPowerPartition_measurableSet hC hΩ_compact.measurableSet y w)
    (by
      rw [geodesicPowerPartition_iUnion]
      exact integrableOn_finset_inf_dist_sub hC hΩ_compact y w)
  rw [geodesicPowerPartition_iUnion] at h1 h2
  have hcell_bound : ∀ i : Fin K,
      (∫ x in geodesicPowerPartition C Ω y w i,
          Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x -
            w' j) ∂μ) -
        (∫ x in geodesicPowerPartition C Ω y w i,
          Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x - w j) ∂μ) ≤
      -(μ.real (geodesicPowerPartition C Ω y w i) * (w' i - w i)) := fun i ↦ by
    have hsub_i := (geodesicPowerPartition_subset_cell C Ω y w i).trans Set.inter_subset_left
    have hle_i := setIntegral_mono_on (hint_inf'.mono_set hsub_i)
      (integrableOn_geodesicDist_sub_const hC hΩ_compact hsub_i (y i) (w' i))
      (geodesicPowerPartition_measurableSet hC hΩ_compact.measurableSet y w i)
      fun x _ ↦ Finset.inf'_le (fun j : Fin K ↦ geodesicDist C (y j) x - w' j) (Finset.mem_univ i)
    rw [setIntegral_geodesicPowerPartition_inf_dist_sub hC hΩ_compact y w i,
      setIntegral_geodesicDist_sub_const hC hΩ_compact hsub_i (y i) (w i)]
    rw [setIntegral_geodesicDist_sub_const hC hΩ_compact hsub_i (y i) (w' i)] at hle_i
    linarith
  rw [h1, h2]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell_bound i
  simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum
  have hsum_c : (∑ i : Fin K, c i * w' i) - (∑ i : Fin K, c i * w i) =
      ∑ i : Fin K, (c i - μ.real (geodesicPowerPartition C Ω y w i)) * (w' i - w i) +
        ∑ i : Fin K, μ.real (geodesicPowerPartition C Ω y w i) * (w' i - w i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Supergradient inequality for `\mathcal{F}(w)` (Section 3, `\partial \mathcal{F}/\partial w_i =
c_i - \pi(V(y_i, w_i))`): whenever power boundary ties at `w` have `π`-measure zero,
`\mathcal{F}(w') - \mathcal{F}(w) \le \sum_i (c_i - \pi(V(y_i, w_i))) (w'_i - w_i)` for all `w'`. -/
theorem powerDualFunctional_supergradient [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c w w' : Fin K → ℝ)
    (hnull_w : ∀ i : Fin K,
      (densityMeasure Ω ρ) (geodesicPowerCell C Ω y w i \ geodesicPowerPartition C Ω y w i) = 0) :
    powerDualFunctional C Ω ρ y c w' - powerDualFunctional C Ω ρ y c w ≤
      ∑ i : Fin K,
        (c i - (densityMeasure Ω ρ).real (geodesicPowerCell C Ω y w i)) * (w' i - w i) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  refine (powerDualFunctional_supergradient_partition hC hΩ_compact hρ_int y c w w').trans_eq
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [measureReal_eq_of_subset_ae_eq (geodesicPowerPartition_subset_cell C Ω y w i)
    (geodesicPowerCell_measurableSet hC hΩ_compact.measurableSet y w i) (hnull_w i)]

private lemma powerDualFunctional_shift [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c w : Fin K → ℝ)
    (hc_sum : ∑ i : Fin K, c i = (densityMeasure Ω ρ).real Ω) (s : ℝ) :
    powerDualFunctional C Ω ρ y c (fun i ↦ w i - s) = powerDualFunctional C Ω ρ y c w := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  rw [powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c (fun i ↦ w i - s),
    powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c w]
  have hpt : ∀ x,
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - (w i - s)) =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - w i) + s :=
        fun x ↦ by
    apply le_antisymm
    · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : Fin K ↦ geodesicDist C (y i) x - w i)
      rw [hk₀]
      linarith [Finset.inf'_le (fun i : Fin K ↦ geodesicDist C (y i) x - (w i - s))
        (Finset.mem_univ k₀)]
    · exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
        linarith [Finset.inf'_le (fun j : Fin K ↦ geodesicDist C (y j) x - w j) (Finset.mem_univ i)]
  have hint_eq :
      (∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin K ↦ geodesicDist C (y i) x - (w i - s)) ∂μ) =
      (∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin K ↦ geodesicDist C (y i) x - w i) ∂μ) + μ.real Ω * s := by
    simp_rw [hpt]
    rw [integral_add (integrableOn_finset_inf_dist_sub (μ := μ) hC hΩ_compact y w)
      (integrableOn_const : IntegrableOn (fun _ ↦ s) Ω μ), MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_comm (μ.real Ω) s]
  have hsum_eq : ∑ i : Fin K, c i * (w i - s) =
      (∑ i : Fin K, c i * w i) - (densityMeasure Ω ρ).real Ω * s := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc_sum]
  rw [hint_eq, hsum_eq]; ring

private lemma continuous_powerDualFunctional [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    Continuous (powerDualFunctional C Ω ρ y c) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  have heq : powerDualFunctional C Ω ρ y c = fun w ↦
      (∫ x in Ω,
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - w i) ∂μ) +
      ∑ i : Fin K, c i * w i := by
    ext w; exact powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c w
  rw [heq]
  let LΦ : NNReal := ⟨μ.real Ω, ENNReal.toReal_nonneg⟩
  have hΦ_lip : LipschitzWith LΦ (fun w : Fin K → ℝ ↦
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin K ↦ geodesicDist C (y i) x - w i) ∂μ) := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    have hpt : ∀ x ∈ Ω,
        |Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - w₁ i) -
          Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - w₂ i)| ≤
        dist w₁ w₂ := fun x _ ↦ by
      rw [abs_sub_le_iff]
      have h1 : ∀ a b : Fin K → ℝ,
          Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - a i) -
            Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - b i) ≤
          dist a b := fun a b ↦ by
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : Fin K ↦ geodesicDist C (y i) x - b i)
        rw [hk₀]
        have hle := Finset.inf'_le (fun i : Fin K ↦ geodesicDist C (y i) x - a i)
          (Finset.mem_univ k₀)
        have hdist_k : dist (b k₀) (a k₀) ≤ dist b a := dist_le_pi_dist b a k₀
        rw [Real.dist_eq, dist_comm] at hdist_k
        linarith [(le_abs_self _).trans hdist_k]
      exact ⟨h1 w₁ w₂, by rw [dist_comm]; exact h1 w₂ w₁⟩
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub
      (integrableOn_finset_inf_dist_sub (μ := μ) hC hΩ_compact y w₁)
      (integrableOn_finset_inf_dist_sub (μ := μ) hC hΩ_compact y w₂), mul_comm]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ Ω) fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hpt x hx
  have hsum_cont : Continuous (fun w : Fin K → ℝ ↦ ∑ i ∈ Finset.univ, c i * w i) := by
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]; exact (continuous_const.mul (continuous_apply a)).add ih
  exact hΦ_lip.continuous.add hsum_cont

/-- Existence of a global maximizer of the dual functional `\mathcal{F}(w)`
(`\eqref{eq:pw_reg_func}`) on `ℝ^K` whenever `c_i > 0` and `\sum_i c_i = \pi(\Omega)`
(Section 3). -/
theorem exists_maximizer_powerDualFunctional [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ)
    (hc_pos : ∀ i : Fin K, 0 < c i)
    (hc_sum : ∑ i : Fin K, c i = (densityMeasure Ω ρ).real Ω) :
    ∃ w : Fin K → ℝ, ∀ w' : Fin K → ℝ,
      powerDualFunctional C Ω ρ y c w' ≤ powerDualFunctional C Ω ρ y c w := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  have hD_ex : ∀ i : Fin K, ∃ D_i : ℝ, ∀ x ∈ Ω, geodesicDist C (y i) x ≤ D_i := fun i ↦ by
    obtain ⟨D_i, hD_i⟩ := hΩ_compact.exists_bound_of_continuousOn
      (lipschitzWith_geodesicDist_right hC (y i)).continuous.continuousOn
    exact ⟨D_i, fun x hx ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hD_i x hx)⟩
  choose D_i hD_i using hD_ex
  let D : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty D_i)
  have hD_bound : ∀ i x, x ∈ Ω → geodesicDist C (y i) x ≤ D := fun i x hx ↦
    (hD_i i x hx).trans ((Finset.le_sup' D_i (Finset.mem_univ i)).trans (le_max_right _ _))
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hc_min_pos : 0 < c_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hc_pos i
  have hcoercive : ∀ w : Fin K → ℝ, (∀ i, 0 ≤ w i) → (∃ i₀, w i₀ = 0) →
      powerDualFunctional C Ω ρ y c w ≤
        μ.real Ω * D - c_min * Finset.univ.sup' Finset.univ_nonempty w := by
    intro w hw_nonneg ⟨i₀, hi₀⟩
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty w
    have hM_nonneg : 0 ≤ M := (hw_nonneg i₀).trans (Finset.le_sup' w (Finset.mem_univ i₀))
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    rw [powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c w]
    have hint_le : (∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin K ↦ geodesicDist C (y i) x - w i) ∂μ) ≤ μ.real Ω * (D - M) := by
      have hmono := setIntegral_mono_on (integrableOn_finset_inf_dist_sub (μ :=
        μ) hC hΩ_compact y w)
        (integrableOn_const : IntegrableOn (fun _ ↦ D - M) Ω μ) hΩ_compact.measurableSet
        fun x hx ↦ by
          have hle := Finset.inf'_le (fun i : Fin K ↦ geodesicDist C (y i) x - w i)
            (Finset.mem_univ i_max)
          linarith [hD_bound i_max x hx]
      rwa [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
    have hsum_le : ∑ i : Fin K, c i * w i ≤ (μ.real Ω - c_min) * M := by
      have hsplit_c : ∑ i : Fin K, c i = c i₀ + ∑ i ∈ Finset.univ.erase i₀, c i :=
        (Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)).symm
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i * w i) (Finset.mem_univ i₀), hi₀,
        mul_zero, zero_add]
      have herase : ∑ i ∈ Finset.univ.erase i₀, c i * w i ≤ ∑ i ∈ Finset.univ.erase i₀, c i * M :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ i)) (hc_pos i).le
      calc ∑ i ∈ Finset.univ.erase i₀, c i * w i
          ≤ (∑ i ∈ Finset.univ.erase i₀, c i) * M := herase.trans_eq (Finset.sum_mul _ _ _).symm
        _ ≤ (c i₀ - c_min) * M + (∑ i ∈ Finset.univ.erase i₀, c i) * M :=
          le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (Finset.inf'_le c (Finset.mem_univ i₀)))
            hM_nonneg)
        _ = (μ.real Ω - c_min) * M := by
          rw [← add_mul, sub_add_eq_add_sub, ← hsplit_c, hc_sum]
    linarith
  let F0 : ℝ := powerDualFunctional C Ω ρ y c 0
  let B : ℝ := max 0 ((μ.real Ω * D - F0) / c_min + 1)
  have hB_nonneg : 0 ≤ B := le_max_left _ _
  let box : Set (Fin K → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 B
  obtain ⟨w_star, _, hw_max⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMaxOn
    ⟨0, fun _ _ ↦ ⟨le_rfl, hB_nonneg⟩⟩
    (continuous_powerDualFunctional hC hΩ_compact hρ_int y c).continuousOn
  have hF0_le : F0 ≤ powerDualFunctional C Ω ρ y c w_star :=
    hw_max (fun _ _ ↦ ⟨le_rfl, hB_nonneg⟩)
  refine ⟨w_star, fun w' ↦ ?_⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w'
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty w'
  let w : Fin K → ℝ := fun i ↦ w' i - m
  have hw_shift := powerDualFunctional_shift hC hΩ_compact hρ_int y c w' hc_sum m
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ sub_nonneg.mpr (Finset.inf'_le w' (Finset.mem_univ i))
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  by_cases hMB : M ≤ B
  · rw [← hw_shift]
    exact hw_max fun i _ ↦ ⟨hw_nonneg i, (Finset.le_sup' w (Finset.mem_univ i)).trans hMB⟩
  · push Not at hMB
    have hgt : (μ.real Ω * D - F0) / c_min < M :=
      lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) (le_trans (le_max_right _ _) hMB.le)
    have hmul : μ.real Ω * D - F0 < c_min * M := by linarith [(div_lt_iff₀ hc_min_pos).mp hgt]
    have hbound := hcoercive w hw_nonneg ⟨i₀, sub_eq_zero.mpr hi₀.symm⟩
    rw [← hw_shift]; linarith

/-- First-order optimality of the dual functional `\mathcal{F}(w)` (Section 3): if `w` globally
maximizes `\mathcal{F}` on `ℝ^K` and power boundary ties at `w` have `π`-measure zero, then every
power cell satisfies the capacity constraint `\pi(V(y_i, w_i)) = c_i`. -/
theorem capacity_constraint_of_powerDualFunctional_max [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c w : Fin K → ℝ)
    (hmax : ∀ w' : Fin K → ℝ,
      powerDualFunctional C Ω ρ y c w' ≤ powerDualFunctional C Ω ρ y c w)
    (hnull_w : ∀ i : Fin K,
      (densityMeasure Ω ρ) (geodesicPowerCell C Ω y w i \ geodesicPowerPartition C Ω y w i) = 0) :
    ∀ i : Fin K, (densityMeasure Ω ρ).real (geodesicPowerCell C Ω y w i) = c i := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  intro i
  have ht_pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := fun n ↦ one_div_pos.mpr (by positivity)
  have hcell_meas : ∀ j : Fin K, MeasurableSet (geodesicPowerCell C Ω y w j) :=
    geodesicPowerCell_measurableSet hC hΩ_compact.measurableSet y w
  have hsum_upd : ∀ δw : ℝ,
      (∑ j : Fin K,
        (c j - μ.real (geodesicPowerPartition C Ω y (Function.update w i (w i + δw)) j)) *
          (w j - Function.update w i (w i + δw) j)) =
      -(c i - μ.real (geodesicPowerPartition C Ω y (Function.update w i (w i + δw)) i)) * δw := by
    intro δw
    rw [Finset.sum_eq_single i]
    · simp only [Function.update_self]; ring
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h_lower : c i ≤ μ.real (geodesicPowerCell C Ω y w i) := by
    let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
      (Ω ∩ {x | (geodesicDist C (y i) x - w i) -
        Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x - w j) ≤
        1 / (n + 1 : ℝ)}) \ geodesicPowerCell C Ω y w i
    have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
      have hcont : Continuous (fun x ↦
          (geodesicDist C (y i) x - w i) -
            Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x - w j)) :=
        ((lipschitzWith_geodesicDist_right hC (y i)).continuous.sub continuous_const).sub
          (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
            (fun j x ↦ geodesicDist C (y j) x - w j) fun j _ ↦
              (lipschitzWith_geodesicDist_right hC (y j)).continuous.sub continuous_const)
      exact (hΩ_compact.measurableSet.inter (isClosed_le hcont continuous_const).measurableSet).diff
        (hcell_meas i)
    have hE_anti : Antitone E := fun m n hmn x hx ↦ by
      have hmnR : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ⟨⟨hx.1.1, hx.1.2.trans hdiv⟩, hx.2⟩
    have hE_inter : (⋂ n : ℕ, E n) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases hxV : x ∈ geodesicPowerCell C Ω y w i
      · exact ⟨0, fun h ↦ h.2 hxV⟩
      · by_cases hxΩ : x ∈ Ω
        · have hpos : 0 < (geodesicDist C (y i) x - w i) - Finset.univ.inf' Finset.univ_nonempty
              (fun j : Fin K ↦ geodesicDist C (y j) x - w j) := by
            rw [sub_pos, lt_iff_not_ge]
            exact fun hle ↦ hxV ⟨hxΩ, fun j ↦ hle.trans
              (Finset.inf'_le (fun l : Fin K ↦ geodesicDist C (y l) x - w l) (Finset.mem_univ j))⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
          exact ⟨n, fun hxE ↦ by have hle0 : _ ≤ 1 / (n + 1 : ℝ) := hxE.1.2; linarith⟩
        · exact ⟨0, fun h ↦ hxΩ h.1.1⟩
    have hE_tendsto : Filter.Tendsto (fun n : ℕ ↦ μ.real (E n)) Filter.atTop (𝓝 0) := by
      simpa [hE_inter] using tendsto_measureReal_iInter_atTop hE_meas hE_anti
    refine ge_of_tendsto' (by simpa using tendsto_const_nhds.add hE_tendsto) fun n ↦ ?_
    let t : ℝ := 1 / (n + 1 : ℝ)
    let w' : Fin K → ℝ := Function.update w i (w i + t)
    have hsg := powerDualFunctional_supergradient_partition hC hΩ_compact hρ_int y c w' w
    have hsum := hsum_upd t
    have h0_le : 0 ≤ powerDualFunctional C Ω ρ y c w - powerDualFunctional C Ω ρ y c w' :=
      sub_nonneg.mpr (hmax w')
    have hci_le_part : c i ≤ μ.real (geodesicPowerPartition C Ω y w' i) := by
      have hmul : 0 ≤ (μ.real (geodesicPowerPartition C Ω y w' i) - c i) * t := by linarith
      linarith [nonneg_of_mul_nonneg_left hmul (ht_pos n)]
    have hsub_union :
        geodesicPowerPartition C Ω y w' i ⊆ geodesicPowerCell C Ω y w i ∪ E n := by
      intro x hx
      by_cases hxV : x ∈ geodesicPowerCell C Ω y w i
      · exact Or.inl hxV
      · refine Or.inr ⟨⟨(geodesicPowerPartition_subset_cell C Ω y w' i hx).1, ?_⟩, hxV⟩
        dsimp only [Set.mem_ofPred_eq]
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun j : Fin K ↦ geodesicDist C (y j) x - w j)
        rw [hk₀]
        have hcell' := (mem_geodesicPowerCell_iff C Ω y w' i x).mp
          (geodesicPowerPartition_subset_cell C Ω y w' i hx) |>.2 k₀
        by_cases hk₀i : k₀ = i
        · subst hk₀i; linarith [(ht_pos n).le]
        · dsimp only [w'] at hcell'
          rw [Function.update_of_ne hk₀i, Function.update_self] at hcell'; linarith
    exact hci_le_part.trans ((measureReal_mono hsub_union).trans (measureReal_union_le _ _))
  have h_upper : μ.real (geodesicPowerCell C Ω y w i) ≤ c i := by
    let F : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
      geodesicPowerCell C Ω y w i ∩ ⋃ j ∈ Finset.univ.erase i,
        {x | geodesicDist C (y j) x - w j ≤ geodesicDist C (y i) x - w i + 1 / (n + 1 : ℝ)}
    have hF_meas : ∀ n : ℕ, MeasurableSet (F n) := fun n ↦
      (hcell_meas i).inter (Finset.measurableSet_biUnion _ fun j _ ↦ (isClosed_le
        ((lipschitzWith_geodesicDist_right hC (y j)).continuous.sub continuous_const)
        (((lipschitzWith_geodesicDist_right hC (y i)).continuous.sub continuous_const).add
          continuous_const)).measurableSet)
    have hF_anti : Antitone F := fun m n hmn x ⟨hx1, hx2⟩ ↦ by
      refine ⟨hx1, ?_⟩
      simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq] at hx2 ⊢
      obtain ⟨j, hj, hle⟩ := hx2
      have hmnR : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ⟨j, hj, by linarith⟩
    have hF_inter_null : μ (⋂ n : ℕ, F n) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hnull_w)
      rw [Set.mem_iInter] at hx
      have hxVi : x ∈ geodesicPowerCell C Ω y w i := (hx 0).1
      have hx0 := (hx 0).2
      simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq] at hx0
      obtain ⟨j₁, hj₁, _⟩ := hx0
      have herase_ne : (Finset.univ.erase i).Nonempty := ⟨j₁, hj₁⟩
      let m_other := (Finset.univ.erase i).inf' herase_ne (fun j ↦ geodesicDist C (y j) x - w j)
      have hm_ge : geodesicDist C (y i) x - w i ≤ m_other :=
        Finset.le_inf' herase_ne _ fun j _ ↦ hxVi.2 j
      have hm_le : m_other ≤ geodesicDist C (y i) x - w i := by
        by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hxn := (hx n).2
        simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq] at hxn
        obtain ⟨j, hj, hle⟩ := hxn
        have hle' := (Finset.inf'_le (fun l ↦ geodesicDist C (y l) x - w l) hj).trans hle
        linarith
      obtain ⟨j₀, hj₀, hj₀_eq⟩ :=
        Finset.exists_mem_eq_inf' herase_ne (fun j ↦ geodesicDist C (y j) x - w j)
      have hj₀_ne : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
      have htie : geodesicDist C (y j₀) x - w j₀ = geodesicDist C (y i) x - w i := by linarith
      have hxVj₀ : x ∈ geodesicPowerCell C Ω y w j₀ := ⟨hxVi.1, fun l ↦ by
        dsimp only [ProbabilityTheory.mem_genVoronoiCellSet_iff,
          ProbabilityTheory.isInGenVoronoiCell_iff]
        rw [htie]; exact hxVi.2 l⟩
      rw [Set.mem_iUnion]
      by_cases hxRi : x ∈ geodesicPowerPartition C Ω y w i
      · exact ⟨j₀, hxVj₀, fun hxRj₀ ↦ Set.disjoint_left.mp
          (geodesicPowerPartition_pairwiseDisjoint C Ω y w hj₀_ne.symm) hxRi hxRj₀⟩
      · exact ⟨i, hxVi, hxRi⟩
    have hF_tendsto : Filter.Tendsto (fun n : ℕ ↦ μ.real (F n)) Filter.atTop (𝓝 0) := by
      have h := tendsto_measureReal_iInter_atTop (μ := μ) hF_meas hF_anti
      rwa [MeasureTheory.measureReal_def, hF_inter_null, ENNReal.toReal_zero] at h
    refine ge_of_tendsto' (by simpa using tendsto_const_nhds.add hF_tendsto) fun n ↦ ?_
    let t : ℝ := 1 / (n + 1 : ℝ)
    let w' : Fin K → ℝ := Function.update w i (w i - t)
    have hsg := powerDualFunctional_supergradient_partition hC hΩ_compact hρ_int y c w' w
    have hsum : (∑ j : Fin K,
        (c j - μ.real (geodesicPowerPartition C Ω y w' j)) * (w j - w' j)) =
        (c i - μ.real (geodesicPowerPartition C Ω y w' i)) * t := by
      have h := hsum_upd (-t)
      rw [show Function.update w i (w i + -t) = w' from by simp [w', sub_eq_add_neg]] at h
      linarith
    have h0_le : 0 ≤ powerDualFunctional C Ω ρ y c w - powerDualFunctional C Ω ρ y c w' :=
      sub_nonneg.mpr (hmax w')
    have hpart_le_ci : μ.real (geodesicPowerPartition C Ω y w' i) ≤ c i := by
      have hmul : 0 ≤ (c i - μ.real (geodesicPowerPartition C Ω y w' i)) * t := by linarith
      linarith [nonneg_of_mul_nonneg_left hmul (ht_pos n)]
    have hsub_union :
        geodesicPowerPartition C Ω y w i ⊆ geodesicPowerPartition C Ω y w' i ∪ F n := by
      intro x hx
      by_cases hxR' : x ∈ geodesicPowerPartition C Ω y w' i
      · exact Or.inl hxR'
      · refine Or.inr ⟨geodesicPowerPartition_subset_cell C Ω y w i hx, ?_⟩
        have hxΩ : x ∈ Ω := (mem_geodesicPowerPartition_iff C Ω y w i x).mp hx |>.1
        have hnot_assign :
            ¬(ProbabilityTheory.genVoronoiAssign
              (fun u (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 u - p.2)
              (fun j ↦ (y j, w' j)) x = i) := fun h ↦ hxR' ⟨hxΩ, h⟩
        rw [ProbabilityTheory.genVoronoiAssign_eq_iff,
          ProbabilityTheory.isInGenVoronoiCell_iff] at hnot_assign
        simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq]
        by_cases h1 : ∀ j : Fin K,
            geodesicDist C (y i) x - w' i ≤ geodesicDist C (y j) x - w' j
        · by_cases h2 : ∀ j : Fin K, j < i →
              geodesicDist C (y i) x - w' i < geodesicDist C (y j) x - w' j
          · exact False.elim (hnot_assign ⟨h1, h2⟩)
          · push Not at h2; obtain ⟨j, hji, hj⟩ := h2
            dsimp only [w'] at hj
            rw [Function.update_of_ne (ne_of_lt hji), Function.update_self] at hj
            exact ⟨j, Finset.mem_erase.mpr ⟨ne_of_lt hji, Finset.mem_univ j⟩, by linarith⟩
        · push Not at h1; obtain ⟨j, hj⟩ := h1
          have hji : j ≠ i := by rintro rfl; exact lt_irrefl _ hj
          dsimp only [w'] at hj
          rw [Function.update_of_ne hji, Function.update_self] at hj
          exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, by linarith⟩
    have hcell_eq_part :
        μ.real (geodesicPowerCell C Ω y w i) = μ.real (geodesicPowerPartition C Ω y w i) :=
      measureReal_eq_of_subset_ae_eq (geodesicPowerPartition_subset_cell C Ω y w i)
        (hcell_meas i) (hnull_w i)
    have hmeas_le : μ.real (geodesicPowerCell C Ω y w i) ≤
        μ.real (geodesicPowerPartition C Ω y w' i) + μ.real (F n) := by
      rw [hcell_eq_part]
      exact (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
    linarith
  exact le_antisymm h_upper h_lower

/-- Under null boundary ties and capacity realization `\pi(V(y_i, w_i)) = c_i`, the saddle
Lagrangian `\mathcal{G}(y, w)` equals the total geodesic transport cost
`\sum_i \int_{V(y_i, w_i)} d_C(y_i, x)\,d\pi(x)` (Section 3). -/
theorem powerSaddleLagrangian_eq_cost_of_capacity [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c w : Fin K → ℝ)
    (hnull_w : ∀ i : Fin K,
      (densityMeasure Ω ρ) (geodesicPowerCell C Ω y w i \ geodesicPowerPartition C Ω y w i) = 0)
    (hcap_w : ∀ i : Fin K,
      (densityMeasure Ω ρ).real (geodesicPowerCell C Ω y w i) = c i) :
    powerSaddleLagrangian C Ω ρ c w y =
      ∑ i : Fin K,
        ∫ x in geodesicPowerCell C Ω y w i, geodesicDist C (y i) x ∂(densityMeasure Ω ρ) := by
  rw [powerSaddleLagrangian_def, powerDualFunctional_def]
  have hcell_int : ∀ i : Fin K,
      ∫ x in geodesicPowerPartition C Ω y w i, geodesicDist C (y i) x ∂(densityMeasure Ω ρ) =
      ∫ x in geodesicPowerCell C Ω y w i, geodesicDist C (y i) x ∂(densityMeasure Ω ρ) :=
    fun i ↦
      (setIntegral_eq_of_subset_ae_eq (geodesicPowerPartition_subset_cell C Ω y w i)
        (geodesicPowerCell_measurableSet hC hΩ y w i) (hnull_w i) _).symm
  have hcell_meas : ∀ i : Fin K,
      (densityMeasure Ω ρ).real (geodesicPowerPartition C Ω y w i) = c i := fun i ↦ by
    rw [← measureReal_eq_of_subset_ae_eq (geodesicPowerPartition_subset_cell C Ω y w i)
      (geodesicPowerCell_measurableSet hC hΩ y w i) (hnull_w i)]
    exact hcap_w i
  simp_rw [hcell_int, hcell_meas]
  simp

/-- Capacity-constrained partition optimality (Section 3, `\cite[Theorem 1]{levy_et_altri}`):
if weights `w` have null boundary ties and realize the capacity constraints
`\pi(V(y_i, w_i)) = c_i`, then the geodesic power diagram `{V(y_i, w_i)}` minimizes total
transport cost `Q(R) = \sum_i \int_{R_i} d_C(y_i, x)\,d\pi` among all measurable partitions
`{R_i}` of `Ω` satisfying `\pi(R_i) = c_i`. -/
theorem capacity_constrained_optimality_of_power_maximizer [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c w : Fin K → ℝ)
    (hnull_w : ∀ i : Fin K,
      (densityMeasure Ω ρ) (geodesicPowerCell C Ω y w i \ geodesicPowerPartition C Ω y w i) = 0)
    (hcap_w : ∀ i : Fin K,
      (densityMeasure Ω ρ).real (geodesicPowerCell C Ω y w i) = c i)
    (R : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (hR_meas : ∀ i : Fin K, MeasurableSet (R i))
    (hR_disj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hR_union : ⋃ i : Fin K, R i = Ω)
    (hcap_R : ∀ i : Fin K, (densityMeasure Ω ρ).real (R i) = c i) :
    capacityConstrainedCost C Ω ρ y (geodesicPowerCell C Ω y w) ≤
      capacityConstrainedCost C Ω ρ y R := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  have hQ_eq_F : capacityConstrainedCost C Ω ρ y (geodesicPowerCell C Ω y w) =
      powerDualFunctional C Ω ρ y c w := by
    rw [capacityConstrainedCost_def, ← powerSaddleLagrangian_def]
    exact (powerSaddleLagrangian_eq_cost_of_capacity hC hΩ_compact.measurableSet ρ y c w
      hnull_w hcap_w).symm
  rw [hQ_eq_F, powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y c w]
  have hint_inf := integrableOn_finset_inf_dist_sub (μ := μ) hC hΩ_compact y w
  have hR_decomp := integral_iUnion_fintype (μ := μ) hR_disj hR_meas (by rwa [hR_union])
  rw [hR_union] at hR_decomp
  have hR_sub : ∀ i : Fin K, R i ⊆ Ω := fun i ↦ hR_union ▸ Set.subset_iUnion R i
  have hR_le : ∀ i : Fin K,
      ∫ x in R i, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x -
        w j) ∂μ ≤
      (∫ x in R i, geodesicDist C (y i) x ∂μ) - μ.real (R i) * w i := fun i ↦ by
    have h1 := setIntegral_mono_on (hint_inf.mono_set (hR_sub i))
      (integrableOn_geodesicDist_sub_const hC hΩ_compact (hR_sub i) (y i) (w i)) (hR_meas i)
      fun x _ ↦ Finset.inf'_le (fun j : Fin K ↦ geodesicDist C (y j) x - w j) (Finset.mem_univ i)
    rwa [setIntegral_geodesicDist_sub_const hC hΩ_compact (hR_sub i) (y i) (w i)] at h1
  rw [hR_decomp, capacityConstrainedCost_def]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hR_le i
  have hcap_R' : ∀ i : Fin K, μ.real (R i) = c i := hcap_R
  simp_rw [hcap_R', Finset.sum_sub_distrib] at hsum_le
  linarith

end PowerDiagramsAndDuality

end Papers.arxiv_2106_10663
