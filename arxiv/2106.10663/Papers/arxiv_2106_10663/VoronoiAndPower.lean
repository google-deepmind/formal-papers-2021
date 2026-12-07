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

public import Papers.arxiv_2106_10663.EikonalStability
public import Papers.arxiv_2106_10663.MetricExamples
public import Papers.arxiv_2106_10663.ViscosityUniqueness

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Geodesic Centroidal Voronoi Tessellations and Hamilton–Jacobi Equivalences

Formalization of Section 1 (`\eqref{HJ}`) and Section 2 of Camilli–Festa
(`arXiv:2106.10663v3`) (Section 3 power diagrams are formalized in `PowerDiagrams.lean` and
`PowerDiagramHJ.lean`; counterexamples and Lloyd limit-point convergence live in
`GCVTCounterexamples.lean` and `LloydConvergence.lean`):

* Geodesic Voronoi cell and tie-broken partition properties, Remark 2.2 Euclidean center-of-mass
  formula `\eqref{centroids}` (`euclidean_centroid_eq_center_of_mass`), and Lipschitz/continuity
  properties of the $L^1$ and $L^2$ Voronoi energies (`lipschitzWith_inf_l1_energy`,
  `continuous_inf_l1_energy`, `lipschitzOnWith_inf_l2_energy`, `continuousOn_inf_l2_energy`,
  `l1GeodesicVoronoiEnergy_eq_inf_integral_of_null`,
  `kMeansGeodesicEnergy_eq_inf_integral_of_null`).
* Equivalence between `IsGCVTHJSolution` and the literal `\eqref{eq:gendist_MFG}` formulation
  (`prop_gendist_hj_verbatim_iff`), $L^1$ and $L^2$ GCVT–HJ equivalences
  (`prop_gendist_equivalence`, `prop_l2_gendist_equivalence`), and the Euclidean Section 1
  `\eqref{HJ}`–Remark 2.2 `\eqref{centroids}` equivalence (`euclidean_hj_system_iff_l2_gcvt`,
  `euclidean_hj_system_of_sol`).
* Monotone Lloyd energy descent (`lloyd_geodesic_energy_descent`, `lloyd_l1_energy_descent`) and
  global existence of $L^1$/$L^2$ Voronoi energy minimizers with centroid optimality on tie-broken
  cells (`exists_gcvt_and_hj_solution`, `gcvt_and_hj_of_null_ties_at`,
  `exists_l2_gcvt_and_hj_solution`, `l2_gcvt_and_hj_of_null_ties_at`).

## Formalization notes

The literal printed Proposition 2.2 conflates critical points
of `kMeansGeodesicEnergy` (`\eqref{eq:gendist_functional}`) with solutions of the $L^1$ coupled
HJ system `IsGCVTHJSolution` (`\eqref{eq:gendist_MFG}`); the explicit counterexamples
(`euclidean_center_of_mass_not_l1_centroid`, `prop_gendist_equivalence_printed_counterexample`) are
formalized in `GCVTCounterexamples.lean`, unconditional Euclidean existence is formalized in
`EuclideanExistence.lean`, and Lloyd limit-point HJ convergence is formalized in
`LloydConvergence.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section MeasureAndPartitions

private lemma integral_biUnion_finset {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Finset ι} {R : ι → Set α} {f : α → ℝ}
    (hdisj : (s : Set ι).PairwiseDisjoint R)
    (hmeas : ∀ i ∈ s, MeasurableSet (R i))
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
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
          (ne_of_mem_of_not_mem hi ha).symm
    have hmeas_s : MeasurableSet (⋃ i ∈ s, R i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    have hUnion : (⋃ i ∈ insert a s, R i) = R a ∪ ⋃ i ∈ s, R i := by
      ext x
      simp
    rw [hUnion, MeasureTheory.setIntegral_union hdisj_as hmeas_s
      (hint.mono_set hsub_a) (hint.mono_set hsub_s), Finset.sum_insert ha,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)) (hint.mono_set hsub_s)]

private lemma integral_iUnion_fintype {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {R : ι → Set α} {f : α → ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hmeas : ∀ i : ι, MeasurableSet (R i))
    (hint : IntegrableOn f (⋃ i : ι, R i) μ) :
    ∫ x in (⋃ i : ι, R i), f x ∂μ = ∑ i : ι, ∫ x in R i, f x ∂μ := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset ι), R i) = ⋃ i : ι, R i := by simp
  rw [← huniv] at hint ⊢
  exact integral_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i) hint

private lemma measureReal_iUnion_fintype {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsFiniteMeasure μ] {R : ι → Set α}
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hmeas : ∀ i : ι, MeasurableSet (R i)) :
    μ.real (⋃ i : ι, R i) = ∑ i : ι, μ.real (R i) := by
  have hint : IntegrableOn (fun _ : α ↦ (1 : ℝ)) (⋃ i : ι, R i) μ := integrableOn_const
  simpa using integral_iUnion_fintype hdisj hmeas hint

private lemma setIntegral_eq_of_subset_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hsub : A ⊆ B) (_hB : MeasurableSet B) (hnull : μ (B \ A) = 0)
    (f : α → ℝ) :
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
    {A B : Set α} (hsub : A ⊆ B) (hB : MeasurableSet B)
    (hnull : μ (B \ A) = 0) :
    μ.real B = μ.real A := by
  simpa using setIntegral_eq_of_subset_ae_eq hsub hB hnull (fun _ ↦ (1 : ℝ))

private lemma isFiniteMeasure_densityMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_int : IntegrableOn ρ Ω volume) :
    IsFiniteMeasure (densityMeasure Ω ρ) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.setLIntegral_univ]
  exact lt_of_le_of_lt
    (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (ρ x)) hρ_int.2

private lemma integrableOn_of_continuousOn_isCompact {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hΩ : IsCompact Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f Ω) :
    IntegrableOn f Ω μ := by
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hf
  exact IntegrableOn.of_bound (measure_lt_top μ Ω) (hf.aestronglyMeasurable hΩ.measurableSet) C
    (ae_restrict_of_forall_mem hΩ.measurableSet hC)

variable {d K : ℕ}

/-- The geodesic Voronoi cells `V(y_k)` cover `Ω` whenever `0 < K`. -/
theorem geodesicVoronoiCell_iUnion [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    ⋃ k : Fin K, geodesicVoronoiCell C Ω y k = Ω := by
  ext x
  simp only [Set.mem_iUnion, mem_geodesicVoronoiCell_iff]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin K ↦ geodesicDist C (y j) x)
  refine ⟨k, hx, fun j ↦ ?_⟩
  rw [← hk]
  exact Finset.inf'_le (fun l : Fin K ↦ geodesicDist C (y l) x) (Finset.mem_univ j)

/-- Under central symmetry of `C`, `V(y_k)` coincides with `geodesicVoronoiCellTarget`
defined via `d_C(x, y_k)`. -/
theorem geodesicVoronoiCell_eq_target
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hsym : IsCentrallySymmetricControl C)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    geodesicVoronoiCell C Ω y k = geodesicVoronoiCellTarget C Ω y k := by
  ext x
  simp only [mem_geodesicVoronoiCell_iff, mem_geodesicVoronoiCellTarget_iff,
    geodesicDist_comm hsym]

/-- Under `(L, δ)`-admissibility, every geodesic Voronoi cell `V(y_k)` is measurable when `Ω`
is measurable. -/
theorem geodesicVoronoiCell_measurableSet
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    MeasurableSet (geodesicVoronoiCell C Ω y k) := by
  have heq : geodesicVoronoiCell C Ω y k =
      Ω ∩ ⋂ j : Fin K, {x | geodesicDist C (y k) x ≤ geodesicDist C (y j) x} := by
    ext x
    simp [mem_geodesicVoronoiCell_iff]
  rw [heq]
  refine hΩ.inter (MeasurableSet.iInter fun j ↦ ?_)
  exact (isClosed_le (lipschitzWith_geodesicDist_right hC (y k)).continuous
    (lipschitzWith_geodesicDist_right hC (y j)).continuous).measurableSet

lemma geodesicVoronoiPartition_subset_cell [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    geodesicVoronoiPartition C Ω y k ⊆ geodesicVoronoiCell C Ω y k := by
  intro x hx
  rw [mem_geodesicVoronoiPartition_iff] at hx
  rw [mem_geodesicVoronoiCell_iff]
  refine ⟨hx.1, ?_⟩
  rw [← hx.2]
  exact ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign (fun u g ↦ geodesicDist C g u) y x

lemma geodesicVoronoiPartition_pairwiseDisjoint [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    Pairwise fun k₁ k₂ ↦
      Disjoint (geodesicVoronoiPartition C Ω y k₁) (geodesicVoronoiPartition C Ω y k₂) := by
  intro k₁ k₂ hne
  exact ((ProbabilityTheory.isGenVoronoiSetPartition_preimage_genVoronoiAssign
    (fun x g ↦ geodesicDist C g x) y).2.1 hne).mono Set.inter_subset_right Set.inter_subset_right

lemma geodesicVoronoiPartition_iUnion [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    ⋃ k : Fin K, geodesicVoronoiPartition C Ω y k = Ω := by
  ext x
  simp only [mem_geodesicVoronoiPartition_iff, Set.mem_iUnion]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩

lemma geodesicVoronoiPartition_measurableSet [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    MeasurableSet (geodesicVoronoiPartition C Ω y k) := by
  have heq : geodesicVoronoiPartition C Ω y k =
      Ω ∩ ((⋂ j : Fin K, {x | geodesicDist C (y k) x ≤ geodesicDist C (y j) x}) ∩
        (⋂ j : Fin K, ⋂ (_ : j < k), {x | geodesicDist C (y k) x < geodesicDist C (y j) x})) := by
    ext x
    simp only [mem_geodesicVoronoiPartition_iff, Set.mem_inter_iff,
      ProbabilityTheory.genVoronoiAssign_eq_iff,
      ProbabilityTheory.isInGenVoronoiCell_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine hΩ.inter (MeasurableSet.inter (MeasurableSet.iInter fun j ↦ ?_)
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_))
  · exact (isClosed_le (lipschitzWith_geodesicDist_right hC (y k)).continuous
      (lipschitzWith_geodesicDist_right hC (y j)).continuous).measurableSet
  · exact (isOpen_lt (lipschitzWith_geodesicDist_right hC (y k)).continuous
      (lipschitzWith_geodesicDist_right hC (y j)).continuous).measurableSet

end MeasureAndPartitions

section GCVTAndHJEquivalence

variable {d K : ℕ}

/-- Remark 2.2 (`\eqref{centroids}`): in the Euclidean case `C(x) = closedBall 0 1`, the squared
geodesic distance integral decomposes orthogonally around the weighted center of mass
`ybar = ((densityMeasure Ω ρ).real V)⁻¹ • ∫ x in V, x ∂(densityMeasure Ω ρ)`, so `ybar` uniquely
minimizes `z ↦ ∫ x in V, d_C(z, x)^2 ρ(x) dx`. -/
theorem euclidean_centroid_eq_center_of_mass
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V)
    (hM_pos : 0 < (densityMeasure Ω ρ).real V)
    (hid_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) V (densityMeasure Ω ρ))
    (hsq_int : ∀ z : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun x ↦ ‖z - x‖ ^ 2) V (densityMeasure Ω ρ))
    (z : EuclideanSpace ℝ (Fin d)) :
    let μ := densityMeasure Ω ρ
    let ybar := (μ.real V)⁻¹ • ∫ x in V, x ∂μ
    ∫ x in V, geodesicDist euclideanControlField z x ^ 2 ∂μ =
      (∫ x in V, geodesicDist euclideanControlField ybar x ^ 2 ∂μ) +
        μ.real V * ‖z - ybar‖ ^ 2 := by
  intro μ ybar
  have hdist_eq : ∀ u w : EuclideanSpace ℝ (Fin d),
      geodesicDist euclideanControlField u w ^ 2 = ‖u - w‖ ^ 2 := fun u w ↦ by
    rw [(geodesicDist_euclidean u w).1, dist_eq_norm]
  simp_rw [hdist_eq]
  have hpointwise : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖z - x‖ ^ 2 = ‖ybar - x‖ ^ 2 + ‖z - ybar‖ ^ 2 + 2 * ⟪z - ybar, ybar - x⟫ := by
    intro x
    have hsplit : z - x = (z - ybar) + (ybar - x) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hV_fin : μ V ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hM_pos).2.ne
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖z - ybar‖ ^ 2) V μ :=
    integrableOn_const (hs := hV_fin)
  have hinner_int :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * ⟪z - ybar, ybar - x⟫) V μ := by
    have hdiff : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ybar - x) V μ :=
      (integrableOn_const (hs := hV_fin)).sub hid_int
    have hlin : IntegrableOn
        (fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (z - ybar)) (ybar - x))
        V μ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (z - ybar)).integrable_comp hdiff
    simp only [InnerProductSpace.toDual_apply_apply] at hlin
    exact hlin.const_mul 2
  have hint_eq : ∫ x in V, ‖z - x‖ ^ 2 ∂μ =
      (∫ x in V, ‖ybar - x‖ ^ 2 ∂μ) + (∫ _ in V, ‖z - ybar‖ ^ 2 ∂μ) +
        (∫ x in V, 2 * ⟪z - ybar, ybar - x⟫ ∂μ) := by
    have hcongr : ∫ x in V, ‖z - x‖ ^ 2 ∂μ =
        ∫ x in V, (‖ybar - x‖ ^ 2 + ‖z - ybar‖ ^ 2 + 2 * ⟪z - ybar, ybar - x⟫) ∂μ :=
      setIntegral_congr_fun hV fun x _ ↦ hpointwise x
    have hsum12 : IntegrableOn (fun x ↦ ‖ybar - x‖ ^ 2 + ‖z - ybar‖ ^ 2) V μ :=
      (hsq_int ybar).add hconst_int
    rw [hcongr, integral_add hsum12 hinner_int, integral_add (hsq_int ybar) hconst_int]
  have hconst_val : ∫ _ in V, ‖z - ybar‖ ^ 2 ∂μ = μ.real V * ‖z - ybar‖ ^ 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  have hdiff_zero : ∫ x in V, (ybar - x) ∂μ = 0 := by
    rw [integral_sub (integrableOn_const (hs := hV_fin)) hid_int, MeasureTheory.setIntegral_const]
    dsimp only [ybar]
    rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul, sub_self]
  have hcross_zero : ∫ x in V, 2 * ⟪z - ybar, ybar - x⟫ ∂μ = 0 := by
    rw [MeasureTheory.integral_const_mul]
    have hcomm :
        ∫ x in V, ⟪z - ybar, ybar - x⟫ ∂μ = ⟪z - ybar, ∫ x in V, (ybar - x) ∂μ⟫ := by
      have hcomm' :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (z - ybar)).integral_comp_comm
          ((integrableOn_const (C := ybar) (hs := hV_fin)).sub hid_int)
      simpa only [InnerProductSpace.toDual_apply_apply, Pi.sub_apply] using hcomm'
    rw [hcomm, hdiff_zero, inner_zero_right, mul_zero]
  rw [hint_eq, hconst_val, hcross_zero, add_zero]

/-- Proposition 2.2(i): every GCVT `(y_1, ..., y_K)` under
`(L, δ)`-admissibility induces a solution `u_k(x) = d_C(y_k, x)`, `μ_k = y_k`, `S_k = V(y_k)` to
the coupled Hamilton–Jacobi system `\eqref{eq:gendist_MFG}`. -/
theorem prop_gendist_equivalence_forward
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (hgcvt : IsGCVT C Ω ρ y) :
    IsGCVTHJSolution C Ω ρ
      (fun k x ↦ geodesicDist C (y k) x) y (geodesicVoronoiCell C Ω y) := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · simpa using isEikonalValueSol_geodesicDist hC (y k) 0
  · ext x
    simp [mem_geodesicVoronoiCell_iff]
  · exact hgcvt k

/-- Proposition 2.2(ii): every solution `(u, μ, S)` of the
coupled Hamilton–Jacobi system `\eqref{eq:gendist_MFG}` defines a GCVT `(μ_1, ..., μ_K)` with
geodesic Voronoi diagrams `V(μ_k) = S_k`. -/
theorem prop_gendist_equivalence_backward
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin K → EuclideanSpace ℝ (Fin d)}
    {S : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hsol : IsGCVTHJSolution C Ω ρ u μ S) :
    IsGCVT C Ω ρ μ ∧ ∀ k : Fin K, S k = geodesicVoronoiCell C Ω μ k := by
  have hcells : ∀ k : Fin K, S k = geodesicVoronoiCell C Ω μ k := by
    intro k
    have huk0 := eikonal_viscosity_unique hC (μ k) 0 (hsol k).1
    have huk : u k = fun x ↦ geodesicDist C (μ k) x := by
      simpa only [neg_zero, zero_add] using huk0
    rw [(hsol k).2.1]
    ext x
    simp only [Set.mem_inter_iff, ProbabilityTheory.mem_genVoronoiCellSet_iff,
      ProbabilityTheory.isInGenVoronoiCell_iff, id_eq, mem_geodesicVoronoiCell_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    have huj0 := eikonal_viscosity_unique hC (μ j) 0 (hsol j).1
    have huj : u j = fun x ↦ geodesicDist C (μ j) x := by
      simpa only [neg_zero, zero_add] using huj0
    rw [huk, huj]
  refine ⟨fun k ↦ ?_, hcells⟩
  have hk := (hsol k).2.2
  rw [hcells k] at hk
  exact hk

/-- Proposition 2.2: equivalence between GCVTs of `Ω` and
solutions of the coupled Hamilton–Jacobi system `\eqref{eq:gendist_MFG}`. -/
theorem prop_gendist_equivalence
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsGCVT C Ω ρ y ↔
      IsGCVTHJSolution C Ω ρ
        (fun k x ↦ geodesicDist C (y k) x) y (geodesicVoronoiCell C Ω y) :=
  ⟨prop_gendist_equivalence_forward hC Ω ρ y,
    fun hsol ↦ (prop_gendist_equivalence_backward hC hsol).1⟩

end GCVTAndHJEquivalence

section LloydAndExistence

variable {d K : ℕ}

private lemma integrableOn_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [hcongr]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lloyd_cost_energy_descent [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (cost : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcost_nn : ∀ x z, 0 ≤ cost x z)
    (hcost_cont : ∀ z, Continuous (fun x ↦ cost x z))
    (y y' : Fin K → EuclideanSpace ℝ (Fin d))
    (hassign_le : ∀ x j,
      cost x (y' (ProbabilityTheory.genVoronoiAssign (fun u g ↦ geodesicDist C g u) y' x)) ≤
        cost x (y' j))
    (hstep : ∀ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y k, cost x (y' k) ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω y k, cost x (y k) ∂(densityMeasure Ω ρ)) :
    (∑ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y' k, cost x (y' k) ∂(densityMeasure Ω ρ)) ≤
    (∑ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y k, cost x (y k) ∂(densityMeasure Ω ρ)) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  let assign : (Fin K → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → Fin K :=
    ProbabilityTheory.genVoronoiAssign (fun u g ↦ geodesicDist C g u)
  have hint_z : ∀ z : EuclideanSpace ℝ (Fin d), IntegrableOn (fun x ↦ cost x z) Ω μ := fun z ↦
    integrableOn_of_continuousOn_isCompact hΩ_compact (hcost_cont z).continuousOn
  have hdom : IntegrableOn (fun x ↦ ∑ j : Fin K, cost x (y' j)) Ω μ :=
    integrableOn_finset_sum_real Finset.univ fun j _ ↦ hint_z (y' j)
  have hassign_int : IntegrableOn (fun x ↦ cost x (y' (assign y x))) Ω μ := by
    refine hdom.mono' ?_ ?_
    · have hpiece : ∀ j : Fin K,
          AEStronglyMeasurable (fun x ↦ cost x (y' (assign y x)))
            (μ.restrict (geodesicVoronoiPartition C Ω y j)) := fun j ↦ by
        refine ((hcost_cont (y' j)).aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem
          (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y j)] with x hx
        dsimp only [assign]
        rw [(mem_geodesicVoronoiPartition_iff C Ω y j x).mp hx |>.2]
      have haux := aestronglyMeasurable_iUnion_iff.mpr hpiece
      rwa [geodesicVoronoiPartition_iUnion] at haux
    · filter_upwards with x
      rw [Real.norm_of_nonneg (hcost_nn _ _)]
      exact Finset.single_le_sum (fun j _ ↦ hcost_nn x (y' j)) (Finset.mem_univ _)
  have hcell_le : ∀ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y' k, cost x (y' k) ∂μ ≤
        ∫ x in geodesicVoronoiPartition C Ω y' k, cost x (y' (assign y x)) ∂μ := fun k ↦ by
    refine setIntegral_mono_on
      ((hint_z (y' k)).mono_set
        ((geodesicVoronoiPartition_subset_cell C Ω y' k).trans Set.inter_subset_left))
      (hassign_int.mono_set
        ((geodesicVoronoiPartition_subset_cell C Ω y' k).trans Set.inter_subset_left))
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y' k) fun x hx ↦ ?_
    have hxk := (mem_geodesicVoronoiPartition_iff C Ω y' k x).mp hx |>.2
    have hle := hassign_le x (assign y x)
    rwa [hxk] at hle
  have hsum_step :
      (∑ k : Fin K, ∫ x in geodesicVoronoiPartition C Ω y' k, cost x (y' (assign y x)) ∂μ) =
      ∑ k : Fin K, ∫ x in geodesicVoronoiPartition C Ω y k, cost x (y' k) ∂μ := by
    have h1 := integral_iUnion_fintype (geodesicVoronoiPartition_pairwiseDisjoint C Ω y')
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y')
      (by rwa [geodesicVoronoiPartition_iUnion])
    have h2 := integral_iUnion_fintype (geodesicVoronoiPartition_pairwiseDisjoint C Ω y)
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y)
      (by rwa [geodesicVoronoiPartition_iUnion])
    rw [geodesicVoronoiPartition_iUnion] at h1 h2
    rw [← h1, h2]
    refine Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y k) fun x hx ↦ ?_
    dsimp only [assign]
    rw [(mem_geodesicVoronoiPartition_iff C Ω y k x).mp hx |>.2]
  calc (∑ k : Fin K, ∫ x in geodesicVoronoiPartition C Ω y' k, cost x (y' k) ∂μ)
      ≤ ∑ k : Fin K, ∫ x in geodesicVoronoiPartition C Ω y' k, cost x (y' (assign y x)) ∂μ :=
        Finset.sum_le_sum fun k _ ↦ hcell_le k
    _ = ∑ k : Fin K, ∫ x in geodesicVoronoiPartition C Ω y k, cost x (y' k) ∂μ := hsum_step
    _ ≤ ∑ k : Fin K, ∫ x in geodesicVoronoiPartition C Ω y k, cost x (y k) ∂μ :=
        Finset.sum_le_sum fun k _ ↦ hstep k

private lemma continuous_geodesicDist_right_sq
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (z : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x ↦ geodesicDist C x z ^ 2) := by
  have hlip : LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hC.2.1.le⟩ (fun x ↦ geodesicDist C x z) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    change |geodesicDist C x₁ z - geodesicDist C x₂ z| ≤ δ⁻¹ * dist x₁ x₂
    rw [abs_sub_le_iff]
    have h1 := geodesicDist_triangle hC x₁ x₂ z
    have h2 := geodesicDist_triangle hC x₂ x₁ z
    have u1 := geodesicDist_le_inv_mul_dist hC x₁ x₂
    have u2 := geodesicDist_le_inv_mul_dist hC x₂ x₁
    rw [dist_comm x₂ x₁] at u2
    exact ⟨by linarith, by linarith⟩
  exact hlip.continuous.pow 2

/-- Monotone energy descent of Lloyd's alternating-minimization step (Theorem 2.3): for a
centrally symmetric `(L, δ)`-admissible control field, replacing each generator `y k` by a
minimizer `y' k` of `z ↦ ∫_{R_k(y)} d_C(x, z)^2 ρ(x) dx` and re-partitioning into `R_k(y')`
non-increases the geodesic $K$-means energy. -/
theorem lloyd_geodesic_energy_descent [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (hsym : IsCentrallySymmetricControl C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y y' : Fin K → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C x (y' k) ^ 2 ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C x (y k) ^ 2 ∂(densityMeasure Ω ρ)) :
    (∑ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y' k,
        geodesicDist C x (y' k) ^ 2 ∂(densityMeasure Ω ρ)) ≤
    (∑ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y k,
        geodesicDist C x (y k) ^ 2 ∂(densityMeasure Ω ρ)) := by
  refine lloyd_cost_energy_descent hC hΩ_compact hρ_int (fun x z ↦ geodesicDist C x z ^ 2)
    (fun _ _ ↦ sq_nonneg _) (continuous_geodesicDist_right_sq hC) y y' (fun x j ↦ ?_) hstep
  have hmin := ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
    (fun u g ↦ geodesicDist C g u) y' x j
  rw [geodesicDist_comm hsym x _, geodesicDist_comm hsym x (y' j)]
  exact pow_le_pow_left₀ (geodesicDist_nonneg C _ _) hmin 2

private lemma continuous_finset_inf'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
      have hcongr :
          (fun x ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
            fun x ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) := by
        ext x; exact Finset.inf'_cons hs (fun i ↦ f i x)
      rw [hcongr]
      exact (hf a (Finset.mem_cons_self a s)).min
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Global Lipschitz regularity (Section 2, line 218) of the $L^1$ Voronoi energy functional
`w ↦ ∫_{Ω} min_k d_C(w_k, x) dπ(x)` on `(Fin K → EuclideanSpace ℝ (Fin d))`. -/
theorem lipschitzWith_inf_l1_energy [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume) :
    let μ := densityMeasure Ω ρ
    LipschitzWith
      ⟨δ⁻¹ * μ.real Ω, mul_nonneg (inv_nonneg.mpr hC.2.1.le) ENNReal.toReal_nonneg⟩
      (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (w k) x)
          ∂μ) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  intro μ
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  have hpt : ∀ x ∈ Ω,
      |Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (y₁ k) x) -
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (y₂ k) x)| ≤
      δ⁻¹ * dist y₁ y₂ := fun x _ ↦ by
    rw [abs_sub_le_iff]
    have h1 : ∀ a b : Fin K → EuclideanSpace ℝ (Fin d),
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ geodesicDist C (a k) x) -
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ geodesicDist C (b k) x) ≤
        δ⁻¹ * dist a b := fun a b ↦ by
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun k ↦ geodesicDist C (b k) x)
      rw [hk₀]
      have hle1 := Finset.inf'_le (fun k ↦ geodesicDist C (a k) x) (Finset.mem_univ k₀)
      have htri := geodesicDist_triangle hC (a k₀) (b k₀) x
      have hup := geodesicDist_le_inv_mul_dist hC (a k₀) (b k₀)
      have hmul := mul_le_mul_of_nonneg_left (dist_le_pi_dist a b k₀) (inv_nonneg.mpr hC.2.1.le)
      linarith
    exact ⟨h1 y₁ y₂, by rw [dist_comm]; exact h1 y₂ y₁⟩
  have hint : ∀ w : Fin K → EuclideanSpace ℝ (Fin d),
      IntegrableOn
        (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (w k) x))
        Ω μ := fun w ↦
    integrableOn_of_continuousOn_isCompact hΩ_compact
      (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
        (fun k x ↦ geodesicDist C (w k) x) fun k _ ↦
          (lipschitzWith_geodesicDist_right hC (w k)).continuous).continuousOn
  let I₁ :=
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (y₁ k) x) ∂μ
  let I₂ :=
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (y₂ k) x) ∂μ
  calc dist I₁ I₂
      = ‖∫ x in Ω, (Finset.univ.inf' Finset.univ_nonempty (fun k ↦ geodesicDist C (y₁ k) x) -
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ geodesicDist C (y₂ k) x)) ∂μ‖ := by
        dsimp only [I₁, I₂]
        rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub (hint y₁) (hint y₂)]
    _ ≤ (δ⁻¹ * dist y₁ y₂) * μ.real Ω :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top μ Ω) fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hpt x hx
    _ = ((⟨δ⁻¹ * μ.real Ω,
            mul_nonneg (inv_nonneg.mpr hC.2.1.le) ENNReal.toReal_nonneg⟩ : NNReal) : ℝ) *
          dist y₁ y₂ := by
        change (δ⁻¹ * dist y₁ y₂) * μ.real Ω = (δ⁻¹ * μ.real Ω) * dist y₁ y₂; ring

/-- Global continuity (Section 2, line 218) of the $L^1$ Voronoi energy functional
`w ↦ ∫_{Ω} min_k d_C(w_k, x) dπ(x)`. -/
theorem continuous_inf_l1_energy [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume) :
    Continuous (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (w k) x)
        ∂(densityMeasure Ω ρ)) :=
  (lipschitzWith_inf_l1_energy hC hΩ_compact hρ_int).continuous

private lemma sum_partition_inf_l1_energy_eq [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C (y j) x ∂μ) =
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x)
        ∂μ := by
  have hint : IntegrableOn
      (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x))
      Ω μ :=
    integrableOn_of_continuousOn_isCompact hΩ_compact
      (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
        (fun j x ↦ geodesicDist C (y j) x) fun j _ ↦
          (lipschitzWith_geodesicDist_right hC (y j)).continuous).continuousOn
  have h1 := integral_iUnion_fintype (μ := μ)
    (f := fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y j) x))
    (geodesicVoronoiPartition_pairwiseDisjoint C Ω y)
    (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y)
    (by rw [geodesicVoronoiPartition_iUnion]; exact hint)
  rw [geodesicVoronoiPartition_iUnion] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun j _ ↦ (setIntegral_congr_fun
    (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y j) fun x hx ↦ ?_).symm
  rw [← (mem_geodesicVoronoiPartition_iff C Ω y j x).mp hx |>.2]
  exact (ProbabilityTheory.loss_genVoronoiAssign_eq_inf'
    (fun u g ↦ geodesicDist C g u) y x).symm

/-- Theorem 2.3 (Existence of global Voronoi energy minimizers and centroid optimality on
tie-broken cells): on a compact nonempty domain `Ω` with `(L, δ)`-admissible control field `C`
and integrable density `ρ`, there exists a configuration `y ∈ Ω^K` globally minimizing
`w ↦ ∫ x in Ω, min_k d_C(w_k, x) ∂π` on `Ω^K` and satisfying geodesic centroid optimality on every
canonical tie-broken Voronoi cell `geodesicVoronoiPartition C Ω y k`. -/
theorem exists_gcvt_and_hj_solution [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume) :
    ∃ y : Fin K → EuclideanSpace ℝ (Fin d),
      (∀ k : Fin K, y k ∈ Ω) ∧
      (∀ w : Fin K → EuclideanSpace ℝ (Fin d), (∀ k : Fin K, w k ∈ Ω) →
        ∫ x in Ω,
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (y k) x)
            ∂(densityMeasure Ω ρ) ≤
        ∫ x in Ω,
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (w k) x)
            ∂(densityMeasure Ω ρ)) ∧
      (∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)), z ∈ geodesicVoronoiCell C Ω y k →
        ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C (y k) x ∂(densityMeasure Ω ρ) ≤
          ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C z x ∂(densityMeasure Ω ρ)) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  let Kset : Set (Fin K → EuclideanSpace ℝ (Fin d)) := Set.pi Set.univ fun _ ↦ Ω
  let Φ : (Fin K → EuclideanSpace ℝ (Fin d)) → ℝ := fun y ↦
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (y k) x) ∂μ
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨y, hy_mem, hy_min⟩ := (isCompact_univ_pi fun _ ↦ hΩ_compact).exists_isMinOn
    (⟨fun _ ↦ x₀, fun _ _ ↦ hx₀⟩ : (Set.pi Set.univ fun _ : Fin K ↦ Ω).Nonempty)
    (continuous_inf_l1_energy (K := K) hC hΩ_compact hρ_int).continuousOn
  have hyΩ : ∀ k : Fin K, y k ∈ Ω := fun k ↦ hy_mem k (Set.mem_univ k)
  refine ⟨y, hyΩ, fun w hw ↦ hy_min fun j _ ↦ hw j, fun k z hz ↦ ?_⟩
  let y' : Fin K → EuclideanSpace ℝ (Fin d) := Function.update y k z
  have hy'_mem : y' ∈ Kset := fun j _ ↦ by
    by_cases hjk : j = k <;> simp [y', hjk, hz.1, hyΩ]
  have hΦ_le : Φ y ≤ Φ y' := hy_min hy'_mem
  have hint_inf : IntegrableOn
      (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C (y' j) x))
      Ω μ :=
    integrableOn_of_continuousOn_isCompact hΩ_compact
      (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
        (fun j x ↦ geodesicDist C (y' j) x) fun j _ ↦
          (lipschitzWith_geodesicDist_right hC (y' j)).continuous).continuousOn
  have hdecomp_y : Φ y =
      ∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C (y j) x ∂μ :=
    (sum_partition_inf_l1_energy_eq hC hΩ_compact y).symm
  have hdecomp_y' : Φ y' ≤
      ∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C (y' j) x ∂μ := by
    have h1 := integral_iUnion_fintype (μ := μ)
      (f := fun x ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin K ↦ geodesicDist C (y' j) x))
      (geodesicVoronoiPartition_pairwiseDisjoint C Ω y)
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y)
      (by rw [geodesicVoronoiPartition_iUnion]; exact hint_inf)
    rw [geodesicVoronoiPartition_iUnion] at h1
    change ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin K ↦ geodesicDist C (y' j) x) ∂μ ≤ _
    rw [h1]
    refine Finset.sum_le_sum fun j _ ↦ setIntegral_mono_on
      (hint_inf.mono_set
        ((geodesicVoronoiPartition_subset_cell C Ω y j).trans Set.inter_subset_left))
      ((integrableOn_of_continuousOn_isCompact hΩ_compact
        (lipschitzWith_geodesicDist_right hC (y' j)).continuous.continuousOn).mono_set
        ((geodesicVoronoiPartition_subset_cell C Ω y j).trans Set.inter_subset_left))
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y j)
      fun x _ ↦ Finset.inf'_le (fun l : Fin K ↦ geodesicDist C (y' l) x) (Finset.mem_univ j)
  have hsum_le :
      (∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C (y j) x ∂μ) ≤
      ∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C (y' j) x ∂μ := by
    linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum_le
  have hrest_eq :
      (∑ j ∈ Finset.univ.erase k,
        ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C (y j) x ∂μ) =
      ∑ j ∈ Finset.univ.erase k,
        ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C (y' j) x ∂μ :=
    Finset.sum_congr rfl fun j hj ↦ by simp [y', Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hzk : y' k = z := by simp [y']
  rw [hzk] at hsum_le
  linarith

/-- Upgrading a partition-optimal configuration `y` from `exists_gcvt_and_hj_solution` to a
genuine GCVT and coupled Hamilton–Jacobi solution `\eqref{eq:gendist_MFG}` whenever the Voronoi
boundary tie sets `V(y_k) \ R_k(y)` at that single configuration `y` have `π`-measure zero. -/
theorem gcvt_and_hj_of_null_ties_at [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : Fin K → EuclideanSpace ℝ (Fin d)}
    (hyΩ : ∀ k : Fin K, y k ∈ Ω)
    (hpart_cent : ∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)),
      z ∈ geodesicVoronoiCell C Ω y k →
        ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C (y k) x ∂(densityMeasure Ω ρ) ≤
          ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C z x ∂(densityMeasure Ω ρ))
    (hnull_y : ∀ k : Fin K,
      (densityMeasure Ω ρ) (geodesicVoronoiCell C Ω y k \ geodesicVoronoiPartition C Ω y k) = 0) :
    IsGCVT C Ω ρ y ∧
      IsGCVTHJSolution C Ω ρ
        (fun k x ↦ geodesicDist C (y k) x) y (geodesicVoronoiCell C Ω y) := by
  have hgcvt : IsGCVT C Ω ρ y := fun k ↦ by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [mem_geodesicVoronoiCell_iff]
      exact ⟨hyΩ k, fun j ↦ by
        rw [geodesicDist_self (hC.2.2.1 (y k))]; exact geodesicDist_nonneg C (y j) (y k)⟩
    · change ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C (y k) x ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C z x ∂(densityMeasure Ω ρ)
      rw [setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
        (geodesicVoronoiCell_measurableSet hC hΩ_compact.measurableSet y k) (hnull_y k),
        setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
        (geodesicVoronoiCell_measurableSet hC hΩ_compact.measurableSet y k) (hnull_y k)]
      exact hpart_cent k z hz
  exact ⟨hgcvt, prop_gendist_equivalence_forward hC Ω ρ y hgcvt⟩

/-- Under null Voronoi boundary ties at `y`, `l1GeodesicVoronoiEnergy C Ω ρ y` equals the
domain integral `∫_{Ω} min_k d_C(y_k, x) dπ(x)`. -/
theorem l1GeodesicVoronoiEnergy_eq_inf_integral_of_null [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (hnull_y : ∀ k : Fin K,
      (densityMeasure Ω ρ) (geodesicVoronoiCell C Ω y k \ geodesicVoronoiPartition C Ω y k) = 0) :
    l1GeodesicVoronoiEnergy C Ω ρ y =
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (y k) x)
        ∂(densityMeasure Ω ρ) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  rw [l1GeodesicVoronoiEnergy_def, ← sum_partition_inf_l1_energy_eq hC hΩ_compact y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
    (geodesicVoronoiCell_measurableSet hC hΩ_compact.measurableSet y k) (hnull_y k) _

end LloydAndExistence

section L2EquivalenceAndExistence

variable {d K : ℕ}

/-- $L^2$ Proposition 2.2 forward direction: under `(L, δ)`-admissibility, every `IsL2GCVT`
induces a solution `u_k(x) = d_C(y_k, x)`, `μ_k = y_k`, `S_k = V(y_k)` to `IsL2GCVTHJSolution`. -/
theorem prop_l2_gendist_equivalence_forward
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (hl2 : IsL2GCVT C Ω ρ y) :
    IsL2GCVTHJSolution C Ω ρ
      (fun k x ↦ geodesicDist C (y k) x) y (geodesicVoronoiCell C Ω y) := by
  intro k
  refine ⟨?_, ?_, hl2 k⟩
  · simpa using isEikonalValueSol_geodesicDist hC (y k) 0
  · ext x; simp [mem_geodesicVoronoiCell_iff]

/-- $L^2$ Proposition 2.2 backward direction: every solution `(u, μ, S)` of `IsL2GCVTHJSolution`
defines an `IsL2GCVT` `μ` with Voronoi diagrams `S_k = V(μ_k)`. -/
theorem prop_l2_gendist_equivalence_backward
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin K → EuclideanSpace ℝ (Fin d)}
    {S : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hsol : IsL2GCVTHJSolution C Ω ρ u μ S) :
    IsL2GCVT C Ω ρ μ ∧ ∀ k : Fin K, S k = geodesicVoronoiCell C Ω μ k := by
  have hcells : ∀ k : Fin K, S k = geodesicVoronoiCell C Ω μ k := fun k ↦ by
    have huk0 := eikonal_viscosity_unique hC (μ k) 0 (hsol k).1
    have huk : u k = fun x ↦ geodesicDist C (μ k) x := by
      simpa only [neg_zero, zero_add] using huk0
    rw [(hsol k).2.1]
    ext x
    simp only [Set.mem_inter_iff, ProbabilityTheory.mem_genVoronoiCellSet_iff,
      ProbabilityTheory.isInGenVoronoiCell_iff, id_eq, mem_geodesicVoronoiCell_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    have huj0 := eikonal_viscosity_unique hC (μ j) 0 (hsol j).1
    have huj : u j = fun x ↦ geodesicDist C (μ j) x := by
      simpa only [neg_zero, zero_add] using huj0
    rw [huk, huj]
  refine ⟨fun k ↦ ?_, hcells⟩
  have hk := (hsol k).2.2
  rw [hcells k] at hk
  exact hk

/-- $L^2$ Proposition 2.2 equivalence: `IsL2GCVT` is equivalent to `IsL2GCVTHJSolution` with
`u_k(x) = d_C(y_k, x)` and `S_k = V(y_k)` under `(L, δ)`-admissibility. -/
theorem prop_l2_gendist_equivalence
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsL2GCVT C Ω ρ y ↔
      IsL2GCVTHJSolution C Ω ρ
        (fun k x ↦ geodesicDist C (y k) x) y (geodesicVoronoiCell C Ω y) :=
  ⟨prop_l2_gendist_equivalence_forward hC Ω ρ y,
    fun hsol ↦ (prop_l2_gendist_equivalence_backward hC hsol).1⟩

/-- Monotone $L^1$ energy descent of Lloyd's alternating-minimization step: replacing each
generator `y k` by a minimizer `y' k` of `z ↦ ∫_{R_k(y)} d_C(z, x) dπ(x)` and re-partitioning into
`R_k(y')` non-increases the $L^1$ geodesic Voronoi energy. -/
theorem lloyd_l1_energy_descent [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y y' : Fin K → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C (y' k) x ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C (y k) x ∂(densityMeasure Ω ρ)) :
    (∑ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y' k,
        geodesicDist C (y' k) x ∂(densityMeasure Ω ρ)) ≤
    (∑ k : Fin K,
      ∫ x in geodesicVoronoiPartition C Ω y k,
        geodesicDist C (y k) x ∂(densityMeasure Ω ρ)) :=
  lloyd_cost_energy_descent hC hΩ_compact hρ_int (fun x z ↦ geodesicDist C z x)
    (fun _ _ ↦ geodesicDist_nonneg C _ _)
      (fun z ↦ (lipschitzWith_geodesicDist_right hC z).continuous)
    y y' (fun x j ↦ ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
      (fun u g ↦ geodesicDist C g u) y' x j) hstep

/-- Local Lipschitz regularity (Section 2, line 218) of the $L^2$ geodesic $K$-means energy
`w ↦ ∫_{Ω} min_k d_C(x, w_k)^2 dπ(x)` on `Ω^K` (`Set.pi Set.univ fun _ : Fin K ↦ Ω`). -/
theorem lipschitzOnWith_inf_l2_energy [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume) :
    ∃ LΦ : NNReal,
      LipschitzOnWith LΦ
        (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
          ∫ x in Ω,
            Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (w k) ^ 2)
              ∂(densityMeasure Ω ρ))
        (Set.pi Set.univ fun _ : Fin K ↦ Ω) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  let Kset : Set (Fin K → EuclideanSpace ℝ (Fin d)) := Set.pi Set.univ fun _ ↦ Ω
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := hΩ_compact.isBounded.exists_pos_norm_le
  let M_lip : ℝ := 4 * B₀ * δ⁻¹ ^ 2 * μ.real Ω
  let LΦ : NNReal := ⟨M_lip, by
    have hδ_pos : 0 < δ := hC.2.1
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB₀_pos.le) (by positivity))
      ENNReal.toReal_nonneg⟩
  have hint_inf : ∀ w : Fin K → EuclideanSpace ℝ (Fin d),
      IntegrableOn
        (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C x (w j) ^ 2))
        Ω μ := fun w ↦
    integrableOn_of_continuousOn_isCompact hΩ_compact
      (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
        (fun j x ↦ geodesicDist C x (w j) ^ 2) fun j _ ↦
          continuous_geodesicDist_right_sq hC (w j)).continuousOn
  refine ⟨LΦ, LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hpt : ∀ x ∈ Ω,
      |Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (y₁ k) ^ 2) -
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (y₂ k) ^ 2)| ≤
      4 * B₀ * δ⁻¹ ^ 2 * dist y₁ y₂ := fun x hx ↦ by
    have h1 : ∀ a b : Fin K → EuclideanSpace ℝ (Fin d), a ∈ Kset → b ∈ Kset →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ geodesicDist C x (a k) ^ 2) -
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ geodesicDist C x (b k) ^ 2) ≤
        4 * B₀ * δ⁻¹ ^ 2 * dist a b := fun a b ha hb ↦ by
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun k ↦ geodesicDist C x (b k) ^ 2)
      have hle1 := Finset.inf'_le (fun k ↦ geodesicDist C x (a k) ^ 2) (Finset.mem_univ k₀)
      have htri := geodesicDist_triangle hC x (b k₀) (a k₀)
      have hup := geodesicDist_le_inv_mul_dist hC (b k₀) (a k₀)
      rw [dist_comm (b k₀) (a k₀)] at hup
      have hdk := mul_le_mul_of_nonneg_left (dist_le_pi_dist a b k₀) (inv_nonneg.mpr hC.2.1.le)
      have hbd : ∀ z ∈ Ω, geodesicDist C x z ≤ δ⁻¹ * (2 * B₀) := fun z hz ↦
        (geodesicDist_le_inv_mul_dist hC x z).trans
          (mul_le_mul_of_nonneg_left ((dist_eq_norm x z).symm ▸ (norm_sub_le x z).trans
            (by linarith [hB₀ x hx, hB₀ z hz])) (inv_nonneg.mpr hC.2.1.le))
      have ha_bd := hbd (a k₀) (ha k₀ (Set.mem_univ k₀))
      have hb_bd := hbd (b k₀) (hb k₀ (Set.mem_univ k₀))
      have ha0 := geodesicDist_nonneg C x (a k₀)
      have hb0 := geodesicDist_nonneg C x (b k₀)
      have hdiff_le : geodesicDist C x (a k₀) - geodesicDist C x (b k₀) ≤ δ⁻¹ * dist a b := by
        linarith
      have hsq : geodesicDist C x (a k₀) ^ 2 - geodesicDist C x (b k₀) ^ 2 =
          (geodesicDist C x (a k₀) + geodesicDist C x (b k₀)) *
            (geodesicDist C x (a k₀) - geodesicDist C x (b k₀)) := by ring
      have hrhs : (geodesicDist C x (a k₀) + geodesicDist C x (b k₀)) *
          (geodesicDist C x (a k₀) - geodesicDist C x (b k₀)) ≤
          4 * B₀ * δ⁻¹ ^ 2 * dist a b := by
        have := hC.2.1
        have hd : 0 ≤ dist a b := dist_nonneg
        nlinarith [mul_nonneg (show 0 ≤
          geodesicDist C x (a k₀) + geodesicDist C x (b k₀) by linarith)
          (show 0 ≤ δ⁻¹ * dist a b - (geodesicDist C x (a k₀) -
            geodesicDist C x (b k₀)) by linarith),
          mul_nonneg hd (show 0 ≤
            4 * B₀ * δ⁻¹ - (geodesicDist C x (a k₀) + geodesicDist C x (b k₀)) by linarith)]
      linarith
    exact abs_sub_le_iff.mpr ⟨h1 y₁ y₂ hy₁ hy₂, by rw [dist_comm]; exact h1 y₂ y₁ hy₂ hy₁⟩
  let I₁ :=
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (y₁ k) ^ 2)
      ∂μ
  let I₂ :=
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (y₂ k) ^ 2)
      ∂μ
  calc dist I₁ I₂
      = ‖∫ x in Ω, (Finset.univ.inf' Finset.univ_nonempty (fun k ↦ geodesicDist C x (y₁ k) ^ 2) -
          Finset.univ.inf' Finset.univ_nonempty
            (fun k ↦ geodesicDist C x (y₂ k) ^ 2)) ∂μ‖ := by
        dsimp only [I₁, I₂]
        rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub (hint_inf y₁) (hint_inf y₂)]
    _ ≤ (4 * B₀ * δ⁻¹ ^ 2 * dist y₁ y₂) * μ.real Ω :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top μ Ω) fun x hx ↦
          (Real.norm_eq_abs _).symm ▸ hpt x hx
    _ = (LΦ : ℝ) * dist y₁ y₂ := by
        change (4 * B₀ * δ⁻¹ ^ 2 * dist y₁ y₂) * μ.real Ω = M_lip * dist y₁ y₂
        dsimp only [M_lip]; ring

/-- Continuity (Section 2, line 218) of the $L^2$ geodesic $K$-means energy
`w ↦ ∫_{Ω} min_k d_C(x, w_k)^2 dπ(x)` on `Ω^K` (`Set.pi Set.univ fun _ : Fin K ↦ Ω`). -/
theorem continuousOn_inf_l2_energy [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume) :
    ContinuousOn
      (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Ω,
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (w k) ^ 2)
            ∂(densityMeasure Ω ρ))
      (Set.pi Set.univ fun _ : Fin K ↦ Ω) :=
  (lipschitzOnWith_inf_l2_energy hC hΩ_compact hρ_int).choose_spec.continuousOn

private lemma sum_partition_inf_l2_energy_eq [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ) (hsym : IsCentrallySymmetricControl C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y j) ^ 2 ∂μ) =
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C x (y j) ^ 2)
        ∂μ := by
  have hint : IntegrableOn
      (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C x (y j) ^ 2))
      Ω μ :=
    integrableOn_of_continuousOn_isCompact hΩ_compact
      (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
        (fun j x ↦ geodesicDist C x (y j) ^ 2) fun j _ ↦
          continuous_geodesicDist_right_sq hC (y j)).continuousOn
  have h1 := integral_iUnion_fintype (μ := μ)
    (f := fun x ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin K ↦ geodesicDist C x (y j) ^ 2))
    (geodesicVoronoiPartition_pairwiseDisjoint C Ω y)
    (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y)
    (by rw [geodesicVoronoiPartition_iUnion]; exact hint)
  rw [geodesicVoronoiPartition_iUnion] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun j _ ↦ (setIntegral_congr_fun
    (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y j) fun x hx ↦ ?_).symm
  have hxj := (mem_geodesicVoronoiPartition_iff C Ω y j x).mp hx |>.2
  have hmin := ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
    (fun u g ↦ geodesicDist C g u) y x
  rw [hxj] at hmin
  refine le_antisymm (Finset.inf'_le (fun l : Fin K ↦ geodesicDist C x (y l) ^ 2)
    (Finset.mem_univ j)) (Finset.le_inf' Finset.univ_nonempty
    (fun l : Fin K ↦ geodesicDist C x (y l) ^ 2) fun l _ ↦ ?_)
  rw [geodesicDist_comm hsym x (y j), geodesicDist_comm hsym x (y l)]
  exact pow_le_pow_left₀ (geodesicDist_nonneg C _ _) (hmin l) 2

/-- $L^2$ counterpart of `exists_gcvt_and_hj_solution`: on a compact nonempty domain `Ω` with
centrally symmetric `(L, δ)`-admissible control field `C` and integrable density `ρ`, there exists
a configuration `y ∈ Ω^K` globally minimizing `w ↦ ∫ x in Ω, min_k d_C(x, w_k)^2 dπ(x)` on `Ω^K`
and satisfying $L^2$ centroid optimality on every tie-broken Voronoi cell `R_k(y)`. -/
theorem exists_l2_gcvt_and_hj_solution [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (hsym : IsCentrallySymmetricControl C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume) :
    ∃ y : Fin K → EuclideanSpace ℝ (Fin d),
      (∀ k : Fin K, y k ∈ Ω) ∧
      (∀ w : Fin K → EuclideanSpace ℝ (Fin d), (∀ k : Fin K, w k ∈ Ω) →
        ∫ x in Ω,
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (y k) ^ 2)
            ∂(densityMeasure Ω ρ) ≤
        ∫ x in Ω,
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (w k) ^ 2)
            ∂(densityMeasure Ω ρ)) ∧
      (∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)), z ∈ geodesicVoronoiCell C Ω y k →
        ∫ x in geodesicVoronoiPartition C Ω y k,
          geodesicDist C x (y k) ^ 2 ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω y k,
          geodesicDist C x z ^ 2 ∂(densityMeasure Ω ρ)) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  let Kset : Set (Fin K → EuclideanSpace ℝ (Fin d)) := Set.pi Set.univ fun _ ↦ Ω
  let Φ : (Fin K → EuclideanSpace ℝ (Fin d)) → ℝ := fun y ↦
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (y k) ^ 2) ∂μ
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨y, hy_mem, hy_min⟩ := (isCompact_univ_pi fun _ ↦ hΩ_compact).exists_isMinOn
    (⟨fun _ ↦ x₀, fun _ _ ↦ hx₀⟩ : (Set.pi Set.univ fun _ : Fin K ↦ Ω).Nonempty)
    (continuousOn_inf_l2_energy (K := K) hC hΩ_compact hρ_int)
  have hyΩ : ∀ k : Fin K, y k ∈ Ω := fun k ↦ hy_mem k (Set.mem_univ k)
  refine ⟨y, hyΩ, fun w hw ↦ hy_min fun j _ ↦ hw j, fun k z hz ↦ ?_⟩
  let y' : Fin K → EuclideanSpace ℝ (Fin d) := Function.update y k z
  have hy'_mem : y' ∈ Kset := fun j _ ↦ by
    by_cases hjk : j = k <;> simp [y', hjk, hz.1, hyΩ]
  have hΦ_le : Φ y ≤ Φ y' := hy_min hy'_mem
  have hint_inf : IntegrableOn
      (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C x (y' j) ^ 2))
      Ω μ :=
    integrableOn_of_continuousOn_isCompact hΩ_compact
      (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
        (fun j x ↦ geodesicDist C x (y' j) ^ 2) fun j _ ↦
          continuous_geodesicDist_right_sq hC (y' j)).continuousOn
  have hdecomp_y : Φ y =
      ∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y j) ^ 2 ∂μ :=
    (sum_partition_inf_l2_energy_eq hC hsym hΩ_compact y).symm
  have hdecomp_y' : Φ y' ≤
      ∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y' j) ^ 2 ∂μ := by
    have h1 := integral_iUnion_fintype (μ := μ)
      (f := fun x ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin K ↦ geodesicDist C x (y' j) ^ 2))
      (geodesicVoronoiPartition_pairwiseDisjoint C Ω y)
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y)
      (by rw [geodesicVoronoiPartition_iUnion]; exact hint_inf)
    rw [geodesicVoronoiPartition_iUnion] at h1
    change ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin K ↦ geodesicDist C x (y' j) ^ 2) ∂μ ≤ _
    rw [h1]
    refine Finset.sum_le_sum fun j _ ↦ setIntegral_mono_on
      (hint_inf.mono_set
        ((geodesicVoronoiPartition_subset_cell C Ω y j).trans Set.inter_subset_left))
      ((integrableOn_of_continuousOn_isCompact hΩ_compact
        (continuous_geodesicDist_right_sq hC (y' j)).continuousOn).mono_set
        ((geodesicVoronoiPartition_subset_cell C Ω y j).trans Set.inter_subset_left))
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y j)
      fun x _ ↦ Finset.inf'_le (fun l : Fin K ↦ geodesicDist C x (y' l) ^ 2) (Finset.mem_univ j)
  have hsum_le :
      (∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y j) ^ 2 ∂μ) ≤
      ∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y' j) ^ 2 ∂μ := by
    linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum_le
  have hrest_eq :
      (∑ j ∈ Finset.univ.erase k,
        ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y j) ^ 2 ∂μ) =
      ∑ j ∈ Finset.univ.erase k,
        ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y' j) ^ 2 ∂μ :=
    Finset.sum_congr rfl fun j hj ↦ by simp [y', Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hzk : y' k = z := by simp [y']
  rw [hzk] at hsum_le
  linarith

/-- Upgrading a partition-optimal configuration `y` to a genuine `IsL2GCVT` and
`IsL2GCVTHJSolution` whenever the Voronoi boundary tie sets `V(y_k) \ R_k(y)` at `y` have
`π`-measure zero. -/
theorem l2_gcvt_and_hj_of_null_ties_at [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : Fin K → EuclideanSpace ℝ (Fin d)}
    (hyΩ : ∀ k : Fin K, y k ∈ Ω)
    (hpart_cent : ∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)),
      z ∈ geodesicVoronoiCell C Ω y k →
        ∫ x in geodesicVoronoiPartition C Ω y k,
          geodesicDist C x (y k) ^ 2 ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiPartition C Ω y k,
          geodesicDist C x z ^ 2 ∂(densityMeasure Ω ρ))
    (hnull_y : ∀ k : Fin K,
      (densityMeasure Ω ρ) (geodesicVoronoiCell C Ω y k \ geodesicVoronoiPartition C Ω y k) = 0) :
    IsL2GCVT C Ω ρ y ∧
      IsL2GCVTHJSolution C Ω ρ
        (fun k x ↦ geodesicDist C (y k) x) y (geodesicVoronoiCell C Ω y) := by
  have hl2 : IsL2GCVT C Ω ρ y := fun k ↦ by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [mem_geodesicVoronoiCell_iff]
      exact ⟨hyΩ k, fun j ↦ by
        rw [geodesicDist_self (hC.2.2.1 (y k))]; exact geodesicDist_nonneg C (y j) (y k)⟩
    · change ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C x (y k) ^ 2 ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C x z ^ 2 ∂(densityMeasure Ω ρ)
      rw [setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
        (geodesicVoronoiCell_measurableSet hC hΩ_compact.measurableSet y k) (hnull_y k),
        setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
        (geodesicVoronoiCell_measurableSet hC hΩ_compact.measurableSet y k) (hnull_y k)]
      exact hpart_cent k z hz
  exact ⟨hl2, prop_l2_gendist_equivalence_forward hC Ω ρ y hl2⟩

/-- Under null Voronoi boundary ties at `y` and central symmetry of `C`,
`kMeansGeodesicEnergy C Ω ρ y` equals the domain integral
`∫_{Ω} min_k d_C(x, y_k)^2 dπ(x)`. -/
theorem kMeansGeodesicEnergy_eq_inf_integral_of_null [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (hsym : IsCentrallySymmetricControl C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (hnull_y : ∀ k : Fin K,
      (densityMeasure Ω ρ) (geodesicVoronoiCell C Ω y k \ geodesicVoronoiPartition C Ω y k) = 0) :
    kMeansGeodesicEnergy C Ω ρ y =
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (y k) ^ 2)
        ∂(densityMeasure Ω ρ) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  rw [kMeansGeodesicEnergy_def, ← sum_partition_inf_l2_energy_eq hC hsym hΩ_compact y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
    (geodesicVoronoiCell_measurableSet hC hΩ_compact.measurableSet y k) (hnull_y k) _

/-- Verbatim Section 2 `\eqref{eq:gendist_MFG}` equivalence: under `(L, δ)`-admissibility,
`IsGCVTHJSolution` is equivalent to the literal `\eqref{eq:gendist_MFG}` conditions where each
centroid condition quantifies over arbitrary solutions `uy` of `\eqref{eq:gendist_HJ}`
(`IsEikonalValueSol C y 0 uy`) with `y ∈ S k`. -/
theorem prop_gendist_hj_verbatim_iff
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    IsGCVTHJSolution C Ω ρ u μ S ↔
      ∀ k : Fin K,
        IsEikonalValueSol C (μ k) 0 (u k) ∧
        S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
        μ k ∈ S k ∧
        ∀ y ∈ S k, ∀ uy : EuclideanSpace ℝ (Fin d) → ℝ,
          IsEikonalValueSol C y 0 uy →
          ∫ x in S k, u k x ∂(densityMeasure Ω ρ) ≤
            ∫ x in S k, uy x ∂(densityMeasure Ω ρ) := by
  refine ⟨fun hsol k ↦ ?_, fun hverb k ↦ ?_⟩
  · obtain ⟨huk_sol, hSk, hμ_mem, hcent⟩ := hsol k
    have huk_eq : u k = fun x ↦ geodesicDist C (μ k) x := by
      simpa only [neg_zero, zero_add] using eikonal_viscosity_unique hC (μ k) 0 huk_sol
    refine ⟨huk_sol, hSk, hμ_mem, fun y hy uy huy_sol ↦ ?_⟩
    have huy_eq : uy = fun x ↦ geodesicDist C y x := by
      simpa only [neg_zero, zero_add] using eikonal_viscosity_unique hC y 0 huy_sol
    rw [huk_eq, huy_eq]
    exact hcent y hy
  · obtain ⟨huk_sol, hSk, hμ_mem, hmin⟩ := hverb k
    have huk_eq : u k = fun x ↦ geodesicDist C (μ k) x := by
      simpa only [neg_zero, zero_add] using eikonal_viscosity_unique hC (μ k) 0 huk_sol
    refine ⟨huk_sol, hSk, hμ_mem, fun y hy ↦ ?_⟩
    have h1 := hmin y hy (fun x ↦ geodesicDist C y x)
      (by simpa only [neg_zero, zero_add] using isEikonalValueSol_geodesicDist hC y 0)
    rwa [huk_eq] at h1

private lemma euclideanVoronoiCell_convex
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    Convex ℝ (geodesicVoronoiCell euclideanControlField Ω μ k) := by
  have heq : geodesicVoronoiCell euclideanControlField Ω μ k =
      Ω ∩ ⋂ j : Fin K, {x : EuclideanSpace ℝ (Fin d) |
        2 * ⟪x, μ j - μ k⟫ ≤ ‖μ j‖ ^ 2 - ‖μ k‖ ^ 2} := by
    ext x
    simp only [mem_geodesicVoronoiCell_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    rw [(geodesicDist_euclidean (μ k) x).1, (geodesicDist_euclidean (μ j) x).1,
      dist_comm (μ k) x, dist_comm (μ j) x, dist_eq_norm, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
      inner_sub_right]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq]
  refine hΩ_conv.inter (convex_iInter fun j x₁ hx₁ x₂ hx₂ a b ha hb _ ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

private lemma convex_set_average_mem_of_densityPos
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_conv : Convex ℝ S) (hS_meas : MeasurableSet S)
    (hM_pos : 0 < (densityMeasure Ω ρ).real S)
    (hid_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) S (densityMeasure Ω ρ)) :
    ((densityMeasure Ω ρ).real S)⁻¹ • ∫ x in S, x ∂(densityMeasure Ω ρ) ∈ S := by
  classical
  let μ := densityMeasure Ω ρ
  let ybar : EuclideanSpace ℝ (Fin d) := (μ.real S)⁻¹ • ∫ x in S, x ∂μ
  change ybar ∈ S
  by_contra hybar
  have hS_neTop : μ S ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hM_pos).2.ne
  have hac : μ ≪ volume :=
    (MeasureTheory.withDensity_absolutelyContinuous _ _).trans
      (MeasureTheory.Measure.absolutelyContinuous_of_le MeasureTheory.Measure.restrict_le_self)
  have hvol_ne0 : volume S ≠ 0 := fun h0 ↦ by
    have hμ0 : μ S = 0 := hac h0
    have hreal0 : μ.real S = 0 := by simp [MeasureTheory.measureReal_def, hμ0]
    linarith
  rcases eq_or_ne (affineSpan ℝ S) ⊤ with hspan | hspan
  · have hμ_front0 : μ (frontier S) = 0 := hac (hS_conv.addHaar_frontier volume)
    have hμ_sdiff : μ (S \ interior S) = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure) hμ_front0
    have hμ_int_pos : 0 < μ (interior S) := by
      have hsub : μ S ≤ μ (interior S) + μ (S \ interior S) := by
        have hinc : S ⊆ interior S ∪ (S \ interior S) := fun x hx ↦
          by_cases (fun hi : x ∈ interior S ↦ Or.inl hi) (fun hi ↦ Or.inr ⟨hx, hi⟩)
        exact (measure_mono hinc).trans (measure_union_le _ _)
      rw [hμ_sdiff, add_zero] at hsub
      exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp hM_pos).1 hsub
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS_conv.interior isOpen_interior
      (fun hmem ↦ hybar (interior_subset hmem))
    have hfa : ∀ᵐ x ∂(μ.restrict S), f x < f ybar := by
      have hae_int : ∀ᵐ x ∂(μ.restrict S), x ∈ interior S := by
        rw [ae_iff, MeasureTheory.Measure.restrict_apply' hS_meas]
        have hsub : {a | ¬a ∈ interior S} ∩ S ⊆ S \ interior S := fun _ hx ↦ ⟨hx.2, hx.1⟩
        exact measure_mono_null hsub hμ_sdiff
      filter_upwards [hae_int] with x hxint
      exact hf x hxint
    have hle_pos : 0 < ∫ x in S, (f ybar - f x) ∂μ := by
      have hint_sub : IntegrableOn (fun x ↦ f ybar - f x) S μ :=
        (integrableOn_const (hs := hS_neTop)).sub (f.integrable_comp hid_int)
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
      · have hpos_sub : interior S ∩ S ⊆ Function.support (fun x ↦ f ybar - f x) ∩ S :=
          fun x hx ↦ ⟨sub_ne_zero.mpr (hf x hx.1).ne', hx.2⟩
        have hμ_intS : μ (interior S ∩ S) = μ (interior S) :=
          congrArg μ (Set.inter_eq_left.mpr interior_subset)
        exact (hμ_intS ▸ hμ_int_pos).trans_le (measure_mono hpos_sub)
      · exact hfa.mono fun x hx ↦ sub_nonneg.mpr hx.le
      · exact hint_sub
    have hzero : ∫ x in S, (f ybar - f x) ∂μ = 0 := by
      have hcomm := ContinuousLinearMap.integral_comp_comm f hid_int
      rw [integral_sub (integrableOn_const (hs := hS_neTop)) (f.integrable_comp hid_int),
        MeasureTheory.setIntegral_const, smul_eq_mul, hcomm]
      have hfy : f ybar = (μ.real S)⁻¹ * f (∫ x in S, x ∂μ) := by
        dsimp only [ybar]; rw [f.map_smul, smul_eq_mul]
      rw [hfy, mul_inv_cancel_left₀ hM_pos.ne', sub_self]
    linarith
  · exact hvol_ne0 (measure_mono_null (subset_affineSpan ℝ S)
      (MeasureTheory.Measure.addHaar_affineSubspace volume (affineSpan ℝ S) hspan))

/-- Section 1 `\eqref{HJ}` and Remark 2.2 `\eqref{centroids}` equivalence in the Euclidean case
`C = euclideanControlField`: on a convex domain `Ω`, for
`S k := geodesicVoronoiCell euclideanControlField Ω μ k` with positive cell masses and
center-of-mass integrability, the Euclidean eikonal–Voronoi–center-of-mass system `\eqref{HJ}`
is equivalent to `IsL2GCVT` together with `IsL2GCVTHJSolution`. -/
theorem euclidean_hj_system_iff_l2_gcvt
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin K → EuclideanSpace ℝ (Fin d)}
    (hΩ_conv : Convex ℝ Ω)
    (hV_meas : ∀ k : Fin K,
      MeasurableSet (geodesicVoronoiCell euclideanControlField Ω μ k))
    (hM_pos : ∀ k : Fin K,
      0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω μ k))
    (hid_int : ∀ k : Fin K,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x)
        (geodesicVoronoiCell euclideanControlField Ω μ k) (densityMeasure Ω ρ))
    (hsq_int : ∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun x ↦ ‖z - x‖ ^ 2)
        (geodesicVoronoiCell euclideanControlField Ω μ k) (densityMeasure Ω ρ))
    (hμΩ : ∀ k : Fin K, μ k ∈ Ω) :
    (let S := geodesicVoronoiCell euclideanControlField Ω μ
     ∀ k : Fin K,
       IsEikonalValueSol euclideanControlField (μ k) 0
         (fun x ↦ geodesicDist euclideanControlField (μ k) x) ∧
       S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet
         (fun x j ↦ geodesicDist euclideanControlField (μ j) x) id k ∧
       μ k = ((densityMeasure Ω ρ).real (S k))⁻¹ •
         ∫ x in S k, x ∂(densityMeasure Ω ρ)) ↔
    (IsL2GCVT euclideanControlField Ω ρ μ ∧
      IsL2GCVTHJSolution euclideanControlField Ω ρ
        (fun k x ↦ geodesicDist euclideanControlField (μ k) x) μ
        (geodesicVoronoiCell euclideanControlField Ω μ)) := by
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  have hsym := (isAdmissible_euclideanControlField (d := d)).2
  let S := geodesicVoronoiCell euclideanControlField Ω μ
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · have hl2 : IsL2GCVT euclideanControlField Ω ρ μ := fun j ↦ by
      refine ⟨?_, fun z _ ↦ ?_⟩
      · rw [mem_geodesicVoronoiCell_iff]
        exact ⟨hμΩ j, fun l ↦ by
          rw [geodesicDist_self (hadm.2.2.1 (μ j))]
          exact geodesicDist_nonneg euclideanControlField (μ l) (μ j)⟩
      · have horth := euclidean_centroid_eq_center_of_mass (hV_meas j) (hM_pos j)
          (hid_int j) (hsq_int j) z
        dsimp only at horth
        have hcom : μ j = ((densityMeasure Ω ρ).real (S j))⁻¹ •
            ∫ x in S j, x ∂(densityMeasure Ω ρ) := (h j).2.2
        rw [← hcom] at horth
        have hnn : 0 ≤ (densityMeasure Ω ρ).real (S j) * ‖z - μ j‖ ^ 2 :=
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
        change ∫ x in S j, geodesicDist euclideanControlField x (μ j) ^ 2 ∂(densityMeasure Ω ρ) ≤
          ∫ x in S j, geodesicDist euclideanControlField x z ^ 2 ∂(densityMeasure Ω ρ)
        simp_rw [geodesicDist_comm hsym _ (μ j), geodesicDist_comm hsym _ z]
        linarith
    exact ⟨hl2, prop_l2_gendist_equivalence_forward hadm Ω ρ μ hl2⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [neg_zero, zero_add] using isEikonalValueSol_geodesicDist hadm (μ k) 0
    · ext x; simp [mem_geodesicVoronoiCell_iff]
    · let ybar : EuclideanSpace ℝ (Fin d) :=
        ((densityMeasure Ω ρ).real (S k))⁻¹ • ∫ x in S k, x ∂(densityMeasure Ω ρ)
      have hybar_mem : ybar ∈ S k := convex_set_average_mem_of_densityPos
        (euclideanVoronoiCell_convex hΩ_conv μ k) (hV_meas k) (hM_pos k) (hid_int k)
      have horth := euclidean_centroid_eq_center_of_mass (hV_meas k) (hM_pos k)
        (hid_int k) (hsq_int k) (μ k)
      dsimp only at horth
      have hmin := (h.1 k).2 ybar hybar_mem
      change ∫ x in S k, geodesicDist euclideanControlField x (μ k) ^ 2 ∂(densityMeasure Ω ρ) ≤
        ∫ x in S k, geodesicDist euclideanControlField x ybar ^ 2 ∂(densityMeasure Ω ρ) at hmin
      simp_rw [geodesicDist_comm hsym _ (μ k), geodesicDist_comm hsym _ ybar] at hmin
      have hmul_le : (densityMeasure Ω ρ).real (S k) * ‖μ k - ybar‖ ^ 2 ≤ 0 := by linarith
      have hsq0 : ‖μ k - ybar‖ ^ 2 ≤ 0 := by nlinarith [hM_pos k]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

/-- Arbitrary-solution Section 1 `\eqref{HJ}` characterization: given any `(u, μ, S)` solving the
Euclidean eikonal equations `|Du_k| = 1`, `u_k(μ_k) = 0`, the Voronoi cell relation on `Ω`, and
the center-of-mass identity `\eqref{centroids}` on each `S k` of positive mass, we recover
`u k = fun x ↦ dist (μ k) x`, `S k = geodesicVoronoiCell euclideanControlField Ω μ k`,
`IsL2GCVT euclideanControlField Ω ρ μ`, and `IsL2GCVTHJSolution euclideanControlField Ω ρ u μ S`. -/
theorem euclidean_hj_system_of_sol
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin K → EuclideanSpace ℝ (Fin d)}
    {S : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hsol : ∀ k : Fin K,
      IsEikonalValueSol euclideanControlField (μ k) 0 (u k) ∧
      S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k)
    (hμΩ : ∀ k : Fin K, μ k ∈ Ω)
    (hM_pos : ∀ k : Fin K, 0 < (densityMeasure Ω ρ).real (S k))
    (hid_int : ∀ k : Fin K,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) (S k) (densityMeasure Ω ρ))
    (hsq_int : ∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun x ↦ ‖z - x‖ ^ 2) (S k) (densityMeasure Ω ρ))
    (hcom : ∀ k : Fin K,
      μ k = ((densityMeasure Ω ρ).real (S k))⁻¹ • ∫ x in S k, x ∂(densityMeasure Ω ρ))
    (hS_meas : ∀ k : Fin K, MeasurableSet (S k)) :
    (∀ k : Fin K, u k = fun x ↦ dist (μ k) x) ∧
      (∀ k : Fin K, S k = geodesicVoronoiCell euclideanControlField Ω μ k) ∧
      IsL2GCVT euclideanControlField Ω ρ μ ∧
      IsL2GCVTHJSolution euclideanControlField Ω ρ u μ S := by
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  have hsym := (isAdmissible_euclideanControlField (d := d)).2
  have huk_geo : ∀ k : Fin K, u k = fun x ↦ geodesicDist euclideanControlField (μ k) x := fun k ↦ by
    simpa only [neg_zero, zero_add] using eikonal_viscosity_unique hadm (μ k) 0 (hsol k).1
  have huk_dist : ∀ k : Fin K, u k = fun x ↦ dist (μ k) x := fun k ↦ by
    ext x; simp only [huk_geo k, (geodesicDist_euclidean (μ k) x).1]
  have hS_eq : ∀ k : Fin K, S k = geodesicVoronoiCell euclideanControlField Ω μ k := fun k ↦ by
    rw [(hsol k).2]; ext x
    simp only [Set.mem_inter_iff, ProbabilityTheory.mem_genVoronoiCellSet_iff,
      ProbabilityTheory.isInGenVoronoiCell_iff, id_eq, mem_geodesicVoronoiCell_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by rw [huk_geo k, huk_geo j]
  have hl2 : IsL2GCVT euclideanControlField Ω ρ μ := fun k ↦ by
    refine ⟨?_, fun z _ ↦ ?_⟩
    · rw [mem_geodesicVoronoiCell_iff]
      exact ⟨hμΩ k, fun j ↦ by
        rw [geodesicDist_self (hadm.2.2.1 (μ k))]
        exact geodesicDist_nonneg euclideanControlField (μ j) (μ k)⟩
    · have horth := euclidean_centroid_eq_center_of_mass (hS_meas k) (hM_pos k)
        (hid_int k) (hsq_int k) z
      dsimp only at horth; rw [← hcom k] at horth
      have hnn : 0 ≤ (densityMeasure Ω ρ).real (S k) * ‖z - μ k‖ ^ 2 :=
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      change ∫ x in geodesicVoronoiCell euclideanControlField Ω μ k,
          geodesicDist euclideanControlField x (μ k) ^ 2 ∂(densityMeasure Ω ρ) ≤
        ∫ x in geodesicVoronoiCell euclideanControlField Ω μ k,
          geodesicDist euclideanControlField x z ^ 2 ∂(densityMeasure Ω ρ)
      rw [← hS_eq k]
      simp_rw [geodesicDist_comm hsym _ (μ k), geodesicDist_comm hsym _ z]
      linarith
  refine ⟨huk_dist, hS_eq, hl2, fun k ↦ ⟨(hsol k).1, (hsol k).2, ?_⟩⟩
  rw [hS_eq k]; exact hl2 k

end L2EquivalenceAndExistence

end Papers.arxiv_2106_10663
