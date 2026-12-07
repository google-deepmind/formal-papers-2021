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

public import Papers.arxiv_2106_10663.VoronoiAndPower

/-!
# Unconditional Euclidean Existence and Critical Points

Formalization of the Euclidean existence and $K$-means critical-point results of Section 2 and
Section 1 (`\eqref{HJ}`) in Camilli–Festa (`arXiv:2106.10663v3`):

* Shared measure, density (`measureReal_eq_of_subset_ae_eq`), and geodesic Voronoi partition
  helpers.
* Nullity of Euclidean Voronoi boundary ties (`euclidean_voronoi_tie_null`) for all dimensions `d`.
* Distinctness of optimal generators (`pairwise_ne_of_isMinOn_l1_energy`,
  `pairwise_ne_of_isMinOn_l2_energy`) and unconditional Euclidean existence of $L^1$/$L^2$
  GCVTs and coupled HJ solutions (`exists_euclidean_l1_gcvt_and_hj`,
  `exists_euclidean_l2_gcvt_and_hj`).
* Local minima and Fréchet differentiability / critical-point equivalence for the Euclidean
  $K$-means functional (`l2_gcvt_of_isLocalMin_inf_energy`, `hasFDerivAt_euclidean_kMeansEnergy`,
  `euclidean_kMeansEnergy_critical_iff_l2_gcvt`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section MeasureAndGeometryHelpers

lemma isFiniteMeasure_densityMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_int : IntegrableOn ρ Ω volume) :
    IsFiniteMeasure (densityMeasure Ω ρ) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.setLIntegral_univ]
  exact lt_of_le_of_lt
    (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (ρ x)) hρ_int.2

lemma densityMeasure_compl_eq_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (densityMeasure Ω ρ) Ωᶜ = 0 := by
  have hvol : (volume.restrict Ω) Ωᶜ = 0 := by
    rw [Measure.restrict_apply hΩ.compl, Set.compl_inter_self, measure_empty]
  rw [densityMeasure_def]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _ hvol

lemma densityMeasure_inter_eq {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    (densityMeasure Ω ρ) A = (densityMeasure Ω ρ) (Ω ∩ A) := by
  have hsub_compl : A \ (Ω ∩ A) ⊆ Ωᶜ := fun x hx hxΩ ↦ hx.2 ⟨hxΩ, hx.1⟩
  have hnull : (densityMeasure Ω ρ) (A \ (Ω ∩ A)) = 0 :=
    measure_mono_null hsub_compl (densityMeasure_compl_eq_zero hΩ ρ)
  refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
  have hsub : A ⊆ (Ω ∩ A) ∪ (A \ (Ω ∩ A)) := fun x hx ↦
    by_cases (fun h : x ∈ Ω ↦ Or.inl ⟨h, hx⟩) (fun h ↦ Or.inr ⟨hx, fun ⟨h', _⟩ ↦ h h'⟩)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))

lemma setIntegral_inter_eq_of_measurableSet {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x in A, f x ∂(densityMeasure Ω ρ) =
      ∫ x in Ω ∩ A, f x ∂(densityMeasure Ω ρ) := by
  have hsub_compl : A \ (Ω ∩ A) ⊆ Ωᶜ := fun x hx hxΩ ↦ hx.2 ⟨hxΩ, hx.1⟩
  have hnull : (densityMeasure Ω ρ) (A \ (Ω ∩ A)) = 0 :=
    measure_mono_null hsub_compl (densityMeasure_compl_eq_zero hΩ ρ)
  have hae : (Ω ∩ A) =ᵐ[densityMeasure Ω ρ] A := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull)
    change ¬(x ∈ Ω ∩ A ↔ x ∈ A) at hx
    by_cases h1 : x ∈ Ω ∩ A
    · exact False.elim (hx ⟨fun _ ↦ h1.2, fun _ ↦ h1⟩)
    · by_cases h2 : x ∈ A
      · exact ⟨h2, h1⟩
      · exact False.elim (hx ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (h2 h)⟩)
  exact (MeasureTheory.setIntegral_congr_set hae).symm

lemma setIntegral_eq_of_subset_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set α} (hsub : A ⊆ B) (hnull : μ (B \ A) = 0) (f : α → E) :
    ∫ x in B, f x ∂μ = ∫ x in A, f x ∂μ := by
  have hae : A =ᵐ[μ] B := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull)
    change ¬(x ∈ A ↔ x ∈ B) at hx
    by_cases hA : x ∈ A
    · exact False.elim (hx ⟨fun _ ↦ hsub hA, fun _ ↦ hA⟩)
    · by_cases hB : x ∈ B
      · exact ⟨hB, hA⟩
      · exact False.elim (hx ⟨fun h ↦ False.elim (hA h), fun h ↦ False.elim (hB h)⟩)
  exact (MeasureTheory.setIntegral_congr_set hae).symm

lemma measureReal_eq_of_subset_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hsub : A ⊆ B) (hnull : μ (B \ A) = 0) :
    μ.real B = μ.real A := by
  simpa using setIntegral_eq_of_subset_ae_eq hsub hnull (fun _ ↦ (1 : ℝ))

lemma integrableOn_of_continuousOn_isCompact {d : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hΩ : IsCompact Ω) {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : ContinuousOn f Ω) :
    IntegrableOn f Ω μ := by
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hf
  exact IntegrableOn.of_bound (measure_lt_top μ Ω) (hf.aestronglyMeasurable hΩ.measurableSet) C
    (ae_restrict_of_forall_mem hΩ.measurableSet hC)

lemma integrable_norm_sq_densityMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (densityMeasure Ω ρ) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  have hIntOn : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) Ω
      (densityMeasure Ω ρ) :=
    integrableOn_of_continuousOn_isCompact hΩ_compact (continuous_norm.pow 2).continuousOn
  rw [← MeasureTheory.integrableOn_univ]
  have hae : Set.univ =ᵐ[densityMeasure Ω ρ] Ω :=
    MeasureTheory.ae_eq_set.mpr
      ⟨by
        rw [← Set.compl_eq_univ_sdiff]
        exact densityMeasure_compl_eq_zero hΩ_compact.measurableSet ρ, by simp⟩
  exact hIntOn.congr_set_ae hae

lemma continuous_finset_inf'_real {α ι : Type*} [TopologicalSpace α]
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

private lemma volume_bisector_eq_zero {d : ℕ}
    {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) :
    volume {x : EuclideanSpace ℝ (Fin d) | 2 * ⟪x, b - a⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2} = 0 := by
  let s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {x | 2 * ⟪x, b - a⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        change 2 * ⟪c • (p₁ -ᵥ p₂) +ᵥ p₃, b - a⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2
        change 2 * ⟪p₁, b - a⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2 at hp₁
        change 2 * ⟪p₂, b - a⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2 at hp₂
        change 2 * ⟪p₃, b - a⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2 at hp₃
        rw [vadd_eq_add, vsub_eq_sub, inner_add_left, real_inner_smul_left, inner_sub_left]
        have hdiff : ⟪p₁, b - a⟫ - ⟪p₂, b - a⟫ = 0 := by linarith
        rw [hdiff, mul_zero, zero_add]
        exact hp₃ }
  have hs_ne_top : s ≠ ⊤ := by
    intro htop
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ s := by rw [htop]; simp
    have hv : (b - a) ∈ s := by rw [htop]; simp
    change 2 * ⟪(0 : EuclideanSpace ℝ (Fin d)), b - a⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2 at h0
    change 2 * ⟪b - a, b - a⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2 at hv
    rw [inner_zero_left, mul_zero] at h0
    rw [← h0, real_inner_self_eq_norm_sq] at hv
    exact hab.symm (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))
  exact MeasureTheory.Measure.addHaar_affineSubspace volume s hs_ne_top

private lemma norm_sub_sq_eq_bisector_diff {d : ℕ}
    (x a b : EuclideanSpace ℝ (Fin d)) :
    ‖x - a‖ ^ 2 - ‖x - b‖ ^ 2 = 2 * ⟪x, b - a⟫ - (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
  rw [norm_sub_sq_real x a, norm_sub_sq_real x b, inner_sub_right]
  ring

/-- Nullity of Euclidean Voronoi boundary ties (`V(y_i) \ R_i(y)`) for all dimensions `d`
under pairwise distinct generators `y i ≠ y j`: tie points lie in a finite union of proper
bisector hyperplanes of zero Lebesgue (hence zero `densityMeasure`) measure. -/
theorem euclidean_voronoi_tie_null {d K : ℕ} [NeZero K]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (hy_inj : Pairwise fun i j ↦ y i ≠ y j)
    (i : Fin K) :
    (densityMeasure Ω ρ)
      (geodesicVoronoiCell euclideanControlField Ω y i \
        geodesicVoronoiPartition euclideanControlField Ω y i) = 0 := by
  have hsub : geodesicVoronoiCell euclideanControlField Ω y i \
      geodesicVoronoiPartition euclideanControlField Ω y i ⊆
      ⋃ j ∈ Finset.univ.erase i,
        {x : EuclideanSpace ℝ (Fin d) | 2 * ⟪x, y j - y i⟫ = ‖y j‖ ^ 2 - ‖y i‖ ^ 2} := by
    rintro x ⟨hxV, hxR⟩
    have hxV' := (mem_geodesicVoronoiCell_iff _ _ _ _ _).mp hxV
    have hna : ¬ (ProbabilityTheory.genVoronoiAssign
        (fun u g ↦ geodesicDist euclideanControlField g u) y x = i) := fun h ↦ hxR ⟨hxV'.1, h⟩
    rw [ProbabilityTheory.genVoronoiAssign_eq_iff,
      ProbabilityTheory.isInGenVoronoiCell_iff] at hna
    have h2 : ¬ ∀ j : Fin K, j < i →
        geodesicDist euclideanControlField (y i) x < geodesicDist euclideanControlField (y j) x :=
      fun h ↦ hna ⟨hxV'.2, h⟩
    push Not at h2
    obtain ⟨j, hji, hj⟩ := h2
    have hle := hxV'.2 j
    rw [(geodesicDist_euclidean (y i) x).1, (geodesicDist_euclidean (y j) x).1,
      dist_comm (y i) x, dist_comm (y j) x, dist_eq_norm, dist_eq_norm] at hle hj
    have heq_sq : ‖x - y i‖ ^ 2 - ‖x - y j‖ ^ 2 = 0 := by
      have heq : ‖x - y i‖ = ‖x - y j‖ := le_antisymm hle hj
      rw [heq, sub_self]
    rw [norm_sub_sq_eq_bisector_diff] at heq_sq
    exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨ne_of_lt hji, Finset.mem_univ j⟩)
      (by dsimp only [Set.mem_ofPred_eq]; linarith)
  have hvol : volume (⋃ j ∈ Finset.univ.erase i,
      {x : EuclideanSpace ℝ (Fin d) | 2 * ⟪x, y j - y i⟫ = ‖y j‖ ^ 2 - ‖y i‖ ^ 2}) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j hj ↦
      volume_bisector_eq_zero (hy_inj (Finset.mem_erase.mp hj).1.symm)
  have hnull_vol : (volume.restrict Ω) (geodesicVoronoiCell euclideanControlField Ω y i \
      geodesicVoronoiPartition euclideanControlField Ω y i) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (measure_mono_null hsub hvol).le)
  rw [densityMeasure_def]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _ hnull_vol

end MeasureAndGeometryHelpers

section DistinctnessAndEuclideanExistence

private lemma exists_mem_interior_not_mem_range {d K : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_int : (interior Ω).Nonempty)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∃ z ∈ interior Ω, ∀ k : Fin K, z ≠ y k := by
  classical
  obtain ⟨x₀, hx₀⟩ := hΩ_int
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let idx0 : Fin d := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single idx0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  let f : Fin (K + 1) → EuclideanSpace ℝ (Fin d) := fun n ↦
    x₀ + ((r * ((n : ℕ) + 1 : ℝ)) / (2 * (K + 1 : ℝ))) • e₀
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hsub : (((r * ((a : ℕ) + 1 : ℝ)) / (2 * (K + 1 : ℝ))) -
        ((r * ((b : ℕ) + 1 : ℝ)) / (2 * (K + 1 : ℝ)))) • e₀ = 0 := by
      have := congrArg (fun q ↦ q - x₀) hab
      simp only [f, add_sub_cancel_left] at this
      rw [sub_smul, this, sub_self]
    have hcoeff : (r * ((a : ℕ) + 1 : ℝ)) / (2 * (K + 1 : ℝ)) =
        (r * ((b : ℕ) + 1 : ℝ)) / (2 * (K + 1 : ℝ)) := by
      have hne : e₀ ≠ 0 := fun h ↦ by
        have := congrArg norm h
        rw [he₀_norm, norm_zero] at this
        exact one_ne_zero this
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
    have hpos_den : (0 : ℝ) < 2 * (K + 1 : ℝ) := by positivity
    have hnat : ((a : ℕ) + 1 : ℝ) = ((b : ℕ) + 1 : ℝ) := by
      have hmul := congrArg (fun t ↦ t * (2 * (K + 1 : ℝ))) hcoeff
      rw [div_mul_cancel₀ _ hpos_den.ne', div_mul_cancel₀ _ hpos_den.ne'] at hmul
      exact mul_left_cancel₀ hr.ne' hmul
    exact Fin.ext (by exact_mod_cast add_right_cancel hnat)
  have hf_ball : ∀ n : Fin (K + 1), f n ∈ interior Ω := fun n ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm,
      show f n - x₀ = ((r * ((n : ℕ) + 1 : ℝ)) / (2 * (K + 1 : ℝ))) • e₀ from by
        simp only [f]; module,
      norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hle : ((n : ℕ) + 1 : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast n.isLt
    have hdiv : (r * ((n : ℕ) + 1 : ℝ)) / (2 * (K + 1 : ℝ)) ≤ r / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [hr]
    linarith
  have hcard : (Finset.univ.image y).card < (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans (by simp))
  obtain ⟨z, hz_f, hz_y⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz_f
  refine ⟨f n, hf_ball n, fun k hk ↦ hz_y (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)⟩

private lemma densityMeasure_ball_pos {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_int : IntegrableOn ρ Ω volume) (hρ_pos : ∀ x ∈ interior Ω, 0 < ρ x)
    {z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball z r ⊆ interior Ω) :
    0 < (densityMeasure Ω ρ) (Metric.ball z r) := by
  let B := Metric.ball z r
  have hBΩ : B ⊆ Ω := hB_sub.trans interior_subset
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hvol_pos : 0 < volume B := Metric.measure_ball_pos volume z hr
  have hae_B : AEStronglyMeasurable ρ (volume.restrict B) :=
    hρ_int.aestronglyMeasurable.mono_measure (Measure.restrict_mono hBΩ le_rfl)
  have hf_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ x)) (volume.restrict B) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hae_B.aemeasurable
  have hpos_lint : 0 < ∫⁻ x, ENNReal.ofReal (ρ x) ∂(volume.restrict B) := by
    by_contra h0
    have hzero : ∫⁻ x, ENNReal.ofReal (ρ x) ∂(volume.restrict B) = 0 :=
      le_antisymm (not_lt.mp h0) bot_le
    rw [MeasureTheory.lintegral_eq_zero_iff' hf_ae] at hzero
    have hae_null : volume (B ∩ {x | ENNReal.ofReal (ρ x) ≠ 0}) = 0 := by
      have h1 : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal (ρ x) = 0 := hzero
      rw [ae_iff, Measure.restrict_apply' hB_meas] at h1
      simpa only [Set.inter_comm] using h1
    have hsub : B ⊆ B ∩ {x | ENNReal.ofReal (ρ x) ≠ 0} := fun x hx ↦
      ⟨hx, (ENNReal.ofReal_pos.mpr (hρ_pos x (hB_sub hx))).ne'⟩
    exact hvol_pos.ne' (measure_mono_null hsub hae_null)
  rw [densityMeasure_def, MeasureTheory.withDensity_apply _ hB_meas,
    Measure.restrict_restrict hB_meas, Set.inter_eq_left.mpr hBΩ]
  exact hpos_lint

private lemma strict_decrease_of_update_interior {d K : ℕ} [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_pos : ∀ x ∈ interior Ω, 0 < ρ x)
    (cost : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcost_self : ∀ z, cost z z = 0)
    (hcost_pos : ∀ x w, x ≠ w → 0 < cost x w)
    (hcost_cont : ∀ w, Continuous (fun x ↦ cost x w))
    {y : Fin K → EuclideanSpace ℝ (Fin d)}
    (hy_min : IsMinOn
      (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ cost x (w k))
          ∂(densityMeasure Ω ρ))
      (Set.pi Set.univ fun _ : Fin K ↦ Ω) y)
    (hy_mem : y ∈ Set.pi Set.univ fun _ : Fin K ↦ Ω)
    (j : Fin K) {z : EuclideanSpace ℝ (Fin d)} (hz_int : z ∈ interior Ω)
    (hz_ne : ∀ k : Fin K, z ≠ y k)
    (S_zero : Set (EuclideanSpace ℝ (Fin d)))
    (hS_meas : MeasurableSet S_zero)
    (hS_null : (densityMeasure Ω ρ) S_zero = 0)
    (hle_outside : ∀ x ∈ Ω \ S_zero,
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ cost x (Function.update y j z k)) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ cost x (y k))) :
    False := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  let y' : Fin K → EuclideanSpace ℝ (Fin d) := Function.update y j z
  have hy'_mem : y' ∈ Set.pi Set.univ fun _ : Fin K ↦ Ω := fun k _ ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [y', interior_subset hz_int]
    · simp [y', hkj, hy_mem k (Set.mem_univ k)]
  let g : (Fin K → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ := fun w x ↦
    Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ cost x (w k))
  have hg_cont : ∀ w, Continuous (g w) := fun w ↦
    continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
      (fun k x ↦ cost x (w k)) fun k _ ↦ hcost_cont (w k)
  let c : ℝ := g y z
  have hc_pos : 0 < c := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin K ↦ cost z (y k))
    change 0 < Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ cost z (y k))
    rw [hk₀]
    exact hcost_pos z (y k₀) (hz_ne k₀)
  have hgy'_z : g y' z < c / 4 := by
    have hle : g y' z ≤ cost z (y' j) :=
      Finset.inf'_le (fun k : Fin K ↦ cost z (y' k)) (Finset.mem_univ j)
    simp only [y', Function.update_self, hcost_self] at hle
    linarith
  have hopen : IsOpen (interior Ω ∩ ({x | c / 2 < g y x} ∩ {x | g y' x < c / 4})) :=
    isOpen_interior.inter ((isOpen_lt continuous_const (hg_cont y)).inter
      (isOpen_lt (hg_cont y') continuous_const))
  have hz_mem_open : z ∈ interior Ω ∩ ({x | c / 2 < g y x} ∩ {x | g y' x < c / 4}) :=
    ⟨hz_int, by change c / 2 < c; linarith, hgy'_z⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz_mem_open
  let B := Metric.ball z r
  have hB_int : B ⊆ interior Ω := fun x hx ↦ (hball hx).1
  have hB_Ω : B ⊆ Ω := hB_int.trans interior_subset
  have hμB_pos : 0 < μ B := densityMeasure_ball_pos hρ_int hρ_pos hr hB_int
  have hμBS_pos : 0 < μ.real (B \ S_zero) := by
    have hle : μ B ≤ μ (B \ S_zero) + μ S_zero :=
      (measure_mono (fun x hx ↦ by_cases (fun hs : x ∈ S_zero ↦ Or.inr hs)
        (fun hs ↦ Or.inl ⟨hx, hs⟩))).trans (measure_union_le _ _)
    rw [hS_null, add_zero] at hle
    exact ENNReal.toReal_pos (lt_of_lt_of_le hμB_pos hle).ne' (measure_ne_top μ _)
  have hint_g : ∀ w, IntegrableOn (g w) Ω μ := fun w ↦
    integrableOn_of_continuousOn_isCompact hΩ_compact (hg_cont w).continuousOn
  have hint_sub : IntegrableOn (fun x ↦ g y x - g y' x) (Ω \ S_zero) μ :=
    ((hint_g y).sub (hint_g y')).mono_set Set.sdiff_subset
  have hΩ_eq : ∫ x in Ω, (g y x - g y' x) ∂μ = ∫ x in Ω \ S_zero, (g y x - g y' x) ∂μ :=
    setIntegral_eq_of_subset_ae_eq Set.sdiff_subset
      (measure_mono_null (fun x hx ↦ by
        by_contra hxS
        exact hx.2 ⟨hx.1, hxS⟩) hS_null) _
  have hBS_sub : B \ S_zero ⊆ Ω \ S_zero := Set.sdiff_subset_sdiff_left hB_Ω
  have hsplit : ∫ x in Ω \ S_zero, (g y x - g y' x) ∂μ =
      (∫ x in B \ S_zero, (g y x - g y' x) ∂μ) +
        ∫ x in (Ω \ S_zero) \ (B \ S_zero), (g y x - g y' x) ∂μ := by
    have hdisj : Disjoint (B \ S_zero) ((Ω \ S_zero) \ (B \ S_zero)) := disjoint_sdiff_self_right
    have hU : (B \ S_zero) ∪ ((Ω \ S_zero) \ (B \ S_zero)) = Ω \ S_zero :=
      Set.union_sdiff_cancel hBS_sub
    have hmeas₁ : MeasurableSet (B \ S_zero) := Metric.isOpen_ball.measurableSet.diff hS_meas
    have hmeas₂ : MeasurableSet ((Ω \ S_zero) \ (B \ S_zero)) :=
      (hΩ_compact.measurableSet.diff hS_meas).diff hmeas₁
    rw [← MeasureTheory.setIntegral_union hdisj hmeas₂ (hint_sub.mono_set hBS_sub)
      (hint_sub.mono_set Set.sdiff_subset), hU]
  have hpos_BS : 0 < ∫ x in B \ S_zero, (g y x - g y' x) ∂μ := by
    have hmeas_BS : MeasurableSet (B \ S_zero) := Metric.isOpen_ball.measurableSet.diff hS_meas
    have hle_const : ∫ _ in B \ S_zero, (c / 4) ∂μ ≤ ∫ x in B \ S_zero, (g y x - g y' x) ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
        (hint_sub.mono_set hBS_sub) hmeas_BS fun x hx ↦ ?_
      have h1 : c / 2 < g y x := (hball hx.1).2.1
      have h2 : g y' x < c / 4 := (hball hx.1).2.2
      linarith
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hle_const
    exact lt_of_lt_of_le (mul_pos hμBS_pos (by positivity)) hle_const
  have hnn_rest : 0 ≤ ∫ x in (Ω \ S_zero) \ (B \ S_zero), (g y x - g y' x) ∂μ :=
    setIntegral_nonneg (hΩ_compact.measurableSet.diff hS_meas |>.diff
      (Metric.isOpen_ball.measurableSet.diff hS_meas)) fun x hx ↦
        sub_nonneg.mpr (hle_outside x hx.1)
  have h_lt : ∫ x in Ω, g y' x ∂μ < ∫ x in Ω, g y x ∂μ := by
    have hsub_int : ∫ x in Ω, (g y x - g y' x) ∂μ =
        ∫ x in Ω, g y x ∂μ - ∫ x in Ω, g y' x ∂μ :=
      integral_sub (hint_g y) (hint_g y')
    linarith [hΩ_eq, hsplit, hpos_BS, hnn_rest, hsub_int]
  have h_le : ∫ x in Ω, g y x ∂μ ≤ ∫ x in Ω, g y' x ∂μ := hy_min hy'_mem
  linarith

/-- Distinctness of optimal $L^1$ geodesic Voronoi generators: on a compact domain `Ω` with
`1 ≤ d`, `(interior Ω).Nonempty`, `(L, δ)`-admissible control field `C`, and density `ρ > 0` on
`interior Ω`, any global minimizer `y` of the $L^1$ Voronoi energy on `Ω^K` has pairwise distinct
generators `y i ≠ y j`. -/
theorem pairwise_ne_of_isMinOn_l1_energy {d K : ℕ} (hd : 1 ≤ d) [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_pos : ∀ x ∈ interior Ω, 0 < ρ x)
    {y : Fin K → EuclideanSpace ℝ (Fin d)}
    (hy_mem : y ∈ Set.pi Set.univ fun _ : Fin K ↦ Ω)
    (hy_min : IsMinOn
      (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C (w k) x)
          ∂(densityMeasure Ω ρ))
      (Set.pi Set.univ fun _ : Fin K ↦ Ω) y) :
    Pairwise fun i j ↦ y i ≠ y j := by
  intro i j hij heq
  obtain ⟨z, hz_int, hz_ne⟩ := exists_mem_interior_not_mem_range hd hΩ_int y
  refine strict_decrease_of_update_interior hΩ_compact hρ_int hρ_pos
    (fun x w ↦ geodesicDist C w x)
    (fun w ↦ geodesicDist_self (hC.2.2.1 w))
    (fun x w hxw ↦ geodesicDist_pos_of_ne hC hxw.symm)
    (fun w ↦ (lipschitzWith_geodesicDist_right hC w).continuous)
    hy_min hy_mem j hz_int hz_ne ∅ MeasurableSet.empty measure_empty fun x _ ↦ ?_
  refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    have hle := Finset.inf'_le (fun l : Fin K ↦ geodesicDist C (Function.update y k z l) x)
      (Finset.mem_univ i)
    rwa [Function.update_of_ne hij, heq] at hle
  · have hle := Finset.inf'_le (fun l : Fin K ↦ geodesicDist C (Function.update y j z l) x)
      (Finset.mem_univ k)
    rwa [Function.update_of_ne hkj] at hle

/-- Distinctness of optimal $L^2$ geodesic Voronoi generators: on a compact domain `Ω` with
`1 ≤ d`, `(interior Ω).Nonempty`, `(L, δ)`-admissible control field `C`, and density `ρ > 0` on
`interior Ω`, any global minimizer `y` of the $L^2$ Voronoi energy on `Ω^K` has pairwise distinct
generators `y i ≠ y j`. -/
theorem pairwise_ne_of_isMinOn_l2_energy {d K : ℕ} (hd : 1 ≤ d) [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_pos : ∀ x ∈ interior Ω, 0 < ρ x)
    {y : Fin K → EuclideanSpace ℝ (Fin d)}
    (hy_mem : y ∈ Set.pi Set.univ fun _ : Fin K ↦ Ω)
    (hy_min : IsMinOn
      (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (w k) ^ 2)
          ∂(densityMeasure Ω ρ))
      (Set.pi Set.univ fun _ : Fin K ↦ Ω) y) :
    Pairwise fun i j ↦ y i ≠ y j := by
  intro i j hij heq
  obtain ⟨z, hz_int, hz_ne⟩ := exists_mem_interior_not_mem_range hd hΩ_int y
  refine strict_decrease_of_update_interior hΩ_compact hρ_int hρ_pos
    (fun x w ↦ geodesicDist C x w ^ 2)
    (fun w ↦ by rw [geodesicDist_self (hC.2.2.1 w), sq, mul_zero])
    (fun x w hxw ↦ pow_pos (geodesicDist_pos_of_ne hC hxw) 2)
    (fun w ↦ ?_) hy_min hy_mem j hz_int hz_ne ∅ MeasurableSet.empty measure_empty fun x _ ↦ ?_
  · have hlip : LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hC.2.1.le⟩ (fun x ↦ geodesicDist C x w) := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      change |geodesicDist C x₁ w - geodesicDist C x₂ w| ≤ δ⁻¹ * dist x₁ x₂
      rw [abs_sub_le_iff]
      have h1 := geodesicDist_triangle hC x₁ x₂ w
      have h2 := geodesicDist_triangle hC x₂ x₁ w
      have u1 := geodesicDist_le_inv_mul_dist hC x₁ x₂
      have u2 := geodesicDist_le_inv_mul_dist hC x₂ x₁
      rw [dist_comm x₂ x₁] at u2
      exact ⟨by linarith, by linarith⟩
    exact hlip.continuous.pow 2
  · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj
      have hle := Finset.inf'_le (fun l : Fin K ↦ geodesicDist C x (Function.update y k z l) ^ 2)
        (Finset.mem_univ i)
      rwa [Function.update_of_ne hij, heq] at hle
    · have hle := Finset.inf'_le (fun l : Fin K ↦ geodesicDist C x (Function.update y j z l) ^ 2)
        (Finset.mem_univ k)
      rwa [Function.update_of_ne hkj] at hle

private lemma pos_measureReal_cell_of_isMinOn_euclidean_l2 {d K : ℕ} (hd : 1 ≤ d) [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_pos : ∀ x ∈ interior Ω, 0 < ρ x)
    {y : Fin K → EuclideanSpace ℝ (Fin d)}
    (hy_mem : y ∈ Set.pi Set.univ fun _ : Fin K ↦ Ω)
    (hy_min : IsMinOn
      (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Ω,
          Finset.univ.inf' Finset.univ_nonempty
            (fun k : Fin K ↦ geodesicDist euclideanControlField x (w k) ^ 2)
            ∂(densityMeasure Ω ρ))
      (Set.pi Set.univ fun _ : Fin K ↦ Ω) y)
    (j : Fin K) :
    0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω y j) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  have hsym := (isAdmissible_euclideanControlField (d := d)).2
  by_contra hnot
  have hreal0 : (densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω y j) = 0 :=
    le_antisymm (not_lt.mp hnot) ENNReal.toReal_nonneg
  have hV0 : (densityMeasure Ω ρ) (geodesicVoronoiCell euclideanControlField Ω y j) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
  have hR0 : (densityMeasure Ω ρ) (geodesicVoronoiPartition euclideanControlField Ω y j) = 0 :=
    measure_mono_null (geodesicVoronoiPartition_subset_cell euclideanControlField Ω y j) hV0
  obtain ⟨z, hz_int, hz_ne⟩ := exists_mem_interior_not_mem_range hd hΩ_int y
  refine strict_decrease_of_update_interior hΩ_compact hρ_int hρ_pos
    (fun x w ↦ geodesicDist euclideanControlField x w ^ 2)
    (fun w ↦ by rw [geodesicDist_self (hadm.2.2.1 w), sq, mul_zero])
    (fun x w hxw ↦ pow_pos (geodesicDist_pos_of_ne hadm hxw) 2)
    (fun w ↦ by
      have heq : (fun x ↦ geodesicDist euclideanControlField x w ^ 2) = fun x ↦ dist x w ^ 2 := by
        ext x; rw [(geodesicDist_euclidean x w).1]
      rw [heq]; exact (continuous_id.dist continuous_const).pow 2)
    hy_min hy_mem j hz_int hz_ne (geodesicVoronoiPartition euclideanControlField Ω y j)
    (geodesicVoronoiPartition_measurableSet hadm hΩ_compact.measurableSet y j) hR0 fun x hx ↦ ?_
  have hx_iUnion : x ∈ ⋃ k : Fin K, geodesicVoronoiPartition euclideanControlField Ω y k := by
    rw [geodesicVoronoiPartition_iUnion]; exact hx.1
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx_iUnion
  have hij : i ≠ j := fun h ↦ hx.2 (h ▸ hi)
  have hle1 : Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin K ↦ geodesicDist euclideanControlField x (Function.update y j z k) ^ 2) ≤
      geodesicDist euclideanControlField x (y i) ^ 2 := by
    have hle := Finset.inf'_le
      (fun k : Fin K ↦ geodesicDist euclideanControlField x (Function.update y j z k) ^ 2)
      (Finset.mem_univ i)
    rwa [Function.update_of_ne hij] at hle
  have hmin_i : geodesicDist euclideanControlField x (y i) ^ 2 =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin K ↦ geodesicDist euclideanControlField x (y k) ^ 2) := by
    have hmem := (mem_geodesicVoronoiPartition_iff _ _ _ _ _).mp hi |>.2
    have hin := ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
      (fun u g ↦ geodesicDist euclideanControlField g u) y x
    rw [hmem] at hin
    refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ i))
    refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
    rw [geodesicDist_comm hsym x (y i), geodesicDist_comm hsym x (y k)]
    exact pow_le_pow_left₀ (geodesicDist_nonneg _ _ _) (hin k) 2
  linarith

/-- Unconditional existence of a Euclidean $L^1$ GCVT and coupled Hamilton–Jacobi solution
(Theorem 2.3 part 1 in the Euclidean case): no boundary-tie assumption is required because
minimizing generators are pairwise distinct (`pairwise_ne_of_isMinOn_l1_energy`) and Euclidean
Voronoi ties have measure zero (`euclidean_voronoi_tie_null`). -/
theorem exists_euclidean_l1_gcvt_and_hj {d K : ℕ} (hd : 1 ≤ d) [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_pos : ∀ x ∈ interior Ω, 0 < ρ x) :
    ∃ y : Fin K → EuclideanSpace ℝ (Fin d),
      (∀ k : Fin K, y k ∈ Ω) ∧
      (Pairwise fun i j ↦ y i ≠ y j) ∧
      IsGCVT euclideanControlField Ω ρ y ∧
      IsGCVTHJSolution euclideanControlField Ω ρ
        (fun k x ↦ geodesicDist euclideanControlField (y k) x) y
        (geodesicVoronoiCell euclideanControlField Ω y) := by
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  have ⟨x₀, hx₀⟩ := hΩ_int
  obtain ⟨y, hyΩ, hy_min, hpart_cent⟩ :=
    exists_gcvt_and_hj_solution (K := K) hadm hΩ_compact ⟨x₀, interior_subset hx₀⟩ hρ_int
  have hy_inj : Pairwise fun i j ↦ y i ≠ y j :=
    pairwise_ne_of_isMinOn_l1_energy hd hadm hΩ_compact hΩ_int hρ_int hρ_pos
      (fun k _ ↦ hyΩ k) fun w hw ↦ hy_min w fun k ↦ hw k (Set.mem_univ k)
  have hnull : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell euclideanControlField Ω y k \
        geodesicVoronoiPartition euclideanControlField Ω y k) = 0 :=
    fun k ↦ euclidean_voronoi_tie_null Ω ρ y hy_inj k
  obtain ⟨hgcvt, hhj⟩ := gcvt_and_hj_of_null_ties_at hadm hΩ_compact hyΩ hpart_cent hnull
  exact ⟨y, hyΩ, hy_inj, hgcvt, hhj⟩

/-- Unconditional existence of a Euclidean $L^2$ GCVT, coupled $L^2$ Hamilton–Jacobi solution,
and (when `Ω` is convex) Section 1 `\eqref{HJ}` center-of-mass system (Theorem 2.3 part 1). -/
theorem exists_euclidean_l2_gcvt_and_hj {d K : ℕ} (hd : 1 ≤ d) [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_pos : ∀ x ∈ interior Ω, 0 < ρ x) :
    ∃ y : Fin K → EuclideanSpace ℝ (Fin d),
      (∀ k : Fin K, y k ∈ Ω) ∧
      (Pairwise fun i j ↦ y i ≠ y j) ∧
      (∀ k : Fin K, 0 < (densityMeasure Ω ρ).real
        (geodesicVoronoiCell euclideanControlField Ω y k)) ∧
      IsL2GCVT euclideanControlField Ω ρ y ∧
      IsL2GCVTHJSolution euclideanControlField Ω ρ
        (fun k x ↦ geodesicDist euclideanControlField (y k) x) y
        (geodesicVoronoiCell euclideanControlField Ω y) ∧
      (Convex ℝ Ω →
        let S := geodesicVoronoiCell euclideanControlField Ω y
        ∀ k : Fin K,
          IsEikonalValueSol euclideanControlField (y k) 0
            (fun x ↦ geodesicDist euclideanControlField (y k) x) ∧
          S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet
            (fun x j ↦ geodesicDist euclideanControlField (y j) x) id k ∧
          y k = ((densityMeasure Ω ρ).real (S k))⁻¹ •
            ∫ x in S k, x ∂(densityMeasure Ω ρ)) := by
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  have hsym := (isAdmissible_euclideanControlField (d := d)).2
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  have ⟨x₀, hx₀⟩ := hΩ_int
  obtain ⟨y, hyΩ, hy_min, hpart_cent⟩ :=
    exists_l2_gcvt_and_hj_solution (K := K) hadm hsym hΩ_compact ⟨x₀, interior_subset hx₀⟩ hρ_int
  have hy_min' : IsMinOn
      (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Ω,
          Finset.univ.inf' Finset.univ_nonempty
            (fun k : Fin K ↦ geodesicDist euclideanControlField x (w k) ^ 2)
            ∂(densityMeasure Ω ρ))
      (Set.pi Set.univ fun _ : Fin K ↦ Ω) y :=
    fun w hw ↦ hy_min w fun k ↦ hw k (Set.mem_univ k)
  have hy_inj : Pairwise fun i j ↦ y i ≠ y j :=
    pairwise_ne_of_isMinOn_l2_energy hd hadm hΩ_compact hΩ_int hρ_int hρ_pos
      (fun k _ ↦ hyΩ k) hy_min'
  have hM_pos : ∀ k : Fin K,
      0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω y k) :=
    pos_measureReal_cell_of_isMinOn_euclidean_l2 hd hΩ_compact hΩ_int hρ_int hρ_pos
      (fun k _ ↦ hyΩ k) hy_min'
  have hnull : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicVoronoiCell euclideanControlField Ω y k \
        geodesicVoronoiPartition euclideanControlField Ω y k) = 0 :=
    fun k ↦ euclidean_voronoi_tie_null Ω ρ y hy_inj k
  obtain ⟨hl2, hl2_hj⟩ := l2_gcvt_and_hj_of_null_ties_at hadm hΩ_compact hyΩ hpart_cent hnull
  refine ⟨y, hyΩ, hy_inj, hM_pos, hl2, hl2_hj, fun hΩ_conv ↦ ?_⟩
  have hV_meas : ∀ k : Fin K,
      MeasurableSet (geodesicVoronoiCell euclideanControlField Ω y k) :=
    fun k ↦ geodesicVoronoiCell_measurableSet hadm hΩ_compact.measurableSet y k
  have hid_int : ∀ k : Fin K,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x)
        (geodesicVoronoiCell euclideanControlField Ω y k) (densityMeasure Ω ρ) :=
    fun k ↦ (integrableOn_of_continuousOn_isCompact hΩ_compact
      continuous_id.continuousOn).mono_set Set.inter_subset_left
  have hsq_int : ∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun x ↦ ‖z - x‖ ^ 2)
        (geodesicVoronoiCell euclideanControlField Ω y k) (densityMeasure Ω ρ) :=
    fun k z ↦ (integrableOn_of_continuousOn_isCompact hΩ_compact
      ((continuous_const.sub continuous_id).norm.pow 2).continuousOn).mono_set
      Set.inter_subset_left
  exact (euclidean_hj_system_iff_l2_gcvt hΩ_conv hV_meas hM_pos hid_int hsq_int hyΩ).mpr
    ⟨hl2, hl2_hj⟩

end DistinctnessAndEuclideanExistence

section CriticalPointsAndLocalMinima

private lemma sum_partition_inf_l2_energy_eq {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ) (hsym : IsCentrallySymmetricControl C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y j) ^ 2 ∂μ) =
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C x (y j) ^ 2)
        ∂μ := by
  have hcont : Continuous
      (fun x ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin K ↦ geodesicDist C x (y j) ^ 2)) :=
    continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
      (fun j x ↦ geodesicDist C x (y j) ^ 2) fun j _ ↦
        ((lipschitzWith_geodesicDist_right hC (y j)).continuous.congr
          (fun x ↦ by rw [geodesicDist_comm hsym])).pow 2
  have hint : IntegrableOn
      (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ geodesicDist C x (y j) ^ 2))
      Ω μ := integrableOn_of_continuousOn_isCompact hΩ_compact hcont.continuousOn
  have h1 := MeasureTheory.integral_iUnion
    (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y)
    (geodesicVoronoiPartition_pairwiseDisjoint C Ω y)
    (by rw [geodesicVoronoiPartition_iUnion]; exact hint)
  rw [geodesicVoronoiPartition_iUnion, tsum_fintype] at h1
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

private lemma isMinOn_of_convexOn_isLocalMinOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS_conv : Convex ℝ S) {f : E → ℝ} (hf_conv : ConvexOn ℝ S f)
    {y : E} (hyS : y ∈ S) (hloc : IsLocalMinOn f S y) :
    ∀ z ∈ S, f y ≤ f z := by
  intro z hzS
  by_contra hlt
  have hlt' : f z < f y := lt_of_not_ge hlt
  let γ : ℝ → E := fun t ↦ (1 - t) • y + t • z
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 y) := by
    have h0 : γ 0 = y := by simp [γ]
    simpa [h0] using hcont.continuousAt.tendsto (x := (0 : ℝ))
  have hev_loc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S → f y ≤ f (γ t) := by
    have h1 : ∀ᶠ w in 𝓝 y, w ∈ S → f y ≤ f w := by
      rw [IsLocalMinOn, IsMinFilter, nhdsWithin] at hloc
      exact eventually_inf_principal.mp hloc
    exact htend.eventually h1
  have hev_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hev_both : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧ (γ t ∈ S → f y ≤ f (γ t)) :=
    hev_Ioo.and (hev_loc.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, ht_Ioo, ht_loc⟩ := hev_both.exists
  have ht_pos : 0 < t := ht_Ioo.1
  have ht_lt1 : t < 1 := ht_Ioo.2
  have hmem : γ t ∈ S := hS_conv hyS hzS (sub_nonneg.mpr ht_lt1.le) ht_pos.le (by ring)
  have hconv_le : f (γ t) ≤ (1 - t) * f y + t * f z :=
    hf_conv.2 hyS hzS (sub_nonneg.mpr ht_lt1.le) ht_pos.le (by ring)
  have hstrict : (1 - t) * f y + t * f z < f y := by nlinarith
  linarith [ht_loc hmem]

/-- Local minima of the $L^2$ geodesic $K$-means energy (`\eqref{eq:intro_equiv_CVT}`): if `y` is a
local minimum of `w ↦ ∫_{Ω} min_k d_C(x, w_k)^2 dπ(x)` on `(ℝ^d)^K` with `∀ k, y k ∈ Ω`, null
Voronoi boundary ties at `y`, and convex single-cell objectives `z ↦ ∫_{V(y_k)} d_C(x, z)^2 dπ`,
then `y` is an `IsL2GCVT` and solves `IsL2GCVTHJSolution`. -/
theorem l2_gcvt_of_isLocalMin_inf_energy {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (hsym : IsCentrallySymmetricControl C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    {y : Fin K → EuclideanSpace ℝ (Fin d)} (hyΩ : ∀ k : Fin K, y k ∈ Ω)
    (hnull : ∀ k : Fin K,
      (densityMeasure Ω ρ)
        (geodesicVoronoiCell C Ω y k \ geodesicVoronoiPartition C Ω y k) = 0)
    (hloc : IsLocalMin
      (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Ω,
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (w k) ^ 2)
            ∂(densityMeasure Ω ρ)) y)
    (hconv : ∀ k : Fin K, ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ x in geodesicVoronoiCell C Ω y k,
        geodesicDist C x z ^ 2 ∂(densityMeasure Ω ρ))) :
    IsL2GCVT C Ω ρ y ∧
      IsL2GCVTHJSolution C Ω ρ
        (fun k x ↦ geodesicDist C (y k) x) y (geodesicVoronoiCell C Ω y) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  let Φ : (Fin K → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ geodesicDist C x (w k) ^ 2) ∂μ
  refine l2_gcvt_and_hj_of_null_ties_at hC hΩ_compact hyΩ (fun k z _ ↦ ?_) hnull
  have hcell_loc : IsLocalMin
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C x w ^ 2 ∂μ) (y k) := by
    have hcont_upd : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ Function.update y k w) :=
      continuous_pi fun j ↦ by
        by_cases hjk : j = k
        · subst hjk
          change Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ Function.update y j w j)
          simp_rw [Function.update_self]
          exact continuous_id
        · simp [Function.update_of_ne hjk, continuous_const]
    have htend : Tendsto (fun w ↦ Function.update y k w) (𝓝 (y k)) (𝓝 y) := by
      have h0 : Function.update y k (y k) = y := Function.update_eq_self k y
      simpa [h0] using hcont_upd.continuousAt.tendsto (x := y k)
    have hev : ∀ᶠ w in 𝓝 (y k), Φ y ≤ Φ (Function.update y k w) := htend.eventually hloc
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hev] with w hw
    let y' := Function.update y k w
    have hcont_w : ∀ j : Fin K, Continuous (fun x ↦ geodesicDist C x (y' j) ^ 2) := fun j ↦
      ((lipschitzWith_geodesicDist_right hC (y' j)).continuous.congr
        (fun x ↦ geodesicDist_comm hsym _ _)).pow 2
    have hint_inf : IntegrableOn
        (fun x ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin K ↦ geodesicDist C x (y' j) ^ 2)) Ω μ :=
      integrableOn_of_continuousOn_isCompact hΩ_compact
        (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
          (fun j x ↦ geodesicDist C x (y' j) ^ 2) fun j _ ↦ hcont_w j).continuousOn
    have h1 := MeasureTheory.integral_iUnion
      (geodesicVoronoiPartition_measurableSet hC hΩ_compact.measurableSet y)
      (geodesicVoronoiPartition_pairwiseDisjoint C Ω y)
      (by rw [geodesicVoronoiPartition_iUnion]; exact hint_inf)
    rw [geodesicVoronoiPartition_iUnion, tsum_fintype] at h1
    have hdecomp_y : Φ y =
        ∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y j) ^ 2 ∂μ :=
      (sum_partition_inf_l2_energy_eq hC hsym hΩ_compact y).symm
    have hdecomp_y' : Φ y' ≤
        ∑ j : Fin K, ∫ x in geodesicVoronoiPartition C Ω y j, geodesicDist C x (y' j) ^ 2 ∂μ := by
      change ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin K ↦ geodesicDist C x (y' j) ^ 2) ∂μ ≤ _
      rw [h1]
      refine Finset.sum_le_sum fun j _ ↦ setIntegral_mono_on
        (hint_inf.mono_set
          ((geodesicVoronoiPartition_subset_cell C Ω y j).trans Set.inter_subset_left))
        ((integrableOn_of_continuousOn_isCompact hΩ_compact
          (hcont_w j).continuousOn).mono_set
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
    have hwk : y' k = w := by simp [y']
    rw [hwk] at hsum_le
    have hpart_le :
        ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C x (y k) ^ 2 ∂μ ≤
        ∫ x in geodesicVoronoiPartition C Ω y k, geodesicDist C x w ^ 2 ∂μ := by linarith
    rw [← setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
      (hnull k) (fun x ↦ geodesicDist C x (y k) ^ 2),
      ← setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
      (hnull k) (fun x ↦ geodesicDist C x w ^ 2)] at hpart_le
    exact hpart_le
  have hglobal : ∀ w,
      ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C x (y k) ^ 2 ∂μ ≤
      ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C x w ^ 2 ∂μ :=
    fun w ↦ isMinOn_of_convexOn_isLocalMinOn convex_univ (hconv k) (Set.mem_univ (y k))
      (hcell_loc.isLocalMinOn Set.univ) w (Set.mem_univ w)
  rw [← setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
    (hnull k) (fun x ↦ geodesicDist C x (y k) ^ 2),
    ← setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell C Ω y k)
    (hnull k) (fun x ↦ geodesicDist C x z ^ 2)]
  exact hglobal z

/-- Fréchet differentiability of the Euclidean $K$-means functional
`Φ₂(w) = ∫_{Ω} min_k dist x (w k)^2 dπ(x)` at any pairwise distinct configuration `y`, with
partial derivatives `2 * (π.real (V_k(y)) • y_k - ∫_{V_k(y)} x dπ)`. -/
theorem hasFDerivAt_euclidean_kMeansEnergy {d K : ℕ} [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (hy_inj : Pairwise fun i j ↦ y i ≠ y j) :
    let μ := densityMeasure Ω ρ
    let V := geodesicVoronoiCell euclideanControlField Ω y
    HasFDerivAt
      (fun w : Fin K → EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ dist x (w k) ^ 2) ∂μ)
      (∑ k : Fin K,
        ((2 : ℝ) • innerSL ℝ (μ.real (V k) • y k - ∫ x in V k, x ∂μ)).comp
          (ContinuousLinearMap.proj k))
      y := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  let μ := densityMeasure Ω ρ
  let V := geodesicVoronoiCell euclideanControlField Ω y
  let R := geodesicVoronoiPartition euclideanControlField Ω y
  let Φ₂ : (Fin K → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ dist x (w k) ^ 2) ∂μ
  let D : (Fin K → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    ∑ k : Fin K,
      ((2 : ℝ) • innerSL ℝ (μ.real (V k) • y k - ∫ x in V k, x ∂μ)).comp
        (ContinuousLinearMap.proj k)
  have hnull : ∀ k : Fin K, μ (V k \ R k) = 0 :=
    fun k ↦ euclidean_voronoi_tie_null Ω ρ y hy_inj k
  let assign : (Fin K → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → Fin K :=
    ProbabilityTheory.genVoronoiAssign (fun u g ↦ geodesicDist euclideanControlField g u)
  have hD_eval : ∀ h : Fin K → EuclideanSpace ℝ (Fin d),
      D h = ∑ k : Fin K, ∫ x in R k, 2 * ⟪y k - x, h k⟫ ∂μ := fun h ↦ by
    simp only [D, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.proj_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hV_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) (V k) μ :=
      (integrableOn_of_continuousOn_isCompact hΩ_compact continuous_id.continuousOn).mono_set
        Set.inter_subset_left
    have hV_fin : μ (V k) ≠ ⊤ := measure_ne_top μ _
    have hsub_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ y k - x) (V k) μ :=
      (integrableOn_const (hs := hV_fin)).sub hV_int
    have hcomm : ∫ x in V k, 2 * ⟪y k - x, h k⟫ ∂μ =
        2 * ⟪μ.real (V k) • y k - ∫ x in V k, x ∂μ, h k⟫ := by
      rw [MeasureTheory.integral_const_mul]
      have hcomm1 : ∫ x in V k, ⟪y k - x, h k⟫ ∂μ =
          ⟪∫ x in V k, (y k - x) ∂μ, h k⟫ := by
        have := (innerSL ℝ (h k)).integral_comp_comm hsub_int
        simpa only [innerSL_apply_apply, real_inner_comm (h k)] using this
      rw [hcomm1, integral_sub (integrableOn_const (hs := hV_fin)) hV_int,
        MeasureTheory.setIntegral_const]
    rw [← setIntegral_eq_of_subset_ae_eq (geodesicVoronoiPartition_subset_cell _ _ _ k)
      (hnull k) (fun x ↦ 2 * ⟪y k - x, h k⟫), hcomm]
  obtain ⟨R_Ω, hRΩ_pos, hRΩ_bdd⟩ := hΩ_compact.isBounded.exists_pos_norm_le
  let R_y : ℝ := ∑ k : Fin K, ‖y k‖
  have hRy_nonneg : 0 ≤ R_y := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hRy_bd : ∀ k : Fin K, ‖y k‖ ≤ R_y :=
    fun k ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg (y j)) (Finset.mem_univ k)
  let C₀ : ℝ := 4 * (R_y + R_Ω)
  have hC₀_pos : 0 < C₀ := by positivity
  let S : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun r ↦
    Ω ∩ ⋃ k : Fin K, ⋃ m ∈ Finset.univ.erase k,
      {x : EuclideanSpace ℝ (Fin d) | |2 * ⟪x, y m - y k⟫ - (‖y m‖ ^ 2 - ‖y k‖ ^ 2)| ≤ r}
  have hS_meas : ∀ r, MeasurableSet (S r) := fun r ↦
    hΩ_compact.measurableSet.inter (MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        (isClosed_le ((continuous_const.mul (continuous_id.inner continuous_const)).sub
          continuous_const).abs continuous_const).measurableSet)
  have hS_null : μ (⋂ n : ℕ, S (1 / ((n : ℝ) + 1))) = 0 := by
    have hsub : (⋂ n : ℕ, S (1 / ((n : ℝ) + 1))) ⊆
        ⋃ k : Fin K, ⋃ m ∈ Finset.univ.erase k,
          {x : EuclideanSpace ℝ (Fin d) | 2 * ⟪x, y m - y k⟫ = ‖y m‖ ^ 2 - ‖y k‖ ^ 2} := by
      intro x hx
      have hx0 := Set.mem_iInter.mp hx 0
      rw [Set.mem_inter_iff, Set.mem_iUnion] at hx0
      obtain ⟨_, k, hk⟩ := hx0
      rw [Set.mem_iUnion] at hk
      obtain ⟨m, hm⟩ := hk
      rw [Set.mem_iUnion] at hm
      obtain ⟨hm_ne, _⟩ := hm
      have hex : ∃ k : Fin K, ∃ m ∈ Finset.univ.erase k,
          ∀ n : ℕ, |2 * ⟪x, y m - y k⟫ - (‖y m‖ ^ 2 - ‖y k‖ ^ 2)| ≤ 1 / ((n : ℝ) + 1) := by
        by_contra hnone
        push Not at hnone
        let T := Finset.univ.sigma fun k : Fin K ↦ Finset.univ.erase k
        have hnone' : ∀ p ∈ T, ∃ n : ℕ,
            1 / ((n : ℝ) + 1) < |2 * ⟪x, y p.2 - y p.1⟫ - (‖y p.2‖ ^ 2 - ‖y p.1‖ ^ 2)| :=
          fun p hp ↦ hnone p.1 p.2 (Finset.mem_sigma.mp hp).2
        choose N hN using hnone'
        let nmax : ℕ := T.attach.sup fun p ↦ N p.1 p.2
        have hxn := Set.mem_iInter.mp hx nmax
        rw [Set.mem_inter_iff, Set.mem_iUnion] at hxn
        obtain ⟨_, k', hk'⟩ := hxn
        rw [Set.mem_iUnion] at hk'
        obtain ⟨m', hm'⟩ := hk'
        rw [Set.mem_iUnion] at hm'
        obtain ⟨hm'_ne, hm'_le⟩ := hm'
        have hp_mem : (⟨k', m'⟩ : Σ _ : Fin K, Fin K) ∈ T :=
          Finset.mem_sigma.mpr ⟨Finset.mem_univ k', hm'_ne⟩
        have hN_le : N ⟨k', m'⟩ hp_mem ≤ nmax :=
          Finset.le_sup (f := fun p : {p // p ∈ T} ↦ N p.1 p.2)
            (Finset.mem_attach T ⟨⟨k', m'⟩, hp_mem⟩)
        have hdiv_le : (1 : ℝ) / ((nmax : ℝ) + 1) ≤ 1 / ((N ⟨k', m'⟩ hp_mem : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN_le)
        exact absurd (lt_of_lt_of_le (hN ⟨k', m'⟩ hp_mem) (hm'_le.trans hdiv_le)) (lt_irrefl _)
      obtain ⟨k₀, m₀, hm₀, hle_all⟩ := hex
      refine Set.mem_iUnion.mpr ⟨k₀, Set.mem_biUnion hm₀ ?_⟩
      have h0 : |2 * ⟪x, y m₀ - y k₀⟫ - (‖y m₀‖ ^ 2 - ‖y k₀‖ ^ 2)| = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact (hle_all n).trans (by linarith)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    have hvol : volume (⋃ k : Fin K, ⋃ m ∈ Finset.univ.erase k,
        {x : EuclideanSpace ℝ (Fin d) | 2 * ⟪x, y m - y k⟫ = ‖y m‖ ^ 2 - ‖y k‖ ^ 2}) = 0 :=
      measure_iUnion_null fun k ↦ (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
        fun m hm ↦ volume_bisector_eq_zero (hy_inj (Finset.mem_erase.mp hm).1.symm)
    have hvol_res : (volume.restrict Ω) (⋂ n : ℕ, S (1 / ((n : ℝ) + 1))) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (measure_mono_null hsub hvol).le)
    dsimp only [μ]
    rw [densityMeasure_def]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _ hvol_res
  have hS_tendsto : Tendsto (fun r : ℝ ↦ μ.real (S r)) (𝓝[≥] 0) (𝓝 0) := by
    have hseq : Tendsto (fun n : ℕ ↦ μ.real (S (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have hm : Antitone (fun n : ℕ ↦ S (1 / ((n : ℝ) + 1))) := fun a b hab ↦ by
        refine Set.inter_subset_inter_right _ (Set.iUnion_mono fun k ↦ Set.iUnion₂_mono
          fun m _ x hx ↦ ?_)
        have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ (1 : ℝ) / ((a : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
        exact le_trans hx hle
      have hten := MeasureTheory.tendsto_measure_iInter_atTop
        (fun n ↦ (hS_meas _).nullMeasurableSet) hm ⟨0, measure_ne_top μ _⟩
      rw [hS_null] at hten
      have hten_real := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hten
      simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real] using hten_real
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hseq) ε hε)
    rw [eventually_nhdsWithin_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨1 / ((N : ℝ) + 1), by positivity, fun r hr hr0 ↦ ?_⟩
    have hr_le : μ.real (S r) ≤ μ.real (S (1 / ((N : ℝ) + 1))) := by
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)
      exact Set.inter_subset_inter_right _ (Set.iUnion_mono fun k ↦ Set.iUnion₂_mono fun m _ x hx ↦
        hx.trans (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0] at hr; exact hr.le))
    have hN' : μ.real (S (1 / ((N : ℝ) + 1))) < ε := by
      have hN_N := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN_N
      exact hN_N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hr_le.trans_lt hN'
  have hbound : ∀ h : Fin K → EuclideanSpace ℝ (Fin d),
      ‖Φ₂ (y + h) - Φ₂ y - D h‖ ≤ max (C₀ * μ.real (S (C₀ * ‖h‖))) (μ.real Ω * ‖h‖) * ‖h‖ := by
    intro h
    let g : (Fin K → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ := fun w x ↦
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ dist x (w k) ^ 2)
    have hg_cont : ∀ w, Continuous (g w) := fun w ↦
      continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
        (fun k x ↦ dist x (w k) ^ 2) fun k _ ↦ (continuous_id.dist continuous_const).pow 2
    have hg_int : ∀ w, IntegrableOn (g w) Ω μ := fun w ↦
      integrableOn_of_continuousOn_isCompact hΩ_compact (hg_cont w).continuousOn
    have hD_int : IntegrableOn (fun x ↦ 2 * ⟪y (assign y x) - x, h (assign y x)⟫) Ω μ := by
      have hpiece : ∀ k : Fin K, IntegrableOn (fun x ↦ 2 * ⟪y k - x, h k⟫) (R k) μ := fun k ↦
        (integrableOn_of_continuousOn_isCompact hΩ_compact
          (continuous_const.mul ((continuous_const.sub continuous_id).inner
            continuous_const)).continuousOn).mono_set
          ((geodesicVoronoiPartition_subset_cell _ _ _ k).trans Set.inter_subset_left)
      have hmeas_R := geodesicVoronoiPartition_measurableSet hadm hΩ_compact.measurableSet y
      have hpiece_eq : ∀ k : Fin K, IntegrableOn
          (fun x ↦ 2 * ⟪y (assign y x) - x, h (assign y x)⟫) (R k) μ := fun k ↦
        (hpiece k).congr_fun (fun x hx ↦ by
          dsimp only [assign]
          rw [(mem_geodesicVoronoiPartition_iff _ _ _ _ _).mp hx |>.2]) (hmeas_R k)
      have hunion := (integrableOn_finset_iUnion (f :=
        fun x ↦ 2 * ⟪y (assign y x) - x, h (assign y x)⟫)
        (μ := μ) (s := Finset.univ) (t := R)).mpr fun k _ ↦ hpiece_eq k
      have hU_eq : (⋃ k ∈ (Finset.univ : Finset (Fin K)), R k) = Ω := by
        simpa using geodesicVoronoiPartition_iUnion euclideanControlField Ω y
      rwa [hU_eq] at hunion
    have hD_eq_int : D h = ∫ x in Ω, 2 * ⟪y (assign y x) - x, h (assign y x)⟫ ∂μ := by
      rw [hD_eval]
      have h1 := MeasureTheory.integral_iUnion
        (geodesicVoronoiPartition_measurableSet hadm hΩ_compact.measurableSet y)
        (geodesicVoronoiPartition_pairwiseDisjoint euclideanControlField Ω y)
        (by rw [geodesicVoronoiPartition_iUnion]; exact hD_int)
      rw [geodesicVoronoiPartition_iUnion, tsum_fintype] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun
        (geodesicVoronoiPartition_measurableSet hadm hΩ_compact.measurableSet y k) fun x hx ↦ ?_
      dsimp only [assign]
      rw [(mem_geodesicVoronoiPartition_iff _ _ _ _ _).mp hx |>.2]
    have hdiff_eq : Φ₂ (y + h) - Φ₂ y - D h =
        ∫ x in Ω, (g (y + h) x - g y x - 2 * ⟪y (assign y x) - x, h (assign y x)⟫) ∂μ := by
      dsimp only [Φ₂]
      have h12 : (∫ x in Ω, g (y + h) x ∂μ) - ∫ x in Ω, g y x ∂μ =
          ∫ x in Ω, (g (y + h) x - g y x) ∂μ := (integral_sub (hg_int (y + h)) (hg_int y)).symm
      have h123 : (∫ x in Ω, (g (y + h) x - g y x) ∂μ) -
          ∫ x in Ω, 2 * ⟪y (assign y x) - x, h (assign y x)⟫ ∂μ =
          ∫ x in Ω, (g (y + h) x - g y x - 2 * ⟪y (assign y x) - x, h (assign y x)⟫) ∂μ :=
        (integral_sub ((hg_int (y + h)).sub (hg_int y)) hD_int).symm
      rw [hD_eq_int]
      exact (congrArg (· - _) h12).trans h123
    have hpt_upper : ∀ x ∈ Ω,
        g (y + h) x - g y x - 2 * ⟪y (assign y x) - x, h (assign y x)⟫ ≤ ‖h‖ ^ 2 := fun x _ ↦ by
      let k := assign y x
      have hk_min : g y x = dist x (y k) ^ 2 := by
        have hin := ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
          (fun u g' ↦ geodesicDist euclideanControlField g' u) y x
        refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ k))
          (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_)
        have hle : geodesicDist euclideanControlField (y k) x ≤
            geodesicDist euclideanControlField (y j) x := hin j
        rw [(geodesicDist_euclidean (y k) x).1, (geodesicDist_euclidean (y j) x).1,
          dist_comm (y k) x, dist_comm (y j) x] at hle
        exact pow_le_pow_left₀ dist_nonneg hle 2
      have hk_le : g (y + h) x ≤ dist x (y k + h k) ^ 2 :=
        Finset.inf'_le (fun l : Fin K ↦ dist x (y l + h l) ^ 2) (Finset.mem_univ k)
      have hsq_exp : dist x (y k + h k) ^ 2 =
          dist x (y k) ^ 2 + 2 * ⟪y k - x, h k⟫ + ‖h k‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm,
          show x - (y k + h k) = (x - y k) - h k from by module, norm_sub_sq_real,
          show ⟪x - y k, h k⟫ = -⟪y k - x, h k⟫ from by
            rw [show y k - x = -(x - y k) from by module, inner_neg_left, neg_neg]]
        ring
      have hhk : ‖h k‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm h k) 2
      linarith
    have hpt_lower : ∀ x ∈ Ω,
        (by classical exact if x ∈ S (C₀ * ‖h‖) then -(C₀ * ‖h‖) else 0) ≤
          g (y + h) x - g y x - 2 * ⟪y (assign y x) - x, h (assign y x)⟫ := fun x hxΩ ↦ by
      classical
      let k := assign y x
      let m := assign (y + h) x
      have hk_min : ∀ j : Fin K, dist x (y k) ≤ dist x (y j) := fun j ↦ by
        have h1 : geodesicDist euclideanControlField (y k) x ≤
            geodesicDist euclideanControlField (y j) x :=
          ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
            (fun u g' ↦ geodesicDist euclideanControlField g' u) y x j
        rwa [(geodesicDist_euclidean (y k) x).1, (geodesicDist_euclidean (y j) x).1,
          dist_comm (y k) x, dist_comm (y j) x] at h1
      have hm_min : ∀ j : Fin K, dist x (y m + h m) ≤ dist x (y j + h j) := fun j ↦ by
        have h1 : geodesicDist euclideanControlField (y m + h m) x ≤
            geodesicDist euclideanControlField (y j + h j) x :=
          ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
            (fun u g' ↦ geodesicDist euclideanControlField g' u) (y + h) x j
        rwa [(geodesicDist_euclidean (y m + h m) x).1, (geodesicDist_euclidean (y j + h j) x).1,
          dist_comm (y m + h m) x, dist_comm (y j + h j) x] at h1
      have hgy_eq : g y x = dist x (y k) ^ 2 :=
        le_antisymm (Finset.inf'_le _ (Finset.mem_univ k))
          (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
            pow_le_pow_left₀ dist_nonneg (hk_min j) 2)
      have hgyh_eq : g (y + h) x = dist x (y m + h m) ^ 2 :=
        le_antisymm (Finset.inf'_le _ (Finset.mem_univ m))
          (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
            pow_le_pow_left₀ dist_nonneg (hm_min j) 2)
      have hsq_m : dist x (y m + h m) ^ 2 =
          dist x (y m) ^ 2 + 2 * ⟪y m - x, h m⟫ + ‖h m‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm,
          show x - (y m + h m) = (x - y m) - h m from by module, norm_sub_sq_real,
          show ⟪x - y m, h m⟫ = -⟪y m - x, h m⟫ from by
            rw [show y m - x = -(x - y m) from by module, inner_neg_left, neg_neg]]
        ring
      have hk_le_m : dist x (y k) ^ 2 ≤ dist x (y m) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg (hk_min m) 2
      have hlow_gen : 2 * ⟪y m - x, h m⟫ - 2 * ⟪y k - x, h k⟫ ≤
          g (y + h) x - g y x - 2 * ⟪y k - x, h k⟫ := by
        have h0 : 0 ≤ ‖h m‖ ^ 2 := sq_nonneg _
        linarith
      by_cases hmk : m = k
      · rw [hmk, sub_self] at hlow_gen
        by_cases hxS : x ∈ S (C₀ * ‖h‖) <;> simp only [hxS, ↓reduceIte]
        · exact (neg_nonpos.mpr (mul_nonneg hC₀_pos.le (norm_nonneg _))).trans hlow_gen
        · exact hlow_gen
      · have hx_in_S : x ∈ S (C₀ * ‖h‖) := by
          refine ⟨hxΩ, Set.mem_iUnion.mpr ⟨k, Set.mem_biUnion
            (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩) ?_⟩⟩
          have htri1 : dist x (y m) ≤ dist x (y m + h m) + ‖h m‖ := by
            rw [dist_eq_norm, dist_eq_norm, show x - y m = (x - (y m + h m)) + h m from by module]
            exact norm_add_le _ _
          have htri2 : dist x (y k + h k) ≤ dist x (y k) + ‖h k‖ := by
            rw [dist_eq_norm, dist_eq_norm, show x - (y k + h k) = (x - y k) - h k from by module]
            exact norm_sub_le _ _
          have hdiff_le : dist x (y m) - dist x (y k) ≤ 2 * ‖h‖ := by
            have h1 := hm_min k
            have h2 := norm_le_pi_norm h m
            have h3 := norm_le_pi_norm h k
            linarith
          have hdiff_nn : 0 ≤ dist x (y m) - dist x (y k) := sub_nonneg.mpr (hk_min m)
          have hsum_le : dist x (y m) + dist x (y k) ≤ 2 * (R_y + R_Ω) := by
            have hx_bd : ‖x‖ ≤ R_Ω := by
              simpa [Metric.mem_closedBall] using hRΩ_bdd x hxΩ
            rw [dist_eq_norm, dist_eq_norm]
            have := norm_sub_le x (y m)
            have := norm_sub_le x (y k)
            linarith [hRy_bd m, hRy_bd k]
          have hsq_abs : |2 * ⟪x, y m - y k⟫ - (‖y m‖ ^ 2 - ‖y k‖ ^ 2)| =
              dist x (y m) ^ 2 - dist x (y k) ^ 2 := by
            rw [dist_eq_norm, dist_eq_norm, ← norm_sub_sq_eq_bisector_diff,
              abs_sub_comm (‖x - y k‖ ^ 2) (‖x - y m‖ ^ 2)]
            have : 0 ≤ ‖x - y m‖ ^ 2 - ‖x - y k‖ ^ 2 := by
              have := hk_min m; rw [dist_eq_norm, dist_eq_norm] at this
              nlinarith [norm_nonneg (x - y m), norm_nonneg (x - y k)]
            exact abs_of_nonneg (by linarith)
          dsimp only [Set.mem_ofPred_eq]
          rw [hsq_abs]
          have hprod : (dist x (y m) + dist x (y k)) * (dist x (y m) - dist x (y k)) ≤
              (2 * (R_y + R_Ω)) * (2 * ‖h‖) :=
            mul_le_mul hsum_le hdiff_le hdiff_nn (by positivity)
          linarith [show dist x (y m) ^ 2 - dist x (y k) ^ 2 =
            (dist x (y m) + dist x (y k)) * (dist x (y m) - dist x (y k)) from by ring,
            show C₀ * ‖h‖ = (2 * (R_y + R_Ω)) * (2 * ‖h‖) from by dsimp only [C₀]; ring]
        simp only [hx_in_S, ↓reduceIte]
        have hinner_bd : |2 * ⟪y m - x, h m⟫ - 2 * ⟪y k - x, h k⟫| ≤ C₀ * ‖h‖ := by
          have hx_bd : ‖x‖ ≤ R_Ω := by simpa [Metric.mem_closedBall] using hRΩ_bdd x hxΩ
          have h1 : |⟪y m - x, h m⟫| ≤ (R_y + R_Ω) * ‖h‖ := by
            calc |⟪y m - x, h m⟫| ≤ ‖y m - x‖ * ‖h m‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖y m‖ + ‖x‖) * ‖h‖ :=
                  mul_le_mul (norm_sub_le _ _) (norm_le_pi_norm h m) (norm_nonneg _)
                    (add_nonneg (norm_nonneg _) (norm_nonneg _))
              _ ≤ (R_y + R_Ω) * ‖h‖ :=
                  mul_le_mul_of_nonneg_right (add_le_add (hRy_bd m) hx_bd) (norm_nonneg _)
          have h2 : |⟪y k - x, h k⟫| ≤ (R_y + R_Ω) * ‖h‖ := by
            calc |⟪y k - x, h k⟫| ≤ ‖y k - x‖ * ‖h k‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖y k‖ + ‖x‖) * ‖h‖ :=
                  mul_le_mul (norm_sub_le _ _) (norm_le_pi_norm h k) (norm_nonneg _)
                    (add_nonneg (norm_nonneg _) (norm_nonneg _))
              _ ≤ (R_y + R_Ω) * ‖h‖ :=
                  mul_le_mul_of_nonneg_right (add_le_add (hRy_bd k) hx_bd) (norm_nonneg _)
          have htri := abs_sub (2 * ⟪y m - x, h m⟫) (2 * ⟪y k - x, h k⟫)
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
          linarith [show C₀ * ‖h‖ = 4 * ((R_y + R_Ω) * ‖h‖) from by dsimp only [C₀]; ring]
        linarith [(abs_le.mp hinner_bd).1]
    have hupper_int : Φ₂ (y + h) - Φ₂ y - D h ≤ μ.real Ω * ‖h‖ ^ 2 := by
      rw [hdiff_eq]
      have h1 := setIntegral_mono_on (((hg_int (y + h)).sub (hg_int y)).sub hD_int)
        (integrableOn_const (hs := measure_ne_top μ _)) hΩ_compact.measurableSet hpt_upper
      rwa [MeasureTheory.setIntegral_const, smul_eq_mul] at h1
    have hlower_int : -(C₀ * ‖h‖) * μ.real (S (C₀ * ‖h‖)) ≤ Φ₂ (y + h) - Φ₂ y - D h := by
      rw [hdiff_eq]
      let indF : EuclideanSpace ℝ (Fin d) → ℝ :=
        (S (C₀ * ‖h‖)).indicator (fun _ ↦ -(C₀ * ‖h‖))
      have hind_eq : (fun x ↦
          by classical exact if x ∈ S (C₀ * ‖h‖) then -(C₀ * ‖h‖) else 0) = indF := by
        classical
        ext x; split_ifs with hx <;> simp [indF, hx]
      have hind_int : IntegrableOn indF Ω μ :=
        (integrableOn_const (hs := measure_ne_top μ _)).indicator (hS_meas _)
      have h1 := setIntegral_mono_on hind_int (((hg_int (y + h)).sub (hg_int y)).sub hD_int)
        hΩ_compact.measurableSet fun x hx ↦ by rw [← hind_eq]; exact hpt_lower x hx
      have hind_val : ∫ x in Ω, indF x ∂μ = -(C₀ * ‖h‖) * μ.real (S (C₀ * ‖h‖)) := by
        rw [MeasureTheory.setIntegral_indicator (hS_meas _),
          Set.inter_eq_right.mpr Set.inter_subset_left, MeasureTheory.setIntegral_const,
            smul_eq_mul,
          mul_comm]
      exact (hind_val.symm ▸ h1)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · calc -(max (C₀ * μ.real (S (C₀ * ‖h‖))) (μ.real Ω * ‖h‖) * ‖h‖)
          ≤ -(C₀ * μ.real (S (C₀ * ‖h‖)) * ‖h‖) :=
            neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        _ = -(C₀ * ‖h‖) * μ.real (S (C₀ * ‖h‖)) := by ring
        _ ≤ Φ₂ (y + h) - Φ₂ y - D h := hlower_int
    · calc Φ₂ (y + h) - Φ₂ y - D h ≤ μ.real Ω * ‖h‖ ^ 2 := hupper_int
        _ = (μ.real Ω * ‖h‖) * ‖h‖ := by ring
        _ ≤ max (C₀ * μ.real (S (C₀ * ‖h‖))) (μ.real Ω * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hS_lim : Tendsto (fun h : Fin K → EuclideanSpace ℝ (Fin d) ↦
      C₀ * μ.real (S (C₀ * ‖h‖))) (𝓝 0) (𝓝 0) := by
    have hmul : Tendsto (fun h : Fin K → EuclideanSpace ℝ (Fin d) ↦ C₀ * ‖h‖)
        (𝓝 0) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun h ↦ mul_nonneg hC₀_pos.le (norm_nonneg h))
      have hnorm : Tendsto (fun h : Fin K → EuclideanSpace ℝ (Fin d) ↦ ‖h‖) (𝓝 0) (𝓝 0) := by
        simpa only [norm_zero] using
          continuous_norm.tendsto (0 : Fin K → EuclideanSpace ℝ (Fin d))
      simpa only [mul_zero] using hnorm.const_mul C₀
    have hcomp := hS_tendsto.comp hmul
    have hmul_lim : Tendsto (fun h : Fin K → EuclideanSpace ℝ (Fin d) ↦
        C₀ * μ.real (S (C₀ * ‖h‖))) (𝓝 0) (𝓝 (C₀ * 0)) :=
      tendsto_const_nhds.mul hcomp
    simpa only [mul_zero] using hmul_lim
  have hlin_lim : Tendsto (fun h : Fin K → EuclideanSpace ℝ (Fin d) ↦ μ.real Ω * ‖h‖)
      (𝓝 0) (𝓝 0) := by
    have hnorm : Tendsto (fun h : Fin K → EuclideanSpace ℝ (Fin d) ↦ ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero] using
        continuous_norm.tendsto (0 : Fin K → EuclideanSpace ℝ (Fin d))
    simpa only [mul_zero] using hnorm.const_mul (μ.real Ω)
  have hmax_lim : Tendsto (fun h : Fin K → EuclideanSpace ℝ (Fin d) ↦
      max (C₀ * μ.real (S (C₀ * ‖h‖))) (μ.real Ω * ‖h‖)) (𝓝 0) (𝓝 0) := by
    simpa only [max_self] using hS_lim.max hlin_lim
  filter_upwards [(Metric.tendsto_nhds.mp hmax_lim) ε hε] with h hh
  have hpos : max (C₀ * μ.real (S (C₀ * ‖h‖))) (μ.real Ω * ‖h‖) ≤ ε := by
    have h0 : 0 ≤ max (C₀ * μ.real (S (C₀ * ‖h‖))) (μ.real Ω * ‖h‖) :=
      le_trans (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hh
    exact hh.le
  exact (hbound h).trans (mul_le_mul_of_nonneg_right hpos (norm_nonneg _))

/-- Critical-point characterization of the Euclidean $K$-means functional
(`\eqref{eq:intro_equiv_CVT}` and Remark 2.2 `\eqref{centroids}`): when generators are pairwise
distinct and cells have positive mass, `fderiv ℝ Φ₂ y = 0` iff each `y k` is the weighted center
of mass of `V(y_k)` (and when `Ω` is convex and `∀ k, y k ∈ Ω`, iff
`IsL2GCVT ∧ IsL2GCVTHJSolution`). -/
theorem euclidean_kMeansEnergy_critical_iff_l2_gcvt {d K : ℕ} [NeZero K]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (hy_inj : Pairwise fun i j ↦ y i ≠ y j)
    (hM_pos : ∀ k : Fin K,
      0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω y k)) :
    let μ := densityMeasure Ω ρ
    let V := geodesicVoronoiCell euclideanControlField Ω y
    let Φ₂ : (Fin K → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ dist x (w k) ^ 2) ∂μ
    (fderiv ℝ Φ₂ y = 0 ↔
      ∀ k : Fin K, y k = (μ.real (V k))⁻¹ • ∫ x in V k, x ∂μ) ∧
    (Convex ℝ Ω → (∀ k : Fin K, y k ∈ Ω) →
      (fderiv ℝ Φ₂ y = 0 ↔
        IsL2GCVT euclideanControlField Ω ρ y ∧
        IsL2GCVTHJSolution euclideanControlField Ω ρ
          (fun k x ↦ geodesicDist euclideanControlField (y k) x) y V)) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  let μ := densityMeasure Ω ρ
  let V := geodesicVoronoiCell euclideanControlField Ω y
  let Φ₂ : (Fin K → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ dist x (w k) ^ 2) ∂μ
  let D : (Fin K → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    ∑ k : Fin K,
      ((2 : ℝ) • innerSL ℝ (μ.real (V k) • y k - ∫ x in V k, x ∂μ)).comp
        (ContinuousLinearMap.proj k)
  have hfderiv : fderiv ℝ Φ₂ y = D :=
    (hasFDerivAt_euclidean_kMeansEnergy hΩ_compact hρ_int y hy_inj).fderiv
  have hcrit_iff : fderiv ℝ Φ₂ y = 0 ↔ ∀ k : Fin K, y k = (μ.real (V k))⁻¹ • ∫ x in V k, x ∂μ := by
    rw [hfderiv]
    refine ⟨fun hD k ↦ ?_, fun hcom ↦ ?_⟩
    · let v : EuclideanSpace ℝ (Fin d) := μ.real (V k) • y k - ∫ x in V k, x ∂μ
      have h0 : D (Pi.single k v) = 0 := by rw [hD]; simp
      have hval : D (Pi.single k v) = 2 * ⟪v, v⟫ := by
        simp only [D, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
          Function.comp_apply, ContinuousLinearMap.proj_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
          (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
      rw [hval, real_inner_self_eq_norm_sq] at h0
      have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      have hv0' : μ.real (V k) • y k - ∫ x in V k, x ∂μ = 0 := hv0
      have hv_eq : μ.real (V k) • y k = ∫ x in V k, x ∂μ := sub_eq_zero.mp hv0'
      rw [← hv_eq, inv_smul_smul₀ (hM_pos k).ne']
    · ext h
      simp only [D, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hcom k, smul_inv_smul₀ (hM_pos k).ne', sub_self, inner_zero_left, mul_zero]
  refine ⟨hcrit_iff, fun hΩ_conv hyΩ ↦ ?_⟩
  rw [hcrit_iff]
  have hV_meas : ∀ k : Fin K, MeasurableSet (V k) :=
    fun k ↦ geodesicVoronoiCell_measurableSet hadm hΩ_compact.measurableSet y k
  have hid_int : ∀ k : Fin K, IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) (V k) μ :=
    fun k ↦ (integrableOn_of_continuousOn_isCompact hΩ_compact
      continuous_id.continuousOn).mono_set Set.inter_subset_left
  have hsq_int : ∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun x ↦ ‖z - x‖ ^ 2) (V k) μ :=
    fun k z ↦ (integrableOn_of_continuousOn_isCompact hΩ_compact
      ((continuous_const.sub continuous_id).norm.pow 2).continuousOn).mono_set
      Set.inter_subset_left
  have hsys := euclidean_hj_system_iff_l2_gcvt hΩ_conv hV_meas hM_pos hid_int hsq_int hyΩ
  refine ⟨fun hcom ↦ hsys.mp fun k ↦ ⟨?_, ?_, hcom k⟩, fun hl2 k ↦ (hsys.mpr hl2 k).2.2⟩
  · simpa only [neg_zero, zero_add] using isEikonalValueSol_geodesicDist hadm (y k) 0
  · ext x; simp [mem_geodesicVoronoiCell_iff]

end CriticalPointsAndLocalMinima


end Papers.arxiv_2106_10663
