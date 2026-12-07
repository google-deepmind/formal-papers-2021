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

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2106_10663.PowerDiagramHJ

import Papers.arxiv_2106_10663.VoronoiAndPower

/-!
# Concrete 2D Non-Vacuity Witnesses and Euclidean Geodesic Bisector Geometry

Concrete 2D intended-domain non-vacuity witnesses (`d = 2, K = 2`, distinct generators) for
Sections 1–3 of Camilli–Festa (`arXiv:2106.10663v3`), together with the geometric bisector
comparison between unsquared Euclidean $L^1$ geodesic power cells and squared $L^2$ Laguerre cells:

* `exists_concrete_2d_gcvt_and_hj`: $L^1$ GCVT and `IsGCVTHJSolution` on `[-1, 1] × [0, 1]`.
* `exists_concrete_2d_l2_gcvt_and_hj`: $L^2$ GCVT, `IsL2GCVTHJSolution`, and Section 1
  `\eqref{HJ}` center-of-mass system on `[-1, 1] × [0, 1]`.
* `exists_concrete_2d_gcpd_and_hj`: equal-capacity Euclidean GCPD (`IsGCVTPowerDiagram` and
  `IsGCPDHJSolution`) on `[-1, 1] × [0, 1]`.
* `exists_concrete_2d_unequal_capacity_gcpd_and_hj`: unequal-capacity, unequal-weight Chebyshev
  GCPD on `[0, 3] × [-1/4, 1/4]` with capacity realization and saddle-point optimality.
* `exists_concrete_2d_euclidean_unequal_gcpd`: unequal-capacity, unequal-weight **Euclidean**
  GCPD on the compact path-connected union of tangent disks
  `closedBall (-1, 0) 1 ∪ closedBall (2, 0) 2` (`c = ![1/5, 4/5]`, `w = ![0, 1]`,
  `ρ ≡ (5 * π)⁻¹`), proving `IsGCVTPowerDiagram`, `IsGCPDHJSolution`, capacity realization,
  and saddle-point optimality.
* `geodesicPowerCell_euclidean_unequal_weights_curved_bisector`,
  `not_subset_hyperplane_euclideanPowerBisector_dim2`, `l2LaguerreBisector_eq_hyperplane`:
  proof that for `2 ≤ d` and `0 < |w 0 - w 1| < dist (y 0) (y 1)`, the unsquared Euclidean
  $L^1$ geodesic power bisector `{x | d_C(y 0, x) - w 0 = d_C(y 1, x) - w 1}` is curved
  (non-collinear, hence in `d = 2` not contained in any affine hyperplane), contrasting with
  squared Euclidean $L^2$ Laguerre bisectors which are always affine hyperplanes.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Read against `Camilli_Festa_17_5_22.tex` (`arXiv:2106.10663v3`):

* Sections 1–3 (`\eqref{HJ}`, `\eqref{eq:gendist_MFG}`, `\eqref{eq:pw_def}`,
  `\eqref{eq:pw_MFG_CPD}`): `exists_concrete_2d_gcvt_and_hj`, `exists_concrete_2d_l2_gcvt_and_hj`,
  `exists_concrete_2d_gcpd_and_hj`, `exists_concrete_2d_unequal_capacity_gcpd_and_hj`,
  `exists_concrete_2d_euclidean_unequal_gcpd`,
  `geodesicPowerCell_euclidean_unequal_weights_curved_bisector`,
  `not_subset_hyperplane_euclideanPowerBisector_dim2`, `l2LaguerreBisector_eq_hyperplane`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section Concrete2DWitnesses

private lemma isFiniteMeasure_densityMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_int : IntegrableOn ρ Ω volume) : IsFiniteMeasure (densityMeasure Ω ρ) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.setLIntegral_univ]
  exact lt_of_le_of_lt (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (ρ x)) hρ_int.2

private def box2 (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂}

private lemma isCompact_box2 (a₁ b₁ a₂ b₂ : ℝ) : IsCompact (box2 a₁ b₁ a₂ b₂) := by
  have heq : box2 a₁ b₁ a₂ b₂ =
      (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) ''
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := by
    ext x
    refine ⟨fun hx ↦ ⟨(x 0, x 1), hx, ?_⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]))

private lemma volume_box2 {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (_h₂ : a₂ ≤ b₂) :
    volume (box2 a₁ b₁ a₂ b₂) = ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂)) := by
  have hmeas : MeasurableSet (box2 a₁ b₁ a₂ b₂) := (isCompact_box2 a₁ b₁ a₂ b₂).measurableSet
  have hpre : WithLp.toLp 2 ⁻¹' box2 a₁ b₁ a₂ b₂ =
      Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then Set.Icc a₁ b₁ else Set.Icc a₂ b₂) := by
    ext f
    simp only [box2, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_two]
    rfl
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet, hpre]
  change (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
    (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Icc a₁ b₁ else Set.Icc a₂ b₂) = _
  rw [MeasureTheory.Measure.pi_pi, Fin.prod_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Real.volume_Icc]
  exact (ENNReal.ofReal_mul (sub_nonneg.mpr h₁)).symm

private lemma densityMeasure_const_apply {d : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} {c₀ : ℝ} (_hc₀ : 0 ≤ c₀)
    (hS_sub : S ⊆ Ω) (hS_meas : MeasurableSet S) :
    densityMeasure Ω (fun _ ↦ c₀) S = ENNReal.ofReal c₀ * volume S := by
  rw [densityMeasure_def, MeasureTheory.withDensity_const (ENNReal.ofReal c₀),
    smul_apply, smul_eq_mul, Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hS_sub]

private lemma integrableOn_of_continuousOn_compact_subset {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hV_comp : IsCompact V) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f V) : IntegrableOn f V μ := by
  obtain ⟨C, hC⟩ := hV_comp.exists_bound_of_continuousOn hf
  exact IntegrableOn.of_bound (measure_lt_top μ V) (hf.aestronglyMeasurable hV_comp.measurableSet)
    C (ae_restrict_of_forall_mem hV_comp.measurableSet hC)

private def reflectEquiv {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) where
  toFun x := (2 : ℝ) • y - x
  invFun x := (2 : ℝ) • y - x
  left_inv x := by dsimp only; module
  right_inv x := by dsimp only; module
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private lemma measurePreserving_reflectAbout {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (reflectEquiv y) volume volume := by
  have hcomp : ⇑(reflectEquiv y) = (fun z : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • y + z) ∘
      Neg.neg := by
    ext x
    simp [reflectEquiv, sub_eq_add_neg]
  rw [hcomp]
  exact (measurePreserving_add_left volume ((2 : ℝ) • y)).comp
    (Measure.measurePreserving_neg volume)

private lemma setIntegral_reflectAbout_eq {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω V : Set (EuclideanSpace ℝ (Fin d))} {c₀ : ℝ}
    (hV_sub : V ⊆ Ω) (hV_meas : MeasurableSet V)
    (y : EuclideanSpace ℝ (Fin d))
    (hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • y - x) ⁻¹' V = V)
    (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x in V, f ((2 : ℝ) • y - x) ∂(densityMeasure Ω (fun _ ↦ c₀)) =
      ∫ x in V, f x ∂(densityMeasure Ω (fun _ ↦ c₀)) := by
  have hπ : densityMeasure Ω (fun _ ↦ c₀) = ENNReal.ofReal c₀ • volume.restrict Ω := by
    rw [densityMeasure_def, MeasureTheory.withDensity_const (ENNReal.ofReal c₀)]
  have hint_vol : ∫ x in V, f ((2 : ℝ) • y - x) ∂volume = ∫ x in V, f x ∂volume := by
    have hsym := (measurePreserving_reflectAbout y).setIntegral_preimage_emb
      (reflectEquiv y).measurableEmbedding f V
    change ∫ x in (fun z ↦ (2 : ℝ) • y - z) ⁻¹' V, f ((2 : ℝ) • y - x) ∂volume =
      ∫ x in V, f x ∂volume at hsym
    rwa [hpre] at hsym
  rw [hπ, Measure.restrict_smul, Measure.restrict_restrict hV_meas, Set.inter_eq_left.mpr hV_sub,
    integral_smul_measure, integral_smul_measure, hint_vol]

private lemma l1_euclidean_centroid_of_reflectInvariant
    {Ω V : Set (EuclideanSpace ℝ (Fin 2))} {c₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hV_comp : IsCompact V) (hV_sub : V ⊆ Ω)
    (y : EuclideanSpace ℝ (Fin 2))
    (hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y - x) ⁻¹' V = V)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in V, geodesicDist euclideanControlField y x ∂(densityMeasure Ω (fun _ ↦ c₀)) ≤
      ∫ x in V, geodesicDist euclideanControlField z x ∂(densityMeasure Ω (fun _ ↦ c₀)) := by
  let π := densityMeasure Ω (fun _ ↦ c₀)
  have : IsFiniteMeasure π :=
    isFiniteMeasure_densityMeasure (integrableOn_const hΩ_comp.measure_lt_top.ne)
  have hint_y : IntegrableOn (fun x ↦ dist y x) V π :=
    integrableOn_of_continuousOn_compact_subset hV_comp
      (continuous_const.dist continuous_id).continuousOn
  have hint_z : IntegrableOn (fun x ↦ dist z x) V π :=
    integrableOn_of_continuousOn_compact_subset hV_comp
      (continuous_const.dist continuous_id).continuousOn
  have hint_refl : IntegrableOn (fun x ↦ dist z ((2 : ℝ) • y - x)) V π :=
    integrableOn_of_continuousOn_compact_subset hV_comp
      (continuous_const.dist (continuous_const.sub continuous_id)).continuousOn
  have hpt : ∀ x ∈ V, 2 * dist y x ≤ dist z x + dist z ((2 : ℝ) • y - x) := fun x _ ↦ by
    have h2 : (2 : ℝ) * dist y x = ‖(2 : ℝ) • (x - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le, ← dist_eq_norm, dist_comm]
    have hsplit : (2 : ℝ) • (x - y) = (x - z) - (((2 : ℝ) • y - x) - z) := by module
    rw [h2, hsplit, dist_eq_norm z x, dist_eq_norm z ((2 : ℝ) • y - x), norm_sub_rev z x,
      norm_sub_rev z ((2 : ℝ) • y - x)]
    exact norm_sub_le _ _
  have hmono := setIntegral_mono_on (hint_y.const_mul 2) (hint_z.add hint_refl)
    hV_comp.measurableSet hpt
  rw [MeasureTheory.integral_const_mul, Pi.add_def, integral_add hint_z hint_refl,
    setIntegral_reflectAbout_eq hV_sub hV_comp.measurableSet y hpre (fun x ↦ dist z x)] at hmono
  have heq_y : (fun x ↦ geodesicDist euclideanControlField y x) = fun x ↦ dist y x := by
    ext x; exact (geodesicDist_euclidean y x).1
  have heq_z : (fun x ↦ geodesicDist euclideanControlField z x) = fun x ↦ dist z x := by
    ext x; exact (geodesicDist_euclidean z x).1
  change ∫ x in V, geodesicDist euclideanControlField y x ∂π ≤
    ∫ x in V, geodesicDist euclideanControlField z x ∂π
  rw [heq_y, heq_z]
  linarith

private lemma l1_chebyshev_centroid_of_reflectInvariant
    {Ω V : Set (EuclideanSpace ℝ (Fin 2))} {c₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hV_comp : IsCompact V) (hV_sub : V ⊆ Ω)
    (y : EuclideanSpace ℝ (Fin 2))
    (hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y - x) ⁻¹' V = V)
    (z : EuclideanSpace ℝ (Fin 2)) :
    let C : EuclideanSpace ℝ (Fin 2) → ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ chebyshevBall
    ∫ x in V, geodesicDist C y x ∂(densityMeasure Ω (fun _ ↦ c₀)) ≤
      ∫ x in V, geodesicDist C z x ∂(densityMeasure Ω (fun _ ↦ c₀)) := by
  intro C
  let π := densityMeasure Ω (fun _ ↦ c₀)
  have : IsFiniteMeasure π :=
    isFiniteMeasure_densityMeasure (integrableOn_const hΩ_comp.measure_lt_top.ne)
  have hcont : ∀ w : EuclideanSpace ℝ (Fin 2), Continuous (fun x ↦ geodesicDist C w x) := by
    intro w
    have heq : (fun x ↦ geodesicDist C w x) = fun x ↦ ⨆ i : Fin 2, |w i - x i| := by
      ext x; exact geodesicDist_chebyshev w x
    rw [heq]
    have hsup : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⨆ i : Fin 2, |w i - x i|) =
        fun x ↦ max |w 0 - x 0| |w 1 - x 1| := by
      ext x
      refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le
        (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |w i - x i|)) (0 : Fin 2))
        (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |w i - x i|)) (1 : Fin 2)))
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [hsup]
    fun_prop
  have hint_y : IntegrableOn (fun x ↦ geodesicDist C y x) V π :=
    integrableOn_of_continuousOn_compact_subset hV_comp (hcont y).continuousOn
  have hint_z : IntegrableOn (fun x ↦ geodesicDist C z x) V π :=
    integrableOn_of_continuousOn_compact_subset hV_comp (hcont z).continuousOn
  have hint_refl : IntegrableOn (fun x ↦ geodesicDist C z ((2 : ℝ) • y - x)) V π :=
    integrableOn_of_continuousOn_compact_subset hV_comp
      ((hcont z).comp (continuous_const.sub continuous_id)).continuousOn
  have hpt : ∀ x ∈ V,
      2 * geodesicDist C y x ≤ geodesicDist C z x + geodesicDist C z ((2 : ℝ) • y - x) := by
    intro x _
    rw [geodesicDist_chebyshev y x, geodesicDist_chebyshev z x,
      geodesicDist_chebyshev z ((2 : ℝ) • y - x)]
    have h2 : 2 * ⨆ i : Fin 2, |y i - x i| = ⨆ i : Fin 2, 2 * |y i - x i| := by
      refine le_antisymm ?_ (ciSup_le fun i ↦ mul_le_mul_of_nonneg_left
        (le_ciSup (Finite.bddAbove_range (fun j : Fin 2 ↦ |y j - x j|)) i) two_pos.le)
      rw [← le_div_iff₀' two_pos]
      refine ciSup_le fun i ↦ ?_
      rw [le_div_iff₀' two_pos]
      exact le_ciSup (Finite.bddAbove_range (fun j : Fin 2 ↦ 2 * |y j - x j|)) i
    rw [h2]
    refine ciSup_le fun i ↦ ?_
    have hcoord : 2 * |y i - x i| ≤ |z i - x i| + |z i - ((2 : ℝ) • y - x) i| := by
      have hid : ((2 : ℝ) • y - x) i = 2 * y i - x i := by simp
      rw [hid]
      have heq : 2 * (y i - x i) = (z i - x i) - (z i - (2 * y i - x i)) := by ring
      calc 2 * |y i - x i| = |2 * (y i - x i)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = |(z i - x i) - (z i - (2 * y i - x i))| := by rw [heq]
        _ ≤ |z i - x i| + |z i - (2 * y i - x i)| := abs_sub _ _
    exact hcoord.trans (add_le_add
      (le_ciSup (Finite.bddAbove_range (fun j : Fin 2 ↦ |z j - x j|)) i)
      (le_ciSup (Finite.bddAbove_range (fun j : Fin 2 ↦ |z j - ((2 : ℝ) • y - x) j|)) i))
  have hmono := setIntegral_mono_on (hint_y.const_mul 2) (hint_z.add hint_refl)
    hV_comp.measurableSet hpt
  rw [MeasureTheory.integral_const_mul, Pi.add_def, integral_add hint_z hint_refl,
    setIntegral_reflectAbout_eq hV_sub hV_comp.measurableSet y hpre
      (fun x ↦ geodesicDist C z x)] at hmono
  change ∫ x in V, geodesicDist C y x ∂π ≤ ∫ x in V, geodesicDist C z x ∂π
  linarith

private lemma centerOfMass_of_reflectInvariant
    {Ω V : Set (EuclideanSpace ℝ (Fin 2))} {c₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hV_comp : IsCompact V) (hV_sub : V ⊆ Ω)
    (hM_pos : 0 < (densityMeasure Ω (fun _ ↦ c₀)).real V)
    (y : EuclideanSpace ℝ (Fin 2))
    (hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y - x) ⁻¹' V = V) :
    y = ((densityMeasure Ω (fun _ ↦ c₀)).real V)⁻¹ •
      ∫ x in V, x ∂(densityMeasure Ω (fun _ ↦ c₀)) := by
  let π := densityMeasure Ω (fun _ ↦ c₀)
  have : IsFiniteMeasure π :=
    isFiniteMeasure_densityMeasure (integrableOn_const hΩ_comp.measure_lt_top.ne)
  have hinv := setIntegral_reflectAbout_eq (c₀ := c₀) hV_sub hV_comp.measurableSet y hpre
    (fun x ↦ x - y)
  have hneg : ∫ x in V, ((2 : ℝ) • y - x - y) ∂π = -∫ x in V, (x - y) ∂π := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hV_comp.measurableSet fun x _ ↦ by module
  rw [hneg] at hinv
  have hzero : ∫ x in V, (x - y) ∂π = 0 := by
    have hadd : (2 : ℝ) • ∫ x in V, (x - y) ∂π = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hinv.symm
    exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
  have hint_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) V π := by
    obtain ⟨C, hC⟩ := hV_comp.exists_bound_of_continuousOn continuousOn_id
    exact IntegrableOn.of_bound (measure_lt_top π V)
      continuous_id.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hV_comp.measurableSet hC)
  have hsplit : ∫ x in V, (x - y) ∂π = (∫ x in V, x ∂π) - π.real V • y := by
    rw [integral_sub hint_id (integrableOn_const (hs := (measure_lt_top π V).ne)),
      MeasureTheory.setIntegral_const]
  have heq : π.real V • y = ∫ x in V, x ∂π := (sub_eq_zero.mp (hsplit.symm.trans hzero)).symm
  calc y = (π.real V)⁻¹ • (π.real V • y) := by
          rw [smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]
    _ = (π.real V)⁻¹ • ∫ x in V, x ∂π := by rw [heq]

private lemma concrete_half_cells_eq :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := box2 (-1) 1 0 1
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-1 / 2, 1 / 2], WithLp.toLp 2 ![1 / 2, 1 / 2]]
    geodesicVoronoiCell euclideanControlField Ω y 0 = box2 (-1) 0 0 1 ∧
      geodesicVoronoiCell euclideanControlField Ω y 1 = box2 0 1 0 1 := by
  intro Ω y
  have hdist_iff : ∀ (x : EuclideanSpace ℝ (Fin 2)),
      geodesicDist euclideanControlField (y 0) x ≤
        geodesicDist euclideanControlField (y 1) x ↔ x 0 ≤ 0 := fun x ↦ by
    rw [(geodesicDist_euclidean (y 0) x).1, (geodesicDist_euclidean (y 1) x).1,
      dist_comm (y 0) x, dist_comm (y 1) x, dist_eq_norm, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    constructor <;> intro h <;> nlinarith
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_geodesicVoronoiCell_iff, Ω, box2, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hmin⟩
      exact ⟨⟨hx0.1, (hdist_iff x).mp (hmin 1)⟩, hx1⟩
    · rintro ⟨⟨hx0a, hx0b⟩, hx1⟩
      exact ⟨⟨⟨hx0a, by linarith⟩, hx1⟩,
        Fin.forall_fin_two.mpr ⟨le_rfl, (hdist_iff x).mpr hx0b⟩⟩
  · ext x
    simp only [mem_geodesicVoronoiCell_iff, Ω, box2, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hmin⟩
      have h0 : geodesicDist euclideanControlField (y 0) x ≤
          geodesicDist euclideanControlField (y 1) x → x 0 ≤ 0 := (hdist_iff x).mp
      have hle : x 0 ≥ 0 := by
        by_contra hneg
        push Not at hneg
        have hlt := hmin 0
        rw [(geodesicDist_euclidean (y 1) x).1, (geodesicDist_euclidean (y 0) x).1,
          dist_comm (y 1) x, dist_comm (y 0) x, dist_eq_norm, dist_eq_norm,
          ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two] at hlt
        simp only [PiLp.sub_apply, y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hlt
        linarith
      exact ⟨⟨hle, hx0.2⟩, hx1⟩
    · rintro ⟨⟨hx0a, hx0b⟩, hx1⟩
      refine ⟨⟨⟨by linarith, hx0b⟩, hx1⟩, Fin.forall_fin_two.mpr ⟨?_, le_rfl⟩⟩
      rw [(geodesicDist_euclidean (y 1) x).1, (geodesicDist_euclidean (y 0) x).1,
        dist_comm (y 1) x, dist_comm (y 0) x, dist_eq_norm, dist_eq_norm,
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith

private lemma concrete_half_setup :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := box2 (-1) 1 0 1
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-1 / 2, 1 / 2], WithLp.toLp 2 ![1 / 2, 1 / 2]]
    IsCompact Ω ∧ IntegrableOn ρ Ω volume ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
      (densityMeasure Ω ρ).real Ω = 1 ∧ (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧
      IsGCVT euclideanControlField Ω ρ y ∧
      (∀ k : Fin 2, (densityMeasure Ω ρ).real
        (geodesicVoronoiCell euclideanControlField Ω y k) = 1 / 2) ∧
      (∀ k : Fin 2, y k = ((densityMeasure Ω ρ).real
        (geodesicVoronoiCell euclideanControlField Ω y k))⁻¹ •
          ∫ x in geodesicVoronoiCell euclideanControlField Ω y k, x ∂(densityMeasure Ω ρ)) := by
  intro Ω ρ y
  have hΩ_comp : IsCompact Ω := isCompact_box2 (-1) 1 0 1
  have hρ_int : IntegrableOn ρ Ω volume := integrableOn_const hΩ_comp.measure_lt_top.ne
  have hdensΩ : (densityMeasure Ω ρ).real Ω = 1 := by
    rw [Measure.real_def, densityMeasure_const_apply (by norm_num) Subset.rfl hΩ_comp.measurableSet,
      volume_box2 (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hyΩ : ∀ k : Fin 2, y k ∈ Ω := fun k ↦ by
    fin_cases k <;> simp [Ω, box2, y] <;> constructor <;> norm_num
  have hy_ne : y 0 ≠ y 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change (-1 / 2 : ℝ) = 1 / 2 at h0
    norm_num at h0
  have hV0 : geodesicVoronoiCell euclideanControlField Ω y 0 = box2 (-1) 0 0 1 :=
    concrete_half_cells_eq.1
  have hV1 : geodesicVoronoiCell euclideanControlField Ω y 1 = box2 0 1 0 1 :=
    concrete_half_cells_eq.2
  have hpre0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y 0 - x) ⁻¹'
      box2 (-1) 0 0 1 = box2 (-1) 0 0 1 := by
    ext x
    change (2 : ℝ) * (-1 / 2) - x 0 ∈ Set.Icc (-1 : ℝ) 0 ∧
        (2 : ℝ) * (1 / 2) - x 1 ∈ Set.Icc (0 : ℝ) 1 ↔
      x 0 ∈ Set.Icc (-1 : ℝ) 0 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hpre1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y 1 - x) ⁻¹'
      box2 0 1 0 1 = box2 0 1 0 1 := by
    ext x
    change (2 : ℝ) * (1 / 2) - x 0 ∈ Set.Icc (0 : ℝ) 1 ∧
        (2 : ℝ) * (1 / 2) - x 1 ∈ Set.Icc (0 : ℝ) 1 ↔
      x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hV0_sub : box2 (-1) 0 0 1 ⊆ Ω := fun x hx ↦ ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
  have hV1_sub : box2 0 1 0 1 ⊆ Ω := fun x hx ↦ ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
  have hV0_comp : IsCompact (box2 (-1) 0 0 1) := isCompact_box2 (-1) 0 0 1
  have hV1_comp : IsCompact (box2 0 1 0 1) := isCompact_box2 0 1 0 1
  have hmass : ∀ k : Fin 2, (densityMeasure Ω ρ).real
      (geodesicVoronoiCell euclideanControlField Ω y k) = 1 / 2 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hV0, Measure.real_def,
        densityMeasure_const_apply (by norm_num) hV0_sub hV0_comp.measurableSet,
        volume_box2 (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · rw [hV1, Measure.real_def,
        densityMeasure_const_apply (by norm_num) hV1_sub hV1_comp.measurableSet,
        volume_box2 (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
  have hgcvt : IsGCVT euclideanControlField Ω ρ y := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine ⟨(mem_geodesicVoronoiCell_iff _ _ _ _ _).mpr ⟨hyΩ 0, fun j ↦ ?_⟩, fun z _ ↦ ?_⟩
      · rw [geodesicDist_self ((isAdmissible_euclideanControlField (d := 2)).1.2.2.1 (y 0))]
        exact geodesicDist_nonneg euclideanControlField (y j) (y 0)
      · rw [hV0]
        exact l1_euclidean_centroid_of_reflectInvariant hΩ_comp hV0_comp hV0_sub (y 0) hpre0 z
    · refine ⟨(mem_geodesicVoronoiCell_iff _ _ _ _ _).mpr ⟨hyΩ 1, fun j ↦ ?_⟩, fun z _ ↦ ?_⟩
      · rw [geodesicDist_self ((isAdmissible_euclideanControlField (d := 2)).1.2.2.1 (y 1))]
        exact geodesicDist_nonneg euclideanControlField (y j) (y 1)
      · rw [hV1]
        exact l1_euclidean_centroid_of_reflectInvariant hΩ_comp hV1_comp hV1_sub (y 1) hpre1 z
  have hcom : ∀ k : Fin 2, y k = ((densityMeasure Ω ρ).real
      (geodesicVoronoiCell euclideanControlField Ω y k))⁻¹ •
        ∫ x in geodesicVoronoiCell euclideanControlField Ω y k, x ∂(densityMeasure Ω ρ) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hk_pos : 0 < (densityMeasure Ω ρ).real
          (geodesicVoronoiCell euclideanControlField Ω y 0) := by
        rw [hmass 0]; norm_num
      rw [hV0] at hk_pos ⊢
      exact centerOfMass_of_reflectInvariant hΩ_comp hV0_comp hV0_sub hk_pos (y 0) hpre0
    · have hk_pos : 0 < (densityMeasure Ω ρ).real
          (geodesicVoronoiCell euclideanControlField Ω y 1) := by
        rw [hmass 1]; norm_num
      rw [hV1] at hk_pos ⊢
      exact centerOfMass_of_reflectInvariant hΩ_comp hV1_comp hV1_sub hk_pos (y 1) hpre1
  exact ⟨hΩ_comp, hρ_int, fun _ _ ↦ by norm_num, hdensΩ, hyΩ, hy_ne, hgcvt, hmass, hcom⟩

/-- Concrete 2D intended-domain non-vacuity witness for $L^1$ GCVTs and `IsGCVTHJSolution`
(`Ω = [-1, 1] × [0, 1]`, `ρ ≡ 1/2`, `y = ![(-1/2, 1/2), (1/2, 1/2)]`). -/
theorem exists_concrete_2d_gcvt_and_hj :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-1 / 2, 1 / 2], WithLp.toLp 2 ![1 / 2, 1 / 2]]
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact Ω ∧ IntegrableOn ρ Ω volume ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
        (densityMeasure Ω ρ).real Ω = 1 ∧ (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧
        IsGCVT euclideanControlField Ω ρ y ∧
        IsGCVTHJSolution euclideanControlField Ω ρ u y S := by
  intro Ω ρ y
  obtain ⟨hΩ_comp, hρ_int, hρ_pos, hdensΩ, hyΩ, hy_ne, hgcvt, _, _⟩ := concrete_half_setup
  refine ⟨fun k x ↦ geodesicDist euclideanControlField (y k) x,
    geodesicVoronoiCell euclideanControlField Ω y,
    hΩ_comp, hρ_int, hρ_pos, hdensΩ, hyΩ, hy_ne, hgcvt, ?_⟩
  exact prop_gendist_equivalence_forward (isAdmissible_euclideanControlField (d := 2)).1
    Ω ρ y hgcvt

/-- Concrete 2D intended-domain non-vacuity witness for $L^2$ GCVTs, `IsL2GCVTHJSolution`, and
the Section 1 `\eqref{HJ}` center-of-mass system on `Ω = [-1, 1] × [0, 1]`, `ρ ≡ 1/2`,
`y = ![(-1/2, 1/2), (1/2, 1/2)]`. -/
theorem exists_concrete_2d_l2_gcvt_and_hj :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-1 / 2, 1 / 2], WithLp.toLp 2 ![1 / 2, 1 / 2]]
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact Ω ∧ IntegrableOn ρ Ω volume ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
        (densityMeasure Ω ρ).real Ω = 1 ∧ (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧
        IsL2GCVT euclideanControlField Ω ρ y ∧
        IsL2GCVTHJSolution euclideanControlField Ω ρ u y S ∧
        (∀ k : Fin 2,
          IsEikonalValueSol euclideanControlField (y k) 0 (u k) ∧
          S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
          0 < (densityMeasure Ω ρ).real (S k) ∧
          y k = ((densityMeasure Ω ρ).real (S k))⁻¹ •
            ∫ x in S k, x ∂(densityMeasure Ω ρ)) := by
  intro Ω ρ y
  obtain ⟨hΩ_comp, hρ_int, hρ_pos, hdensΩ, hyΩ, hy_ne, _, hmass, hcom⟩ := concrete_half_setup
  change (densityMeasure Ω ρ).real Ω = 1 at hdensΩ
  change ∀ k : Fin 2, (densityMeasure Ω ρ).real
    (geodesicVoronoiCell euclideanControlField Ω y k) = 1 / 2 at hmass
  change ∀ k : Fin 2, y k = ((densityMeasure Ω ρ).real
    (geodesicVoronoiCell euclideanControlField Ω y k))⁻¹ •
      ∫ x in geodesicVoronoiCell euclideanControlField Ω y k, x ∂(densityMeasure Ω ρ) at hcom
  have hadm := (isAdmissible_euclideanControlField (d := 2)).1
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  have hΩ_conv : Convex ℝ Ω := by
    refine (convex_Icc (-1 : ℝ) 1).linear_preimage
        { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      |>.inter ((convex_Icc (0 : ℝ) 1).linear_preimage
        { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
  have hV_meas : ∀ k : Fin 2,
      MeasurableSet (geodesicVoronoiCell euclideanControlField Ω y k) :=
    fun k ↦ geodesicVoronoiCell_measurableSet hadm hΩ_comp.measurableSet y k
  have hM_pos : ∀ k : Fin 2,
      0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω y k) :=
    fun k ↦ by rw [hmass k]; norm_num
  have hid_int : ∀ k : Fin 2,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)
        (geodesicVoronoiCell euclideanControlField Ω y k) (densityMeasure Ω ρ) := fun k ↦ by
    obtain ⟨B, hB⟩ := hΩ_comp.exists_bound_of_continuousOn continuousOn_id
    exact (IntegrableOn.of_bound (measure_lt_top (densityMeasure Ω ρ) Ω)
      continuous_id.aestronglyMeasurable B
      (ae_restrict_of_forall_mem hΩ_comp.measurableSet hB)).mono_set Set.inter_subset_left
  have hsq_int : ∀ (k : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
      IntegrableOn (fun x ↦ ‖z - x‖ ^ 2)
        (geodesicVoronoiCell euclideanControlField Ω y k) (densityMeasure Ω ρ) := fun k z ↦
    (integrableOn_of_continuousOn_compact_subset hΩ_comp
      ((continuous_const.sub continuous_id).norm.pow 2).continuousOn).mono_set
      Set.inter_subset_left
  have hhjsys : ∀ k : Fin 2,
      IsEikonalValueSol euclideanControlField (y k) 0
        (fun x ↦ geodesicDist euclideanControlField (y k) x) ∧
      geodesicVoronoiCell euclideanControlField Ω y k =
        Ω ∩ ProbabilityTheory.genVoronoiCellSet
          (fun x j ↦ geodesicDist euclideanControlField (y j) x) id k ∧
      y k = ((densityMeasure Ω ρ).real (geodesicVoronoiCell euclideanControlField Ω y k))⁻¹ •
        ∫ x in geodesicVoronoiCell euclideanControlField Ω y k, x ∂(densityMeasure Ω ρ) :=
    fun k ↦ ⟨by simpa using isEikonalValueSol_geodesicDist hadm (y k) 0,
      by ext x; simp [mem_geodesicVoronoiCell_iff], hcom k⟩
  obtain ⟨hl2, hl2hj⟩ := (euclidean_hj_system_iff_l2_gcvt hΩ_conv hV_meas hM_pos hid_int
    hsq_int hyΩ).mp hhjsys
  refine ⟨fun k x ↦ geodesicDist euclideanControlField (y k) x,
    geodesicVoronoiCell euclideanControlField Ω y,
    hΩ_comp, hρ_int, hρ_pos, hdensΩ, hyΩ, hy_ne, hl2, hl2hj, fun k ↦ ?_⟩
  exact ⟨(hhjsys k).1, (hhjsys k).2.1, hM_pos k, (hhjsys k).2.2⟩

/-- Concrete 2D intended-domain non-vacuity witness for Euclidean GCPDs (`IsGCVTPowerDiagram` and
`IsGCPDHJSolution`) on `Ω = [-1, 1] × [0, 1]`, `ρ ≡ 1/2`, `c = ![1/2, 1/2]`, `w = ![0, 0]`,
`y = ![(-1/2, 1/2), (1/2, 1/2)]`. -/
theorem exists_concrete_2d_gcpd_and_hj :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-1 / 2, 1 / 2], WithLp.toLp 2 ![1 / 2, 1 / 2]]
    let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let w : Fin 2 → ℝ := ![0, 0]
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact Ω ∧ IntegrableOn ρ Ω volume ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
        (densityMeasure Ω ρ).real Ω = 1 ∧ (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧
        (∀ k : Fin 2, 0 < c k) ∧ ∑ k : Fin 2, c k = (densityMeasure Ω ρ).real Ω ∧
        IsGCVTPowerDiagram euclideanControlField Ω ρ y w ∧
        IsGCPDHJSolution euclideanControlField Ω ρ c u y w S := by
  intro Ω ρ y c w
  obtain ⟨hΩ_comp, hρ_int, hρ_pos, hdensΩ, hyΩ, hy_ne, hgcvt, hmass, _⟩ := concrete_half_setup
  change (densityMeasure Ω ρ).real Ω = 1 at hdensΩ
  change IsGCVT euclideanControlField Ω ρ y at hgcvt
  change ∀ k : Fin 2, (densityMeasure Ω ρ).real
    (geodesicVoronoiCell euclideanControlField Ω y k) = 1 / 2 at hmass
  have hw0 : w = fun _ ↦ (0 : ℝ) := by
    ext k; fin_cases k <;> rfl
  have hcell_eq : ∀ k : Fin 2,
      geodesicPowerCell euclideanControlField Ω y w k =
        geodesicVoronoiCell euclideanControlField Ω y k := fun k ↦ by
    rw [hw0, geodesicPowerCell_eq_voronoi_of_const_weights]
  have hcpd : IsGCVTPowerDiagram euclideanControlField Ω ρ y w := fun k ↦ by
    simpa only [hcell_eq k] using hgcvt k
  have hcap : ∀ k : Fin 2,
      (densityMeasure Ω ρ).real (geodesicPowerCell euclideanControlField Ω y w k) = c k :=
    fun k ↦ by
      rw [hcell_eq k, hmass k]
      fin_cases k <;> rfl
  refine ⟨fun k x ↦ -w k + geodesicDist euclideanControlField (y k) x,
    geodesicPowerCell euclideanControlField Ω y w,
    hΩ_comp, hρ_int, hρ_pos, hdensΩ, hyΩ, hy_ne, fun k ↦ by fin_cases k <;> norm_num [c],
    by rw [hdensΩ]; norm_num [c], hcpd, ?_⟩
  exact gcpd_hj_equivalence_forward (isAdmissible_euclideanControlField (d := 2)).1
    Ω ρ c y w hcpd hcap

private lemma chebyshev_unequal_cells_eq :
    let C : EuclideanSpace ℝ (Fin 2) → ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ chebyshevBall
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := box2 0 3 (-1 / 4) (1 / 4)
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![2, 0]]
    let w : Fin 2 → ℝ := ![0, 1 / 2]
    geodesicPowerCell C Ω y w 0 = box2 0 1 (-1 / 4) (1 / 4) ∧
      geodesicPowerCell C Ω y w 1 = box2 1 3 (-1 / 4) (1 / 4) := by
  intro C Ω y w
  have hdist0 : ∀ x ∈ Ω,
      geodesicDist C (y 0) x = max |1 / 2 - x 0| |x 1| := fun x _ ↦ by
    rw [geodesicDist_chebyshev]
    have h01 : (y 0) 0 = 1 / 2 := rfl
    have h02 : (y 0) 1 = 0 := rfl
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · simp [h01]
      · simp [h02]
    · have h0 := le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |y 0 i - x i|)) 0
      have h1 := le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |y 0 i - x i|)) 1
      rw [h01] at h0
      rw [h02, zero_sub, abs_neg] at h1
      exact max_le h0 h1
  have hdist1 : ∀ x ∈ Ω,
      geodesicDist C (y 1) x = max |2 - x 0| |x 1| := fun x _ ↦ by
    rw [geodesicDist_chebyshev]
    have h11 : (y 1) 0 = 2 := rfl
    have h12 : (y 1) 1 = 0 := rfl
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · simp [h11]
      · simp [h12]
    · have h0 := le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |y 1 i - x i|)) 0
      have h1 := le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |y 1 i - x i|)) 1
      rw [h11] at h0
      rw [h12, zero_sub, abs_neg] at h1
      exact max_le h0 h1
  have hcmp : ∀ x ∈ Ω,
      (geodesicDist C (y 0) x - w 0 ≤ geodesicDist C (y 1) x - w 1 ↔ x 0 ≤ 1) ∧
      (geodesicDist C (y 1) x - w 1 ≤ geodesicDist C (y 0) x - w 0 ↔ 1 ≤ x 0) := by
    intro x hx
    dsimp only [Ω, box2] at hx
    rw [hdist0 x hx, hdist1 x hx]
    have hx0a : 0 ≤ x 0 := hx.1.1
    have hx0b : x 0 ≤ 3 := hx.1.2
    have hx1_abs : |x 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hw0 : w 0 = 0 := rfl
    have hw1 : w 1 = 1 / 2 := rfl
    rw [hw0, hw1, sub_zero]
    rcases le_or_gt (x 0) 1 with hle1 | hgt1
    · have ha : max |1 / 2 - x 0| |x 1| ≤ 1 / 2 :=
        max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
      have hb : max |2 - x 0| |x 1| - 1 / 2 = 3 / 2 - x 0 := by
        rw [max_eq_left]
        · rw [abs_of_nonneg (by linarith)]; ring
        · exact hx1_abs.trans (by rw [abs_of_nonneg (by linarith)]; linarith)
      refine ⟨⟨fun _ ↦ hle1, fun _ ↦ by linarith⟩, ⟨fun hle ↦ by linarith, fun h1 ↦ ?_⟩⟩
      have hxeq : x 0 = 1 := le_antisymm hle1 h1
      have hhalf : (1 / 2 : ℝ) ≤ max |1 / 2 - x 0| |x 1| := by
        rw [hxeq]
        exact (by norm_num : (1 / 2 : ℝ) ≤ |1 / 2 - 1|).trans (le_max_left _ _)
      linarith
    · have ha : max |1 / 2 - x 0| |x 1| = x 0 - 1 / 2 := by
        rw [max_eq_left]
        · rw [abs_of_nonpos (by linarith)]; ring
        · exact hx1_abs.trans (by rw [abs_of_nonpos (by linarith)]; linarith)
      have hb : max |2 - x 0| |x 1| - 1 / 2 < x 0 - 1 / 2 := by
        have h2 : |2 - x 0| < x 0 := by
          rw [abs_lt]; constructor <;> linarith
        have h1 : |x 1| < x 0 := hx1_abs.trans_lt (by linarith)
        exact sub_lt_iff_lt_add.mpr (max_lt h2 h1 |>.trans_le (by linarith))
      refine ⟨⟨fun hle ↦ absurd hle (by linarith), fun hle1 ↦ absurd hgt1 hle1.not_gt⟩,
        ⟨fun _ ↦ hgt1.le, fun _ ↦ by linarith⟩⟩
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_geodesicPowerCell_iff, Ω, box2, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hx, hmin⟩
      exact ⟨⟨hx.1.1, ((hcmp x hx).1).mp (hmin 1)⟩, hx.2⟩
    · rintro ⟨⟨hx0a, hx0b⟩, hx1⟩
      have hx : x ∈ Ω := ⟨⟨hx0a, by linarith⟩, hx1⟩
      refine ⟨hx, fun j ↦ ?_⟩
      fin_cases j
      · exact le_rfl
      · exact ((hcmp x hx).1).mpr hx0b
  · ext x
    simp only [mem_geodesicPowerCell_iff, Ω, box2, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hx, hmin⟩
      exact ⟨⟨((hcmp x hx).2).mp (hmin 0), hx.1.2⟩, hx.2⟩
    · rintro ⟨⟨hx0a, hx0b⟩, hx1⟩
      have hx : x ∈ Ω := ⟨⟨by linarith, hx0b⟩, hx1⟩
      refine ⟨hx, fun j ↦ ?_⟩
      fin_cases j
      · exact ((hcmp x hx).2).mpr hx0a
      · exact le_rfl

/-- Concrete 2D **unequal-capacity, unequal-weight** non-vacuity witness for $L^1$ GCPDs
(`IsGCVTPowerDiagram`, `IsGCPDHJSolution`, capacity realization, and saddle-point inequality)
using the Chebyshev control field `C = fun _ ↦ chebyshevBall` on `Ω = [0, 3] × [-1/4, 1/4]`,
`ρ ≡ 2/3`, `y = ![(1/2, 0), (2, 0)]`, `c = ![1/3, 2/3]`, and `w = ![0, 1/2]`. -/
theorem exists_concrete_2d_unequal_capacity_gcpd_and_hj :
    let C : EuclideanSpace ℝ (Fin 2) → ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ chebyshevBall
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (0 : ℝ) 3 ∧ x 1 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)}
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2 / 3
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![2, 0]]
    let c : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let w : Fin 2 → ℝ := ![0, 1 / 2]
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      IsAdmissibleControlField C 1 1 ∧ IsCentrallySymmetricControl C ∧
        IsCompact Ω ∧ IntegrableOn ρ Ω volume ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
        densityMeasure Ω ρ Ω = 1 ∧ (densityMeasure Ω ρ).real Ω = 1 ∧
        (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧ c 0 ≠ c 1 ∧ w 0 ≠ w 1 ∧
        (∀ k : Fin 2, 0 < c k) ∧ ∑ k : Fin 2, c k = (densityMeasure Ω ρ).real Ω ∧
        IsGCVTPowerDiagram C Ω ρ y w ∧
        IsGCPDHJSolution C Ω ρ c u y w S ∧
        (∀ k : Fin 2, (densityMeasure Ω ρ).real (geodesicPowerCell C Ω y w k) = c k) ∧
        (∀ w' : Fin 2 → ℝ,
          powerSaddleLagrangian C Ω ρ c w' y ≤ powerSaddleLagrangian C Ω ρ c w y) ∧
        (∀ (k : Fin 2) (z : EuclideanSpace ℝ (Fin 2)), z ∈ S k →
          ∫ x in S k, geodesicDist C (y k) x ∂(densityMeasure Ω ρ) ≤
            ∫ x in S k, geodesicDist C z x ∂(densityMeasure Ω ρ)) := by
  intro C Ω ρ y c w
  have hadm : IsAdmissibleControlField C 1 1 := by
    refine (isAdmissibleControlField_iff _ _ _).mpr
      ⟨zero_lt_one, zero_lt_one, fun _ ↦ (mem_chebyshevBall_iff 0).mpr fun _ ↦ by norm_num,
        fun _ _ ↦ by simp [C], fun _ q hq ↦ (mem_chebyshevBall_iff q).mpr fun i ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hq
    exact (PiLp.norm_apply_le q i).trans hq
  have hsym : IsCentrallySymmetricControl C := (isCentrallySymmetricControl_iff _).mpr
    fun _ q hq ↦ (mem_chebyshevBall_iff _).mpr fun i ↦ by
      simpa using (mem_chebyshevBall_iff q).mp hq i
  have hΩ_comp : IsCompact Ω := isCompact_box2 0 3 (-1 / 4) (1 / 4)
  have hρ_int : IntegrableOn ρ Ω volume := integrableOn_const hΩ_comp.measure_lt_top.ne
  have hdens_enn : densityMeasure Ω ρ Ω = 1 := by
    have h1 : densityMeasure Ω ρ Ω = ENNReal.ofReal (2 / 3) * volume Ω :=
      densityMeasure_const_apply (by norm_num) Subset.rfl hΩ_comp.measurableSet
    have h2 : volume Ω = ENNReal.ofReal ((3 - 0) * (1 / 4 - (-1 / 4))) :=
      volume_box2 (by norm_num) (by norm_num)
    rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hdens_real : (densityMeasure Ω ρ).real Ω = 1 := by
    rw [Measure.real_def, hdens_enn, ENNReal.toReal_one]
  have hyΩ : ∀ k : Fin 2, y k ∈ Ω := fun k ↦ by
    fin_cases k <;> simp [Ω, y] <;> constructor <;> norm_num
  have hy_ne : y 0 ≠ y 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change (1 / 2 : ℝ) = 2 at h0
    norm_num at h0
  have hc_ne : c 0 ≠ c 1 := by simp [c]; norm_num
  have hw_ne : w 0 ≠ w 1 := by simp [w]
  have hc_pos : ∀ k : Fin 2, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have hc_sum : ∑ k : Fin 2, c k = (densityMeasure Ω ρ).real Ω := by
    simp [c, hdens_real]; norm_num
  have hV0 : geodesicPowerCell C Ω y w 0 = box2 0 1 (-1 / 4) (1 / 4) :=
    chebyshev_unequal_cells_eq.1
  have hV1 : geodesicPowerCell C Ω y w 1 = box2 1 3 (-1 / 4) (1 / 4) :=
    chebyshev_unequal_cells_eq.2
  have hV0_sub : box2 0 1 (-1 / 4) (1 / 4) ⊆ Ω := fun x hx ↦
    ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
  have hV1_sub : box2 1 3 (-1 / 4) (1 / 4) ⊆ Ω := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
  have hV0_comp : IsCompact (box2 0 1 (-1 / 4) (1 / 4)) := isCompact_box2 0 1 (-1 / 4) (1 / 4)
  have hV1_comp : IsCompact (box2 1 3 (-1 / 4) (1 / 4)) := isCompact_box2 1 3 (-1 / 4) (1 / 4)
  have hpre0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y 0 - x) ⁻¹'
      box2 0 1 (-1 / 4) (1 / 4) = box2 0 1 (-1 / 4) (1 / 4) := by
    ext x
    change (2 : ℝ) * (1 / 2) - x 0 ∈ Set.Icc (0 : ℝ) 1 ∧
        (2 : ℝ) * 0 - x 1 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) ↔
      x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hpre1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y 1 - x) ⁻¹'
      box2 1 3 (-1 / 4) (1 / 4) = box2 1 3 (-1 / 4) (1 / 4) := by
    ext x
    change (2 : ℝ) * 2 - x 0 ∈ Set.Icc (1 : ℝ) 3 ∧
        (2 : ℝ) * 0 - x 1 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) ↔
      x 0 ∈ Set.Icc (1 : ℝ) 3 ∧ x 1 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hcpd : IsGCVTPowerDiagram C Ω ρ y w := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine ⟨(mem_geodesicPowerCell_iff _ _ _ _ _ _).mpr ?_, fun z _ ↦ ?_⟩
      · have hy0_mem : y 0 ∈ box2 0 1 (-1 / 4) (1 / 4) := by
          simp only [box2, Set.mem_ofPred_eq, Set.mem_Icc, y, Fin.isValue,
            Matrix.cons_val_zero]
          constructor <;> norm_num
        exact (mem_geodesicPowerCell_iff _ _ _ _ _ _).mp (hV0 ▸ hy0_mem)
      · rw [hV0]
        exact l1_chebyshev_centroid_of_reflectInvariant hΩ_comp hV0_comp hV0_sub (y 0) hpre0 z
    · refine ⟨(mem_geodesicPowerCell_iff _ _ _ _ _ _).mpr ?_, fun z _ ↦ ?_⟩
      · have hy1_mem : y 1 ∈ box2 1 3 (-1 / 4) (1 / 4) := by
          simp only [box2, Set.mem_ofPred_eq, Set.mem_Icc, y, Fin.isValue,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          constructor <;> norm_num
        exact (mem_geodesicPowerCell_iff _ _ _ _ _ _).mp (hV1 ▸ hy1_mem)
      · rw [hV1]
        exact l1_chebyshev_centroid_of_reflectInvariant hΩ_comp hV1_comp hV1_sub (y 1) hpre1 z
  have hcap : ∀ k : Fin 2, (densityMeasure Ω ρ).real (geodesicPowerCell C Ω y w k) = c k := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hV0, Measure.real_def,
        densityMeasure_const_apply (by norm_num) hV0_sub hV0_comp.measurableSet,
        volume_box2 (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num [c]
    · rw [hV1, Measure.real_def,
        densityMeasure_const_apply (by norm_num) hV1_sub hV1_comp.measurableSet,
        volume_box2 (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num [c]
  have hsol := gcpd_hj_equivalence_forward hadm Ω ρ c y w hcpd hcap
  have hnull : ∀ i : Fin 2, (densityMeasure Ω ρ)
      (geodesicPowerCell C Ω y w i \ geodesicPowerPartition C Ω y w i) = 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hsub : geodesicPowerCell C Ω y w 0 \ geodesicPowerPartition C Ω y w 0 ⊆
          box2 1 1 (-1 / 4) (1 / 4) := by
        rintro x ⟨hxV, hxR⟩
        exfalso; apply hxR
        have hxV' := (mem_geodesicPowerCell_iff _ _ _ _ _ _).mp hxV
        refine ⟨hxV'.1, ?_⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [ProbabilityTheory.genVoronoiAssign_eq_iff, ProbabilityTheory.isInGenVoronoiCell_iff]
        exact ⟨hxV'.2, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
      have htie_sub : box2 1 1 (-1 / 4) (1 / 4) ⊆ Ω := fun x hx ↦
        ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
      have htie_meas : MeasurableSet (box2 1 1 (-1 / 4) (1 / 4)) :=
        (isCompact_box2 1 1 (-1 / 4) (1 / 4)).measurableSet
      refine measure_mono_null hsub ?_
      rw [densityMeasure_const_apply (by norm_num) htie_sub htie_meas,
        volume_box2 le_rfl (by norm_num)]
      simp
    · have hsub : geodesicPowerCell C Ω y w 1 \ geodesicPowerPartition C Ω y w 1 ⊆
          box2 1 1 (-1 / 4) (1 / 4) := by
        rintro x ⟨hxV, hxR⟩
        have hx1 : x ∈ box2 1 3 (-1 / 4) (1 / 4) := hV1 ▸ hxV
        have hle1 : x 0 ≤ 1 := by
          by_contra hgt; push Not at hgt
          apply hxR
          have hx_not0 : x ∉ geodesicPowerCell C Ω y w 0 := by
            rw [hV0]
            exact fun h ↦ absurd h.1.2 hgt.not_ge
          have hxV' := (mem_geodesicPowerCell_iff _ _ _ _ _ _).mp hxV
          have hlt : geodesicDist C (y 1) x - w 1 < geodesicDist C (y 0) x - w 0 := by
            by_contra hge; push Not at hge
            exact hx_not0 ((mem_geodesicPowerCell_iff _ _ _ _ _ _).mpr ⟨hxV'.1, fun j ↦ by
              fin_cases j
              · exact le_rfl
              · exact hge⟩)
          refine ⟨hxV'.1, ?_⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          rw [ProbabilityTheory.genVoronoiAssign_eq_iff, ProbabilityTheory.isInGenVoronoiCell_iff]
          exact ⟨hxV'.2, fun j hj ↦ by
            have hj0 : j = 0 := by omega
            subst hj0
            exact hlt⟩
        exact ⟨⟨hx1.1.1, hle1⟩, hx1.2⟩
      have htie_sub : box2 1 1 (-1 / 4) (1 / 4) ⊆ Ω := fun x hx ↦
        ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
      have htie_meas : MeasurableSet (box2 1 1 (-1 / 4) (1 / 4)) :=
        (isCompact_box2 1 1 (-1 / 4) (1 / 4)).measurableSet
      refine measure_mono_null hsub ?_
      rw [densityMeasure_const_apply (by norm_num) htie_sub htie_meas,
        volume_box2 le_rfl (by norm_num)]
      simp
  obtain ⟨hsaddle_w, hsaddle_y⟩ := saddle_point_of_gcpd_hj hadm hΩ_comp hρ_int hsol hnull
  refine ⟨fun k x ↦ -w k + geodesicDist C (y k) x, geodesicPowerCell C Ω y w,
    hadm, hsym, hΩ_comp, hρ_int, fun _ _ ↦ by norm_num, hdens_enn, hdens_real,
    hyΩ, hy_ne, hc_ne, hw_ne, hc_pos, hc_sum, hcpd, hsol, hcap, hsaddle_w, hsaddle_y⟩

/-- Concrete 2D **unequal-capacity, unequal-weight Euclidean** non-vacuity witness for $L^1$
GCPDs (`IsGCVTPowerDiagram`, `IsGCPDHJSolution`, capacity realization, and saddle-point optimality)
on the compact path-connected domain `Ω = closedBall (-1, 0) 1 ∪ closedBall (2, 0) 2`,
`ρ ≡ (5 * π)⁻¹`, `c = ![1/5, 4/5]`, and `w = ![0, 1]`. -/
theorem exists_concrete_2d_euclidean_unequal_gcpd :
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![2, 0]]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (y 0) 1 ∪ Metric.closedBall (y 1) 2
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (5 * Real.pi)⁻¹
    let c : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let w : Fin 2 → ℝ := ![0, 1]
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact Ω ∧ IsPathConnected Ω ∧ IntegrableOn ρ Ω volume ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
        densityMeasure Ω ρ Ω = 1 ∧ (densityMeasure Ω ρ).real Ω = 1 ∧
        (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧ c 0 ≠ c 1 ∧ w 0 ≠ w 1 ∧
        (∀ k : Fin 2, 0 < c k) ∧ ∑ k : Fin 2, c k = (densityMeasure Ω ρ).real Ω ∧
        IsGCVTPowerDiagram euclideanControlField Ω ρ y w ∧
        IsGCPDHJSolution euclideanControlField Ω ρ c u y w S ∧
        (∀ k : Fin 2,
          (densityMeasure Ω ρ).real (geodesicPowerCell euclideanControlField Ω y w k) = c k) ∧
        (∀ w' : Fin 2 → ℝ,
          powerSaddleLagrangian euclideanControlField Ω ρ c w' y ≤
            powerSaddleLagrangian euclideanControlField Ω ρ c w y) ∧
        (∀ (k : Fin 2) (z : EuclideanSpace ℝ (Fin 2)), z ∈ S k →
          ∫ x in S k, geodesicDist euclideanControlField (y k) x ∂(densityMeasure Ω ρ) ≤
            ∫ x in S k, geodesicDist euclideanControlField z x ∂(densityMeasure Ω ρ)) := by
  intro y Ω ρ c w
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (y 0) 1
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (y 1) 2
  have hB₀_comp : IsCompact B₀ := isCompact_closedBall (y 0) 1
  have hB₁_comp : IsCompact B₁ := isCompact_closedBall (y 1) 2
  have hΩ_comp : IsCompact Ω := hB₀_comp.union hB₁_comp
  have h0_mem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B₀ := by
    dsimp only [B₀]
    rw [Metric.mem_closedBall, dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [y]
  have h0_mem1 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B₁ := by
    dsimp only [B₁]
    rw [Metric.mem_closedBall, dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [y]
  have hΩ_conn : IsPathConnected Ω :=
    ((convex_closedBall (y 0) 1).isPathConnected (Metric.nonempty_closedBall.mpr zero_le_one)).union
      ((convex_closedBall (y 1) 2).isPathConnected
        (Metric.nonempty_closedBall.mpr (by norm_num))) ⟨0, h0_mem0, h0_mem1⟩
  have hρ_int : IntegrableOn ρ Ω volume := integrableOn_const hΩ_comp.measure_lt_top.ne
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun _ _ ↦ inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  have hinter : B₀ ∩ B₁ = {0} := by
    ext x
    refine ⟨fun ⟨hx0, hx1⟩ ↦ ?_, fun hx ↦ by rw [hx]; exact ⟨h0_mem0, h0_mem1⟩⟩
    dsimp only [B₀] at hx0
    rw [Metric.mem_closedBall, dist_eq_norm] at hx0
    dsimp only [B₁] at hx1
    rw [Metric.mem_closedBall, dist_eq_norm] at hx1
    have hsq0 : ‖x - y 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - y 0)]
    have hsq1 : ‖x - y 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x - y 1)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq0 hsq1
    simp only [PiLp.sub_apply, y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hsq0 hsq1
    have hsum : x 0 ^ 2 + x 1 ^ 2 ≤ 0 := by linarith
    have hx0_eq : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1_eq : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i; fin_cases i <;> [exact hx0_eq; exact hx1_eq]
  have hvol0 : volume B₀ = ENNReal.ofReal Real.pi := by
    dsimp only [B₀]
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul]
  have hvol1 : volume B₁ = ENNReal.ofReal (4 * Real.pi) := by
    dsimp only [B₁]
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hvol_Ω : volume Ω = ENNReal.ofReal (5 * Real.pi) := by
    have hadd := measure_union_add_inter (μ := volume) B₀ hB₁_comp.measurableSet
    rw [hinter, measure_singleton, add_zero, hvol0, hvol1,
      ← ENNReal.ofReal_add Real.pi_pos.le (by positivity)] at hadd
    convert hadd using 2
    ring
  have hdens_enn : densityMeasure Ω ρ Ω = 1 := by
    rw [densityMeasure_const_apply (by positivity) Subset.rfl hΩ_comp.measurableSet,
      hvol_Ω, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  have hdens_real : (densityMeasure Ω ρ).real Ω = 1 := by
    rw [Measure.real_def, hdens_enn, ENNReal.toReal_one]
  have hyΩ : ∀ k : Fin 2, y k ∈ Ω := fun k ↦ by
    fin_cases k
    · exact Or.inl (Metric.mem_closedBall_self zero_le_one)
    · exact Or.inr (Metric.mem_closedBall_self (by norm_num))
  have hy_ne : y 0 ≠ y 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change (-1 : ℝ) = 2 at h0
    norm_num at h0
  have hc_ne : c 0 ≠ c 1 := by simp [c]; norm_num
  have hw_ne : w 0 ≠ w 1 := by simp [w]
  have hc_pos : ∀ k : Fin 2, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have hc_sum : ∑ k : Fin 2, c k = (densityMeasure Ω ρ).real Ω := by
    simp [c, hdens_real]; norm_num
  have hdist_y : dist (y 0) (y 1) = 3 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have h9 : (-1 - 2 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  have hV0 : geodesicPowerCell euclideanControlField Ω y w 0 = B₀ := by
    ext x
    simp only [mem_geodesicPowerCell_iff]
    constructor
    · rintro ⟨hxΩ, hmin⟩
      rcases hxΩ with hx0 | hx1
      · exact hx0
      · have hle := hmin 1
        rw [(geodesicDist_euclidean (y 0) x).1, (geodesicDist_euclidean (y 1) x).1] at hle
        rw [Metric.mem_closedBall, dist_comm] at hx1
        dsimp only [B₀]
        rw [Metric.mem_closedBall, dist_comm]
        have hw0 : w 0 = 0 := rfl
        have hw1 : w 1 = 1 := rfl
        linarith
    · intro hx0
      refine ⟨Or.inl hx0, Fin.forall_fin_two.mpr ⟨le_rfl, ?_⟩⟩
      rw [(geodesicDist_euclidean (y 0) x).1, (geodesicDist_euclidean (y 1) x).1]
      dsimp only [B₀] at hx0
      rw [Metric.mem_closedBall, dist_comm] at hx0
      have htri : dist (y 0) (y 1) ≤ dist (y 0) x + dist x (y 1) := dist_triangle _ _ _
      rw [hdist_y, dist_comm x (y 1)] at htri
      have hw0 : w 0 = 0 := rfl
      have hw1 : w 1 = 1 := rfl
      linarith
  have hV1 : geodesicPowerCell euclideanControlField Ω y w 1 = B₁ := by
    ext x
    simp only [mem_geodesicPowerCell_iff]
    constructor
    · rintro ⟨hxΩ, hmin⟩
      rcases hxΩ with hx0 | hx1
      · have hle := hmin 0
        rw [(geodesicDist_euclidean (y 1) x).1, (geodesicDist_euclidean (y 0) x).1] at hle
        rw [Metric.mem_closedBall, dist_comm] at hx0
        dsimp only [B₁]
        rw [Metric.mem_closedBall, dist_comm]
        have hw0 : w 0 = 0 := rfl
        have hw1 : w 1 = 1 := rfl
        linarith
      · exact hx1
    · intro hx1
      refine ⟨Or.inr hx1, Fin.forall_fin_two.mpr ⟨?_, le_rfl⟩⟩
      rw [(geodesicDist_euclidean (y 1) x).1, (geodesicDist_euclidean (y 0) x).1]
      dsimp only [B₁] at hx1
      rw [Metric.mem_closedBall, dist_comm] at hx1
      have htri : dist (y 0) (y 1) ≤ dist (y 0) x + dist x (y 1) := dist_triangle _ _ _
      rw [hdist_y, dist_comm x (y 1)] at htri
      have hw0 : w 0 = 0 := rfl
      have hw1 : w 1 = 1 := rfl
      linarith
  have hpre0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y 0 - x) ⁻¹' B₀ = B₀ := by
    ext x
    simp only [B₀, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    have heq : (2 : ℝ) • y 0 - x - y 0 = -(x - y 0) := by module
    rw [heq, norm_neg]
  have hpre1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y 1 - x) ⁻¹' B₁ = B₁ := by
    ext x
    simp only [B₁, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    have heq : (2 : ℝ) • y 1 - x - y 1 = -(x - y 1) := by module
    rw [heq, norm_neg]
  have hcpd : IsGCVTPowerDiagram euclideanControlField Ω ρ y w := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine ⟨by rw [hV0]; exact Metric.mem_closedBall_self zero_le_one, fun z _ ↦ ?_⟩
      rw [hV0]
      exact l1_euclidean_centroid_of_reflectInvariant hΩ_comp hB₀_comp Set.subset_union_left
        (y 0) hpre0 z
    · refine ⟨by rw [hV1]; exact Metric.mem_closedBall_self (by norm_num), fun z _ ↦ ?_⟩
      rw [hV1]
      exact l1_euclidean_centroid_of_reflectInvariant hΩ_comp hB₁_comp Set.subset_union_right
        (y 1) hpre1 z
  have hcap : ∀ k : Fin 2,
      (densityMeasure Ω ρ).real (geodesicPowerCell euclideanControlField Ω y w k) = c k := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hV0, Measure.real_def,
        densityMeasure_const_apply (by positivity) Set.subset_union_left hB₀_comp.measurableSet,
        hvol0, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      simp only [c, Fin.isValue, Matrix.cons_val_zero]
      field_simp
    · rw [hV1, Measure.real_def,
        densityMeasure_const_apply (by positivity) Set.subset_union_right hB₁_comp.measurableSet,
        hvol1, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      simp only [c, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
  have hadm := (isAdmissible_euclideanControlField (d := 2)).1
  have hsol := gcpd_hj_equivalence_forward hadm Ω ρ c y w hcpd hcap
  have hy_pair : Pairwise fun i j : Fin 2 ↦ y i ≠ y j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hy_ne
    · exact hy_ne.symm
    · exact absurd rfl hij
  obtain ⟨hsaddle_w, hsaddle_y⟩ :=
    euclidean_saddle_point_of_gcpd_hj (by norm_num : 2 ≤ 2) hΩ_comp hρ_int hy_pair hsol
  refine ⟨fun k x ↦ -w k + geodesicDist euclideanControlField (y k) x,
    geodesicPowerCell euclideanControlField Ω y w,
    hΩ_comp, hΩ_conn, hρ_int, hρ_pos, hdens_enn, hdens_real,
    hyΩ, hy_ne, hc_ne, hw_ne, hc_pos, hc_sum, hcpd, hsol, hcap, hsaddle_w, hsaddle_y⟩

private lemma orthogonal_ne_zero_of_two_le {d : ℕ} (hd : 2 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) : ∃ v : (ℝ ∙ u)ᗮ, v ≠ 0 := by
  have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  rw [finrank_euclideanSpace_fin] at horth
  have hspan : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
    by_cases hu : u = 0
    · rw [hu, Submodule.span_zero_singleton]; simp
    · exact (finrank_span_singleton hu).le
  have hpos : 0 < Module.finrank ℝ (ℝ ∙ u)ᗮ := by omega
  exact Module.finrank_pos_iff_exists_ne_zero.mp hpos

/-- For `2 ≤ d` and unequal weights `0 < |w 0 - w 1| < dist (y 0) (y 1)`, the unsquared
Euclidean $L^1$ geodesic power bisector
`{x | d_C(y 0, x) - w 0 = d_C(y 1, x) - w 1}` is a curved hyperbola branch containing three
non-collinear points (hence `¬ Collinear ℝ bisector`). -/
theorem geodesicPowerCell_euclidean_unequal_weights_curved_bisector {d : ℕ} (hd : 2 ≤ d)
    (y : Fin 2 → EuclideanSpace ℝ (Fin d)) (w : Fin 2 → ℝ)
    (hw_ne : w 0 ≠ w 1) (hw_lt : |w 0 - w 1| < dist (y 0) (y 1)) :
    let bisector : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | geodesicDist euclideanControlField (y 0) x - w 0 =
        geodesicDist euclideanControlField (y 1) x - w 1}
    ¬ Collinear ℝ bisector := by
  intro bisector hcol
  let c : ℝ := dist (y 0) (y 1) / 2
  let δ : ℝ := (w 0 - w 1) / 2
  have hc_pos : 0 < c := by
    have hd_pos : 0 < dist (y 0) (y 1) := (abs_nonneg (w 0 - w 1)).trans_lt hw_lt
    dsimp only [c]; linarith
  have hδ_ne : δ ≠ 0 := fun h ↦ hw_ne (by dsimp only [δ] at h; linarith)
  have hδ_abs : |δ| < c := by
    have : |δ| = |w 0 - w 1| / 2 := by
      dsimp only [δ]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    dsimp only [c]; linarith
  have hδ_bound : -c < δ ∧ δ < c := abs_lt.mp hδ_abs
  have hcδ_pos : 0 < c ^ 2 - δ ^ 2 := by nlinarith [hδ_bound.1, hδ_bound.2]
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (y 0 + y 1)
  let e₁ : EuclideanSpace ℝ (Fin d) := (2 * c)⁻¹ • (y 1 - y 0)
  have he1_norm : ‖e₁‖ = 1 := by
    have h2c : 2 * c = ‖y 1 - y 0‖ := by
      dsimp only [c]; rw [← dist_eq_norm, dist_comm]; ring
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), ← h2c,
      inv_mul_cancel₀ (by linarith)]
  obtain ⟨v, hv_ne⟩ := orthogonal_ne_zero_of_two_le hd e₁
  have hv_norm : (v : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  let e₂ : EuclideanSpace ℝ (Fin d) := ‖(v : EuclideanSpace ℝ (Fin d))‖⁻¹ • v
  have he2_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_norm)]
  have he_orth : ⟪e₁, e₂⟫ = 0 := by
    rw [real_inner_smul_right, v.2 e₁ (Submodule.mem_span_singleton_self e₁), mul_zero]
  have he12_self : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
  have he22_self : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he2_norm, one_pow]
  have hc_smul : c • e₁ = (1 / 2 : ℝ) • (y 1 - y 0) := by
    dsimp only [e₁]
    rw [smul_smul]
    congr 1
    field_simp [hc_pos.ne']
  have hy0_eq : y 0 = m - c • e₁ := by
    rw [hc_smul]; dsimp only [m]; module
  have hy1_eq : y 1 = m + c • e₁ := by
    rw [hc_smul]; dsimp only [m]; module
  have hnorm_orth : ∀ a b : ℝ, ‖a • e₁ + b • e₂‖ = Real.sqrt (a ^ 2 + b ^ 2) := fun a b ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, he_orth, mul_zero, mul_zero, mul_zero, add_zero,
      norm_smul a e₁, norm_smul b e₂, he1_norm, he2_norm, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hdist_pt0 : ∀ t s : ℝ,
      geodesicDist euclideanControlField (y 0) (m + t • e₁ + s • e₂) =
        Real.sqrt ((t + c) ^ 2 + s ^ 2) := fun t s ↦ by
    rw [(geodesicDist_euclidean _ _).1, dist_comm, dist_eq_norm, hy0_eq]
    have heq : (m + t • e₁ + s • e₂) - (m - c • e₁) = (t + c) • e₁ + s • e₂ := by module
    rw [heq, hnorm_orth]
  have hdist_pt1 : ∀ t s : ℝ,
      geodesicDist euclideanControlField (y 1) (m + t • e₁ + s • e₂) =
        Real.sqrt ((t - c) ^ 2 + s ^ 2) := fun t s ↦ by
    rw [(geodesicDist_euclidean _ _).1, dist_comm, dist_eq_norm, hy1_eq]
    have heq : (m + t • e₁ + s • e₂) - (m + c • e₁) = (t - c) • e₁ + s • e₂ := by module
    rw [heq, hnorm_orth]
  let η : ℝ := Real.sqrt (3 * (c ^ 2 - δ ^ 2))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : η ^ 2 = 3 * (c ^ 2 - δ ^ 2) := Real.sq_sqrt (by positivity)
  let p₀ : EuclideanSpace ℝ (Fin d) := m + δ • e₁ + (0 : ℝ) • e₂
  let p₁ : EuclideanSpace ℝ (Fin d) := m + (2 * δ) • e₁ + η • e₂
  let p₂ : EuclideanSpace ℝ (Fin d) := m + (2 * δ) • e₁ + (-η) • e₂
  have hp₀_mem : p₀ ∈ bisector := by
    change geodesicDist euclideanControlField (y 0) p₀ - w 0 =
      geodesicDist euclideanControlField (y 1) p₀ - w 1
    rw [hdist_pt0 δ 0, hdist_pt1 δ 0, zero_pow two_ne_zero, add_zero, add_zero,
      Real.sqrt_sq (by linarith [hδ_bound.1]),
      Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [hδ_bound.2])]
    dsimp only [δ]; ring
  have hp₁_mem : p₁ ∈ bisector := by
    change geodesicDist euclideanControlField (y 0) p₁ - w 0 =
      geodesicDist euclideanControlField (y 1) p₁ - w 1
    rw [hdist_pt0 (2 * δ) η, hdist_pt1 (2 * δ) η]
    have hsq0 : (2 * δ + c) ^ 2 + η ^ 2 = (2 * c + δ) ^ 2 := by linarith [hη_sq]
    have hsq1 : (2 * δ - c) ^ 2 + η ^ 2 = (2 * c - δ) ^ 2 := by linarith [hη_sq]
    rw [hsq0, hsq1, Real.sqrt_sq (by linarith [hδ_bound.1]),
      Real.sqrt_sq (by linarith [hδ_bound.2])]
    dsimp only [δ]; ring
  have hp₂_mem : p₂ ∈ bisector := by
    change geodesicDist euclideanControlField (y 0) p₂ - w 0 =
      geodesicDist euclideanControlField (y 1) p₂ - w 1
    rw [hdist_pt0 (2 * δ) (-η), hdist_pt1 (2 * δ) (-η), neg_sq]
    have hsq0 : (2 * δ + c) ^ 2 + η ^ 2 = (2 * c + δ) ^ 2 := by linarith [hη_sq]
    have hsq1 : (2 * δ - c) ^ 2 + η ^ 2 = (2 * c - δ) ^ 2 := by linarith [hη_sq]
    rw [hsq0, hsq1, Real.sqrt_sq (by linarith [hδ_bound.1]),
      Real.sqrt_sq (by linarith [hδ_bound.2])]
    dsimp only [δ]; ring
  obtain ⟨q, u, hqu⟩ := (collinear_iff_exists_forall_eq_smul_vadd bisector).mp hcol
  obtain ⟨r₀, hr₀⟩ := hqu p₀ hp₀_mem
  obtain ⟨r₁, hr₁⟩ := hqu p₁ hp₁_mem
  obtain ⟨r₂, hr₂⟩ := hqu p₂ hp₂_mem
  have hd₁_eq : (r₁ - r₀) • u = δ • e₁ + η • e₂ := by
    have hsub : p₁ - p₀ = (r₁ - r₀) • u := by
      rw [hr₁, hr₀]; simp only [vadd_eq_add]; module
    have hsub' : p₁ - p₀ = δ • e₁ + η • e₂ := by dsimp only [p₁, p₀]; module
    exact hsub.symm.trans hsub'
  have hd₂_eq : (r₂ - r₀) • u = δ • e₁ + (-η) • e₂ := by
    have hsub : p₂ - p₀ = (r₂ - r₀) • u := by
      rw [hr₂, hr₀]; simp only [vadd_eq_add]; module
    have hsub' : p₂ - p₀ = δ • e₁ + (-η) • e₂ := by dsimp only [p₂, p₀]; module
    exact hsub.symm.trans hsub'
  have hin1_a : (r₁ - r₀) * ⟪u, e₁⟫ = δ := by
    have h := congrArg (fun z ↦ ⟪z, e₁⟫) hd₁_eq
    rwa [real_inner_smul_left u e₁, inner_add_left, real_inner_smul_left e₁ e₁,
      real_inner_smul_left e₂ e₁, he12_self, real_inner_comm e₁ e₂, he_orth,
      mul_one, mul_zero, add_zero] at h
  have hin1_b : (r₂ - r₀) * ⟪u, e₁⟫ = δ := by
    have h := congrArg (fun z ↦ ⟪z, e₁⟫) hd₂_eq
    rwa [real_inner_smul_left u e₁, inner_add_left, real_inner_smul_left e₁ e₁,
      real_inner_smul_left e₂ e₁, he12_self, real_inner_comm e₁ e₂, he_orth,
      mul_one, mul_zero, add_zero] at h
  have hu1_ne : ⟪u, e₁⟫ ≠ 0 := fun hu0 ↦ by
    rw [hu0, mul_zero] at hin1_a; exact hδ_ne hin1_a.symm
  have hr_eq : r₁ - r₀ = r₂ - r₀ := mul_right_cancel₀ hu1_ne (hin1_a.trans hin1_b.symm)
  have hin2_a : (r₁ - r₀) * ⟪u, e₂⟫ = η := by
    have h := congrArg (fun z ↦ ⟪z, e₂⟫) hd₁_eq
    rwa [real_inner_smul_left u e₂, inner_add_left, real_inner_smul_left e₁ e₂,
      real_inner_smul_left e₂ e₂, he_orth, he22_self, mul_zero, mul_one, zero_add] at h
  have hin2_b : (r₂ - r₀) * ⟪u, e₂⟫ = -η := by
    have h := congrArg (fun z ↦ ⟪z, e₂⟫) hd₂_eq
    rwa [real_inner_smul_left u e₂, inner_add_left, real_inner_smul_left e₁ e₂,
      real_inner_smul_left e₂ e₂, he_orth, he22_self, mul_zero, mul_one, zero_add] at h
  rw [← hr_eq, hin2_a] at hin2_b
  linarith

/-- In `d = 2`, the unsquared Euclidean $L^1$ geodesic power bisector with unequal weights
`0 < |w 0 - w 1| < dist (y 0) (y 1)` cannot lie in any affine hyperplane `{x | ⟪v, x⟫ = r}`
(`v ≠ 0`), contrasting with squared-distance $L^2$ Laguerre bisectors. -/
theorem not_subset_hyperplane_euclideanPowerBisector_dim2
    (y : Fin 2 → EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℝ)
    (hw_ne : w 0 ≠ w 1) (hw_lt : |w 0 - w 1| < dist (y 0) (y 1)) :
    let bisector : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | geodesicDist euclideanControlField (y 0) x - w 0 =
        geodesicDist euclideanControlField (y 1) x - w 1}
    ¬ ∃ (v : EuclideanSpace ℝ (Fin 2)) (r : ℝ), v ≠ 0 ∧ ∀ x ∈ bisector, ⟪v, x⟫ = r := by
  intro bisector ⟨v, r, hv_ne, hhyp⟩
  apply geodesicPowerCell_euclidean_unequal_weights_curved_bisector
    (by norm_num : 2 ≤ 2) y w hw_ne hw_lt
  change Collinear ℝ bisector
  rcases Set.eq_empty_or_nonempty bisector with hemp | ⟨p₀, hp₀⟩
  · rw [hemp]; exact collinear_empty ℝ _
  · have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hv_ne] at horth
    have hfr1 : Module.finrank ℝ (ℝ ∙ v)ᗮ = 1 := by omega
    obtain ⟨u, _, hu_span⟩ := finrank_eq_one_iff'.mp hfr1
    refine (collinear_iff_exists_forall_eq_smul_vadd bisector).mpr ⟨p₀, u, fun p hp ↦ ?_⟩
    have hp_orth : p - p₀ ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        hhyp p hp, hhyp p₀ hp₀, sub_self]
    obtain ⟨t, ht⟩ := hu_span ⟨p - p₀, hp_orth⟩
    refine ⟨t, ?_⟩
    have ht' := congrArg Subtype.val ht
    change t • (u : EuclideanSpace ℝ (Fin 2)) = p - p₀ at ht'
    rw [vadd_eq_add, ht', sub_add_cancel]

/-- Contrast with $L^2$ Laguerre diagrams: for any generators `y 0, y 1` and weights `w`, the
squared Euclidean Laguerre bisector `{x | dist (y 0) x ^ 2 - w 0 = dist (y 1) x ^ 2 - w 1}`
equals the affine hyperplane
`{x | ⟪(2 : ℝ) • (y 1 - y 0), x⟫ = ‖y 1‖ ^ 2 - ‖y 0‖ ^ 2 + (w 0 - w 1)}`. -/
theorem l2LaguerreBisector_eq_hyperplane {d : ℕ}
    (y : Fin 2 → EuclideanSpace ℝ (Fin d)) (w : Fin 2 → ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | dist (y 0) x ^ 2 - w 0 = dist (y 1) x ^ 2 - w 1} =
      {x | ⟪(2 : ℝ) • (y 1 - y 0), x⟫ = ‖y 1‖ ^ 2 - ‖y 0‖ ^ 2 + (w 0 - w 1)} := by
  ext x
  simp only [Set.mem_ofPred_eq, dist_eq_norm, norm_sub_sq_real, real_inner_smul_left,
    inner_sub_left]
  have h0 : ⟪y 0, x⟫ = ⟪x, y 0⟫ := real_inner_comm _ _
  have h1 : ⟪y 1, x⟫ = ⟪x, y 1⟫ := real_inner_comm _ _
  constructor <;> intro h <;> linarith

end Concrete2DWitnesses

end Papers.arxiv_2106_10663
