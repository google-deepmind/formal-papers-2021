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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Measure, Integral, and Fréchet Derivative Helpers and Remark 2.2 Discrepancy

One-dimensional Euclidean measure, interval-integral, Voronoi cell, and Fréchet-derivative
helpers on `EuclideanSpace ℝ (Fin 1)` for Section 2 of Camilli–Festa (`arXiv:2106.10663v3`),
together with the Remark 2.2 $L^1$ vs. $L^2$ centroid discrepancy counterexample
(`euclidean_center_of_mass_not_l1_centroid`) used in `GCVTCounterexamples.lean`.

## Main declarations

* `pt1`, `pt1_def`, `pt1_apply`, `norm_sub_pt1`, `geodesicDist_euclidean_1d`, `continuous_pt1`,
  `contDiff_pt1_coord0`: canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)` and its distance and
  regularity lemmas.
* `isCompact_icc_1d`, `convex_icc_1d`, `interior_icc_1d`, `setIntegral_densityMeasure_1d`,
  `densityMeasure_real_1d`, `integrableOn_icc_1d`, `setIntegral_vec1_coord0`,
  `intervalIntegral_abs_sub_poly`: 1D interval geometry, `densityMeasure` integration, and
  piecewise $L^1$ interval-integral evaluation.
* `voronoiCell_1d_two_eq`, `hasFDerivAt_kMeansEnergy_1d_k2`: symmetric 2-generator Voronoi cell
  identification and Fréchet differentiability of the $K = 2$ Euclidean $K$-means energy
  on `[0, 2]`.
* `euclidean_center_of_mass_not_l1_centroid`: Remark 2.2 $L^1$ vs. $L^2$ centroid discrepancy on
  `[0, 1]` with smooth positive density `ρ(x) = 1/2 + x₀`.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section OneDimHelpers

/-- Canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)` sending `t` to the constant-`t` vector. -/
@[expose]
def pt1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ t

/-- Unfolding lemma for `pt1`. -/
lemma pt1_def : pt1 = fun t : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t := rfl

/-- Coordinate evaluation of `pt1 t`. -/
@[simp]
lemma pt1_apply (t : ℝ) (i : Fin 1) : pt1 t i = t := rfl

private lemma pt1_eq_iff (x : EuclideanSpace ℝ (Fin 1)) : x = pt1 (x 0) := by
  ext i; fin_cases i; rfl

private lemma norm_pt1_sub (a b : ℝ) : ‖pt1 a - pt1 b‖ = |a - b| := by
  rw [EuclideanSpace.norm_eq]; simp [pt1, Real.sqrt_sq_eq_abs]

/-- Euclidean norm of a difference in `EuclideanSpace ℝ (Fin 1)` via coordinate difference. -/
lemma norm_sub_pt1 (z x : EuclideanSpace ℝ (Fin 1)) : ‖z - x‖ = |z 0 - x 0| := by
  rw [pt1_eq_iff z, pt1_eq_iff x, norm_pt1_sub, pt1_apply, pt1_apply]

/-- Euclidean geodesic distance on `EuclideanSpace ℝ (Fin 1)`. -/
lemma geodesicDist_euclidean_1d (x y : EuclideanSpace ℝ (Fin 1)) :
    geodesicDist euclideanControlField x y = |x 0 - y 0| := by
  rw [(geodesicDist_euclidean x y).1, dist_eq_norm, norm_sub_pt1]

private def pt1Equiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma pt1Equiv_apply (t : ℝ) : pt1Equiv t = pt1 t := by
  ext i; fin_cases i; rfl

private lemma measurePreserving_pt1Equiv :
    MeasurePreserving pt1Equiv (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma measurableSet_icc_1d (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} :=
  measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable

/-- Compactness of a closed 1D coordinate interval in `EuclideanSpace ℝ (Fin 1)`. -/
lemma isCompact_icc_1d (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toHomeomorph).isCompact_preimage.mpr
    isCompact_Icc

/-- Convexity of a closed 1D coordinate interval in `EuclideanSpace ℝ (Fin 1)`. -/
lemma convex_icc_1d (a b : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} :=
  (convex_Icc a b).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap

/-- Topological interior of a closed 1D coordinate interval in `EuclideanSpace ℝ (Fin 1)`. -/
lemma interior_icc_1d (a b : ℝ) :
    interior {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo a b} := by
  let h := (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toHomeomorph
  have h1 := h.preimage_interior (Set.Icc a b)
  rw [interior_Icc] at h1; exact h1.symm

/-- Continuity of the canonical embedding `pt1`. -/
lemma continuous_pt1 : Continuous pt1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

/-- Reduction of a `densityMeasure` set integral on a 1D closed interval to an interval integral. -/
lemma setIntegral_densityMeasure_1d
    {Ω S : Set (EuclideanSpace ℝ (Fin 1))} {ρ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hS_sub : S ⊆ Ω)
    (hS_eq : S = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b})
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x) (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x in S, f x ∂(densityMeasure Ω ρ) = ∫ t in a..b, ρ (pt1 t) * f (pt1 t) := by
  have hS_meas : MeasurableSet S := by rw [hS_eq]; exact measurableSet_icc_1d a b
  have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρ_cont.measurable
  have hρ_top : ∀ᵐ x ∂((volume.restrict Ω).restrict S), ENNReal.ofReal (ρ x) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  change ∫ x in S, f x ∂((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (ρ x)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hρ_meas hρ_top f hS_meas]
  change ∫ x in S, (ENNReal.ofReal (ρ x)).toReal • f x ∂(volume.restrict Ω) = _
  rw [MeasureTheory.Measure.restrict_restrict_of_subset hS_sub]
  have hcongr : ∫ x in S, (ENNReal.ofReal (ρ x)).toReal • f x ∂volume =
      ∫ x in S, ρ x * f x ∂volume :=
    setIntegral_congr_fun hS_meas fun x hx ↦ by rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nn x hx)]
  rw [hcongr]
  have hpre : pt1Equiv ⁻¹' S = Set.Icc a b := by
    ext t; simp only [Set.mem_preimage, hS_eq, Set.mem_ofPred_eq, pt1Equiv_apply, pt1_apply]
  have hmp := measurePreserving_pt1Equiv.setIntegral_preimage_emb
    pt1Equiv.measurableEmbedding (fun x ↦ ρ x * f x) S
  rw [hpre] at hmp
  have hmp' : ∫ t in Set.Icc a b, ρ (pt1 t) * f (pt1 t) ∂volume = ∫ x in S, ρ x * f x ∂volume :=
    by simpa only [pt1Equiv_apply] using hmp
  rw [← hmp', MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma densityMeasure_apply_1d
    {Ω S : Set (EuclideanSpace ℝ (Fin 1))} {ρ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hS_sub : S ⊆ Ω)
    (hS_eq : S = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b})
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x) :
    (densityMeasure Ω ρ) S = ENNReal.ofReal (∫ t in a..b, ρ (pt1 t)) := by
  have hS_meas : MeasurableSet S := by rw [hS_eq]; exact measurableSet_icc_1d a b
  have happly : (densityMeasure Ω ρ) S = ∫⁻ x in S, ENNReal.ofReal (ρ x) ∂volume := by
    rw [densityMeasure_def, MeasureTheory.withDensity_apply _ hS_meas]
    change ∫⁻ x in S, ENNReal.ofReal (ρ x) ∂(volume.restrict Ω) = _
    rw [MeasureTheory.Measure.restrict_restrict_of_subset hS_sub]
  have hpre : pt1Equiv ⁻¹' S = Set.Icc a b := by
    ext t; simp only [Set.mem_preimage, hS_eq, Set.mem_ofPred_eq, pt1Equiv_apply, pt1_apply]
  have hmp := measurePreserving_pt1Equiv.setLIntegral_comp_preimage_emb
    pt1Equiv.measurableEmbedding (fun x ↦ ENNReal.ofReal (ρ x)) S
  rw [hpre] at hmp
  have hmp' : ∫⁻ t in Set.Icc a b, ENNReal.ofReal (ρ (pt1 t)) ∂volume =
      ∫⁻ x in S, ENNReal.ofReal (ρ x) ∂volume := by simpa only [pt1Equiv_apply] using hmp
  have hint : IntegrableOn (fun t ↦ ρ (pt1 t)) (Set.Icc a b) volume :=
    (hρ_cont.comp continuous_pt1).continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] (fun t ↦ ρ (pt1 t)) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hρ_nn (pt1 t) (by rw [hS_eq]; exact ht)
  have hofreal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint.integrable hnn
  have hioc : ∫ t in Set.Icc a b, ρ (pt1 t) ∂volume = ∫ t in a..b, ρ (pt1 t) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [happly, ← hmp', ← hofreal, hioc]

/-- Real `densityMeasure` mass of a closed 1D interval as an interval integral. -/
lemma densityMeasure_real_1d
    {Ω S : Set (EuclideanSpace ℝ (Fin 1))} {ρ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hS_sub : S ⊆ Ω)
    (hS_eq : S = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b})
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x) :
    (densityMeasure Ω ρ).real S = ∫ t in a..b, ρ (pt1 t) := by
  have hint_nn : 0 ≤ ∫ t in a..b, ρ (pt1 t) :=
    intervalIntegral.integral_nonneg hab fun t ht ↦ hρ_nn (pt1 t) (by rw [hS_eq]; exact ht)
  rw [MeasureTheory.Measure.real_def, densityMeasure_apply_1d hab hS_sub hS_eq hρ_cont hρ_nn,
    ENNReal.toReal_ofReal hint_nn]

/-- Integrability of any continuous function on a 1D closed interval under `densityMeasure`. -/
lemma integrableOn_icc_1d {E : Type*} [NormedAddCommGroup E]
    {Ω S : Set (EuclideanSpace ℝ (Fin 1))} {ρ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hS_sub : S ⊆ Ω)
    (hS_eq : S = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b})
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x)
    {f : EuclideanSpace ℝ (Fin 1) → E} (hf : Continuous f) :
    IntegrableOn f S (densityMeasure Ω ρ) := by
  have hS_meas : MeasurableSet S := by rw [hS_eq]; exact measurableSet_icc_1d a b
  have hS_comp : IsCompact S := by rw [hS_eq]; exact isCompact_icc_1d a b
  have hmass_fin : (densityMeasure Ω ρ) S < ⊤ := by
    rw [densityMeasure_apply_1d hab hS_sub hS_eq hρ_cont hρ_nn]; exact ENNReal.ofReal_lt_top
  obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hf.continuousOn
  exact IntegrableOn.of_bound hmass_fin (hf.continuousOn.aestronglyMeasurable hS_meas) C
    (ae_restrict_of_forall_mem hS_meas hC)

/-- First moment coordinate of a 1D `densityMeasure` set integral as an interval integral. -/
lemma setIntegral_vec1_coord0
    {Ω S : Set (EuclideanSpace ℝ (Fin 1))} {ρ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hS_sub : S ⊆ Ω)
    (hS_eq : S = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b})
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x) :
    (∫ x in S, x ∂(densityMeasure Ω ρ)) 0 = ∫ t in a..b, ρ (pt1 t) * t := by
  have hid_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ x) S (densityMeasure Ω ρ) :=
    integrableOn_icc_1d hab hS_sub hS_eq hρ_cont hρ_nn continuous_id
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hid_int
  change ∫ x in S, x 0 ∂(densityMeasure Ω ρ) = (∫ x in S, x ∂(densityMeasure Ω ρ)) 0 at hcomm
  rw [← hcomm]
  exact setIntegral_densityMeasure_1d hab hS_sub hS_eq hρ_cont hρ_nn (fun x ↦ x 0)

/-- Splits an interval integral with `|z - t|` at `z ∈ [a, b]` into left and right pieces. -/
lemma intervalIntegral_abs_sub_poly
    {r : ℝ → ℝ} {a b z I_left I_right : ℝ} (ha : a ≤ z) (hz : z ≤ b) (hr : Continuous r)
    (hleft : ∫ t in a..z, r t * (z - t) = I_left)
    (hright : ∫ t in z..b, r t * (t - z) = I_right) :
    ∫ t in a..b, r t * |z - t| = I_left + I_right := by
  have hint : IntervalIntegrable (fun t ↦ r t * |z - t|) volume a b :=
    (hr.mul (continuous_const.sub continuous_id).abs).intervalIntegrable a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ha, hz⟩))))
    (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ha, hz⟩))))
  rw [← hsplit]
  have h1 : ∫ t in a..z, r t * |z - t| = ∫ t in a..z, r t * (z - t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le ha] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h2 : ∫ t in z..b, r t * |z - t| = ∫ t in z..b, r t * (t - z) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hz] at ht; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  rw [h1, h2, hleft, hright]

/-- Smoothness of the 0th coordinate projection on `EuclideanSpace ℝ (Fin 1)`. -/
lemma contDiff_pt1_coord0 :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

/-- Explicit Voronoi cell decomposition of `[0, 2]` for two generators symmetric around `1`. -/
lemma voronoiCell_1d_two_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | x 0 ∈ Set.Icc (0 : ℝ) 2})
    {a b : ℝ} (hab : a < b) (hmid : (a + b) / 2 = 1) :
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1 a, pt1 b]
    geodesicVoronoiCell euclideanControlField Ω y 0 = {x | x 0 ∈ Set.Icc (0 : ℝ) 1} ∧
      geodesicVoronoiCell euclideanControlField Ω y 1 = {x | x 0 ∈ Set.Icc (1 : ℝ) 2} := by
  intro y
  have hcmp0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      geodesicDist euclideanControlField (y 0) x ≤
        geodesicDist euclideanControlField (y 1) x ↔ x 0 ≤ 1 := fun x ↦ by
    rw [geodesicDist_euclidean_1d, geodesicDist_euclidean_1d]
    change |a - x 0| ≤ |b - x 0| ↔ x 0 ≤ 1
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    constructor <;> intro h <;> nlinarith
  have hcmp1 : ∀ x : EuclideanSpace ℝ (Fin 1),
      geodesicDist euclideanControlField (y 1) x ≤
        geodesicDist euclideanControlField (y 0) x ↔ 1 ≤ x 0 := fun x ↦ by
    rw [geodesicDist_euclidean_1d, geodesicDist_euclidean_1d]
    change |b - x 0| ≤ |a - x 0| ↔ 1 ≤ x 0
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    constructor <;> intro h <;> nlinarith
  refine ⟨?_, ?_⟩
  · ext x; simp only [mem_geodesicVoronoiCell_iff, hΩ, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx.1, (hcmp0 x).mp (hmin 1)⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, by linarith⟩, fun j ↦ by
        fin_cases j
        · exact le_rfl
        · exact (hcmp0 x).mpr hx1⟩⟩
  · ext x; simp only [mem_geodesicVoronoiCell_iff, hΩ, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨hx, hmin⟩ ↦ ⟨(hcmp1 x).mp (hmin 0), hx.2⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⟨by linarith, hx1⟩, fun j ↦ by
        fin_cases j
        · exact (hcmp1 x).mpr hx0
        · exact le_rfl⟩⟩

private lemma kMeansEnergy_1d_k2_eq_integral
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | x 0 ∈ Set.Icc (0 : ℝ) 2})
    {ρ : EuclideanSpace ℝ (Fin 1) → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (w : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist x (w k) ^ 2)
      ∂(densityMeasure Ω ρ)) =
      ∫ t in (0 : ℝ)..2,
        ρ (pt1 t) * min ((t - (w 0) 0) ^ 2) ((t - (w 1) 0) ^ 2) := by
  rw [setIntegral_densityMeasure_1d (by norm_num) Subset.rfl hΩ hρ_cont hρ_nn]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hdist : ∀ k : Fin 2, dist (pt1 t) (w k) ^ 2 = (t - (w k) 0) ^ 2 := fun k ↦ by
    rw [dist_eq_norm, norm_sub_pt1, pt1_apply, sq_abs]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist (pt1 t) (w k) ^ 2) =
      min ((t - (w 0) 0) ^ 2) ((t - (w 1) 0) ^ 2) :=
    le_antisymm (le_min
      ((Finset.inf'_le (fun k : Fin 2 ↦ dist (pt1 t) (w k) ^ 2)
        (Finset.mem_univ 0)).trans_eq (hdist 0))
      ((Finset.inf'_le (fun k : Fin 2 ↦ dist (pt1 t) (w k) ^ 2)
        (Finset.mem_univ 1)).trans_eq (hdist 1)))
      (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ by
        fin_cases k
        · exact (min_le_left _ _).trans_eq (hdist 0).symm
        · exact (min_le_right _ _).trans_eq (hdist 1).symm)
  rw [hinf]

private lemma min_sub_min_abs_le (A B C D : ℝ) :
    |min A B - min C D| ≤ max |A - C| |B - D| := by
  have hAC := abs_le.mp (le_max_left |A - C| |B - D|)
  have hBD := abs_le.mp (le_max_right |A - C| |B - D|)
  rcases le_total A B with hAB | hBA <;> rcases le_total C D with hCD | hDC
  · simp [min_eq_left hAB, min_eq_left hCD]
  · rw [min_eq_left hAB, min_eq_right hDC, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hBA, min_eq_left hCD, abs_le]; exact ⟨by linarith, by linarith⟩
  · simp [min_eq_right hBA, min_eq_right hDC]

private lemma sq_sub_le_sq_sub_of_le_mid {t u v : ℝ} (huv : u ≤ v) (hmid : 2 * t ≤ u + v) :
    (t - u) ^ 2 ≤ (t - v) ^ 2 := by
  rw [← sub_nonneg, show (t - v) ^ 2 - (t - u) ^ 2 = (v - u) * (u + v - 2 * t) by ring]
  exact mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hmid)

private lemma sq_sub_le_sq_sub_of_mid_le {t u v : ℝ} (huv : u ≤ v) (hmid : u + v ≤ 2 * t) :
    (t - v) ^ 2 ≤ (t - u) ^ 2 := by
  rw [← sub_nonneg, show (t - u) ^ 2 - (t - v) ^ 2 = (v - u) * (2 * t - (u + v)) by ring]
  exact mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hmid)

/-- Fréchet derivative of the $K = 2$ Euclidean $K$-means energy on `[0, 2]` at a symmetric pair. -/
lemma hasFDerivAt_kMeansEnergy_1d_k2
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | x 0 ∈ Set.Icc (0 : ℝ) 2})
    {ρ : EuclideanSpace ℝ (Fin 1) → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb2 : b < 2) (hmid : (a + b) / 2 = 1) :
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1 a, pt1 b]
    let c₀ : ℝ := 2 * ∫ t in (0 : ℝ)..1, ρ (pt1 t) * (a - t)
    let c₁ : ℝ := 2 * ∫ t in (1 : ℝ)..2, ρ (pt1 t) * (b - t)
    let p₀ : (Fin 2 → EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.proj 0)
    let p₁ : (Fin 2 → EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.proj 1)
    HasFDerivAt
      (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
        ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist x (w k) ^ 2)
          ∂(densityMeasure Ω ρ))
      (c₀ • p₀ + c₁ • p₁) y := by
  intro y c₀ c₁ p₀ p₁
  let Φ₂ : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun w ↦
    ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist x (w k) ^ 2)
      ∂(densityMeasure Ω ρ)
  let D : (Fin 2 → EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ := c₀ • p₀ + c₁ • p₁
  let g : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℝ → ℝ := fun w t ↦
    min ((t - (w 0) 0) ^ 2) ((t - (w 1) 0) ^ 2)
  have hr_cont : Continuous (fun t ↦ ρ (pt1 t)) := hρ_cont.comp continuous_pt1
  obtain ⟨Bρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hr_cont.continuousOn (s := Set.Icc (0 : ℝ) 2))
  have hBρ_nn : 0 ≤ Bρ := (norm_nonneg _).trans (hBρ 0 ⟨by norm_num, by norm_num⟩)
  let δ₀ : ℝ := min (1 / 2 : ℝ) ((b - a) / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  let K₀ : ℝ := Bρ * 26 + 1
  have hK₀_pos : 0 < K₀ := by positivity
  have hbound : ∀ h : Fin 2 → EuclideanSpace ℝ (Fin 1), ‖h‖ < δ₀ →
      ‖Φ₂ (y + h) - Φ₂ y - D h‖ ≤ K₀ * ‖h‖ ^ 2 := by
    intro h hh
    have hh_half : ‖h‖ < 1 / 2 := hh.trans_le (min_le_left _ _)
    have hh_gap : ‖h‖ < (b - a) / 4 := hh.trans_le (min_le_right _ _)
    have hh_le1 : ‖h‖ ≤ 1 := by linarith
    have hh0_le : |(h 0) 0| ≤ ‖h‖ := (PiLp.norm_apply_le (h 0) 0).trans (norm_le_pi_norm h 0)
    have hh1_le : |(h 1) 0| ≤ ‖h‖ := (PiLp.norm_apply_le (h 1) 0).trans (norm_le_pi_norm h 1)
    have hΦ_eq : ∀ w, Φ₂ w = ∫ t in (0 : ℝ)..2, ρ (pt1 t) * g w t :=
      fun w ↦ kMeansEnergy_1d_k2_eq_integral hΩ hρ_cont hρ_nn w
    have hy0_0 : (y 0) 0 = a := rfl
    have hy1_0 : (y 1) 0 = b := rfl
    have hDh_eq : D h =
        (∫ t in (0 : ℝ)..1, ρ (pt1 t) * (2 * (a - t) * (h 0) 0)) +
        (∫ t in (1 : ℝ)..2, ρ (pt1 t) * (2 * (b - t) * (h 1) 0)) := by
      have hp0 : p₀ h = (h 0) 0 := rfl
      have hp1 : p₁ h = (h 1) 0 := rfl
      simp only [D, add_apply, smul_apply, smul_eq_mul, hp0, hp1, c₀, c₁]
      have hmul : ∀ u v c d : ℝ,
          (2 * ∫ t in u..v, ρ (pt1 t) * (c - t)) * d =
            ∫ t in u..v, ρ (pt1 t) * (2 * (c - t) * d) := fun u v c d ↦ by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hmul 0 1 a ((h 0) 0), hmul 1 2 b ((h 1) 0)]
    have hg_cont : ∀ w, Continuous (g w) := fun w ↦
      ((continuous_id.sub continuous_const).pow 2).min
        ((continuous_id.sub continuous_const).pow 2)
    have hint_g : ∀ w u v, IntervalIntegrable (fun t ↦ ρ (pt1 t) * g w t) volume u v :=
      fun w u v ↦ (hr_cont.mul (hg_cont w)).intervalIntegrable u v
    have hint_lin : ∀ u v c dc : ℝ, IntervalIntegrable
        (fun t ↦ ρ (pt1 t) * (2 * (c - t) * dc)) volume u v := fun u v c dc ↦
      (hr_cont.mul ((continuous_const.mul (continuous_const.sub continuous_id)).mul
        continuous_const)).intervalIntegrable u v
    have hsplit_Φ : ∀ w, Φ₂ w =
        (∫ t in (0 : ℝ)..1, ρ (pt1 t) * g w t) +
        (∫ t in (1 : ℝ)..2, ρ (pt1 t) * g w t) := fun w ↦ by
      rw [hΦ_eq w]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_g w 0 1) (hint_g w 1 2)).symm
    let F₀ : ℝ → ℝ := fun t ↦ ρ (pt1 t) * (g (y + h) t - g y t - 2 * (a - t) * (h 0) 0)
    let F₁ : ℝ → ℝ := fun t ↦ ρ (pt1 t) * (g (y + h) t - g y t - 2 * (b - t) * (h 1) 0)
    have hdiff_split : Φ₂ (y + h) - Φ₂ y - D h =
        (∫ t in (0 : ℝ)..1, F₀ t) + (∫ t in (1 : ℝ)..2, F₁ t) := by
      have hsub_int : ∀ u v c dc : ℝ,
          (∫ t in u..v, ρ (pt1 t) * g (y + h) t) - (∫ t in u..v, ρ (pt1 t) * g y t) -
            (∫ t in u..v, ρ (pt1 t) * (2 * (c - t) * dc)) =
            ∫ t in u..v, ρ (pt1 t) * (g (y + h) t - g y t - 2 * (c - t) * dc) :=
        fun u v c dc ↦ by
          rw [← intervalIntegral.integral_sub (hint_g (y + h) u v) (hint_g y u v),
            ← intervalIntegral.integral_sub ((hint_g (y + h) u v).sub (hint_g y u v))
              (hint_lin u v c dc)]
          exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hsplit_Φ (y + h), hsplit_Φ y, hDh_eq]
      have h0 : _ = ∫ t in (0 : ℝ)..1, F₀ t := hsub_int 0 1 a ((h 0) 0)
      have h1 : _ = ∫ t in (1 : ℝ)..2, F₁ t := hsub_int 1 2 b ((h 1) 0)
      linarith
    let mlo : ℝ := 1 - ‖h‖
    let mhi : ℝ := 1 + ‖h‖
    have h0_mlo : 0 ≤ mlo := by linarith
    have hmlo_1 : mlo ≤ 1 := by linarith [norm_nonneg h]
    have h1_mhi : 1 ≤ mhi := by linarith [norm_nonneg h]
    have hmhi_2 : mhi ≤ 2 := by linarith
    have hint_F₀ : IntervalIntegrable F₀ volume 0 1 :=
      (hr_cont.mul (((hg_cont (y + h)).sub (hg_cont y)).sub
        ((continuous_const.mul (continuous_const.sub continuous_id)).mul
          continuous_const))).intervalIntegrable 0 1
    have hint_F₁ : IntervalIntegrable F₁ volume 1 2 :=
      (hr_cont.mul (((hg_cont (y + h)).sub (hg_cont y)).sub
        ((continuous_const.mul (continuous_const.sub continuous_id)).mul
          continuous_const))).intervalIntegrable 1 2
    have hF₀_split : ∫ t in (0 : ℝ)..1, F₀ t =
        (∫ t in (0 : ℝ)..mlo, F₀ t) + (∫ t in mlo..1, F₀ t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_F₀.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨h0_mlo, hmlo_1⟩))))
        (hint_F₀.mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨h0_mlo, hmlo_1⟩))))).symm
    have hF₁_split : ∫ t in (1 : ℝ)..2, F₁ t =
        (∫ t in (1 : ℝ)..mhi, F₁ t) + (∫ t in mhi..2, F₁ t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_F₁.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨h1_mhi, hmhi_2⟩))))
        (hint_F₁.mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨h1_mhi, hmhi_2⟩))))).symm
    have habs_mid_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |g (y + h) t - g y t| ≤ 5 * ‖h‖ := fun t ht ↦ by
      have hquad_bd : ∀ c d : ℝ, 0 ≤ c → c ≤ 2 → |d| ≤ ‖h‖ →
          |(t - (c + d)) ^ 2 - (t - c) ^ 2| ≤ 5 * ‖h‖ := fun c d hc0 hc2 hd ↦ by
        have htc : |t - c| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1, hc2], by linarith [ht.2, hc0]⟩
        have hfac : |d - 2 * (t - c)| ≤ 5 := by
          have h2tc : |2 * (t - c)| ≤ 4 := by
            rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
          exact (abs_sub _ _).trans (by linarith [hd.trans hh_le1])
        rw [show (t - (c + d)) ^ 2 - (t - c) ^ 2 = d * (d - 2 * (t - c)) by ring, abs_mul]
        exact (mul_le_mul hd hfac (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
      have hd0 : |((t - ((y + h) 0) 0) ^ 2) - ((t - (y 0) 0) ^ 2)| ≤ 5 * ‖h‖ := by
        simpa [Pi.add_apply, hy0_0] using hquad_bd a ((h 0) 0) ha0.le (by linarith) hh0_le
      have hd1 : |((t - ((y + h) 1) 0) ^ 2) - ((t - (y 1) 0) ^ 2)| ≤ 5 * ‖h‖ := by
        simpa [Pi.add_apply, hy1_0] using hquad_bd b ((h 1) 0) (by linarith) hb2.le hh1_le
      exact (min_sub_min_abs_le _ _ _ _).trans (max_le hd0 hd1)
    have hmid_piece : ∀ {u v : ℝ} (huv : u ≤ v) (hu0 : 0 ≤ u) (hv2 : v ≤ 2)
        (c dc : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hdc : |dc| ≤ ‖h‖)
        (F : ℝ → ℝ) (hF : ∀ t, F t = ρ (pt1 t) * (g (y + h) t - g y t - 2 * (c - t) * dc)),
        ‖∫ t in u..v, F t‖ ≤ Bρ * (9 * ‖h‖) * |v - u| :=
      fun huv hu0 hv2 c dc hc0 hc2 hdc F hF ↦ by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [Set.uIoc_of_le huv] at ht
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 2 := ⟨hu0.trans ht.1.le, ht.2.trans hv2⟩
        have hρ_bd : |ρ (pt1 t)| ≤ Bρ := by simpa [Real.norm_eq_abs] using hBρ t ht_Icc
        have htc : |t - c| ≤ 2 :=
          abs_le.mpr ⟨by linarith [ht_Icc.1, hc2], by linarith [ht_Icc.2, hc0]⟩
        have hlin : |2 * (c - t) * dc| ≤ 4 * ‖h‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sub_comm]
          exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htc (by norm_num))
            (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hdc (by norm_num))).trans_eq
            (by ring)
        have hdiff_bd : |g (y + h) t - g y t - 2 * (c - t) * dc| ≤ 9 * ‖h‖ :=
          (abs_sub _ _).trans ((add_le_add (habs_mid_bd t ht_Icc) hlin).trans_eq (by ring))
        rw [hF t, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hρ_bd hdiff_bd (abs_nonneg _) hBρ_nn
    have houter_bd : ∀ {u v c dc : ℝ}, u ≤ v → 0 ≤ u → v ≤ 2 → |v - u| ≤ 2 → |dc| ≤ ‖h‖ →
        (∀ t ∈ Set.Ioc u v,
          ρ (pt1 t) * (g (y + h) t - g y t - 2 * (c - t) * dc) = ρ (pt1 t) * dc ^ 2) →
        ‖∫ t in u..v, ρ (pt1 t) * (g (y + h) t - g y t - 2 * (c - t) * dc)‖ ≤
          2 * Bρ * ‖h‖ ^ 2 := fun {u v c dc} huv hu0 hv2 hlen hdc hF_eq ↦ by
      have hbd : ‖∫ t in u..v, ρ (pt1 t) * (g (y + h) t - g y t - 2 * (c - t) * dc)‖ ≤
          Bρ * ‖h‖ ^ 2 * |v - u| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [Set.uIoc_of_le huv] at ht
        have hρ_bd : |ρ (pt1 t)| ≤ Bρ := by
          simpa [Real.norm_eq_abs] using hBρ t ⟨hu0.trans ht.1.le, ht.2.trans hv2⟩
        rw [hF_eq t ht, Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul hρ_bd (pow_le_pow_left₀ (abs_nonneg _) hdc 2) (sq_nonneg _) hBρ_nn
      exact hbd.trans ((mul_le_mul_of_nonneg_left hlen
        (mul_nonneg hBρ_nn (sq_nonneg _))).trans_eq (by ring))
    have heq0 : ((y + h) 0) 0 = a + (h 0) 0 := by simp [hy0_0]
    have heq1 : ((y + h) 1) 0 = b + (h 1) 0 := by simp [hy1_0]
    have hgap : a + (h 0) 0 ≤ b + (h 1) 0 := by
      linarith [(abs_le.mp hh0_le).2, (abs_le.mp hh1_le).1]
    have hpiece1 : ‖∫ t in (0 : ℝ)..mlo, F₀ t‖ ≤ 2 * Bρ * ‖h‖ ^ 2 :=
      houter_bd h0_mlo le_rfl (by linarith) (by rw [sub_zero, abs_of_nonneg h0_mlo]; linarith)
        hh0_le fun t ht ↦ by
          have hy_v : g y t = (t - a) ^ 2 := by
            dsimp only [g]; rw [hy0_0, hy1_0]
            exact min_eq_left (sq_sub_le_sq_sub_of_le_mid hab.le (by linarith [ht.2, hmlo_1]))
          have hyh_v : g (y + h) t = (t - (a + (h 0) 0)) ^ 2 := by
            dsimp only [g]; rw [heq0, heq1]
            exact min_eq_left (sq_sub_le_sq_sub_of_le_mid hgap
              (by linarith [(abs_le.mp hh0_le).1, (abs_le.mp hh1_le).1, ht.2]))
          rw [hy_v, hyh_v]; ring
    have hpiece2 : ‖∫ t in mlo..1, F₀ t‖ ≤ Bρ * (9 * ‖h‖) * ‖h‖ := by
      have hm := hmid_piece hmlo_1 h0_mlo (by norm_num) a ((h 0) 0) ha0.le (by linarith) hh0_le
        F₀ (fun _ ↦ rfl)
      rwa [show (1 : ℝ) - mlo = ‖h‖ by dsimp only [mlo]; ring, abs_of_nonneg (norm_nonneg h)] at hm
    have hpiece3 : ‖∫ t in (1 : ℝ)..mhi, F₁ t‖ ≤ Bρ * (9 * ‖h‖) * ‖h‖ := by
      have hm := hmid_piece h1_mhi (by norm_num) hmhi_2 b ((h 1) 0) (by linarith) hb2.le hh1_le
        F₁ (fun _ ↦ rfl)
      rwa [show mhi - (1 : ℝ) = ‖h‖ by dsimp only [mhi]; ring, abs_of_nonneg (norm_nonneg h)] at hm
    have hpiece4 : ‖∫ t in mhi..2, F₁ t‖ ≤ 2 * Bρ * ‖h‖ ^ 2 :=
      houter_bd hmhi_2 (by linarith) le_rfl
        (by rw [abs_of_nonneg (sub_nonneg.mpr hmhi_2)]; linarith [norm_nonneg h])
        hh1_le fun t ht ↦ by
          have hy_v : g y t = (t - b) ^ 2 := by
            dsimp only [g]; rw [hy0_0, hy1_0]
            exact min_eq_right (sq_sub_le_sq_sub_of_mid_le hab.le (by linarith [ht.1, h1_mhi]))
          have hyh_v : g (y + h) t = (t - (b + (h 1) 0)) ^ 2 := by
            dsimp only [g]; rw [heq0, heq1]
            exact min_eq_right (sq_sub_le_sq_sub_of_mid_le hgap
              (by linarith [(abs_le.mp hh0_le).2, (abs_le.mp hh1_le).2, ht.1]))
          rw [hy_v, hyh_v]; ring
    calc ‖Φ₂ (y + h) - Φ₂ y - D h‖
        = ‖(∫ t in (0 : ℝ)..mlo, F₀ t) + (∫ t in mlo..1, F₀ t) +
            ((∫ t in (1 : ℝ)..mhi, F₁ t) + (∫ t in mhi..2, F₁ t))‖ := by
          rw [hdiff_split, hF₀_split, hF₁_split]
      _ ≤ ‖∫ t in (0 : ℝ)..mlo, F₀ t‖ + ‖∫ t in mlo..1, F₀ t‖ +
            (‖∫ t in (1 : ℝ)..mhi, F₁ t‖ + ‖∫ t in mhi..2, F₁ t‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ K₀ * ‖h‖ ^ 2 := by
          have hsum := add_le_add (add_le_add hpiece1 hpiece2) (add_le_add hpiece3 hpiece4)
          dsimp only [K₀] at *; nlinarith [sq_nonneg ‖h‖]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (lt_min hδ₀_pos (div_pos hε hK₀_pos))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt : ‖h‖ < δ₀ := hh.trans_le (min_le_left _ _)
  have hh_eps : ‖h‖ < ε / K₀ := hh.trans_le (min_le_right _ _)
  calc ‖Φ₂ (y + h) - Φ₂ y - D h‖ ≤ K₀ * ‖h‖ ^ 2 := hbound h hh_lt
    _ = (K₀ * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right
          ((mul_comm K₀ ‖h‖).trans_lt ((lt_div_iff₀ hK₀_pos).mp hh_eps)).le (norm_nonneg h)

end OneDimHelpers

section Remark22Discrepancy

/-- Remark 2.2 $L^1$ vs. $L^2$ centroid discrepancy on `V = {x | x 0 ∈ [0, 1]}` with smooth
strictly positive probability density `ρ(x) = 1/2 + x 0`: the Euclidean center of mass `ybar = 7/12`
uniquely minimizes `z ↦ ∫ x in V, ‖z - x‖^2 d(densityMeasure V ρ)`, yet `z₀ = 3/5 ∈ V` achieves a
strictly smaller $L^1$ integral `353/1500 < 1225/5184`. -/
theorem euclidean_center_of_mass_not_l1_centroid :
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 / 2 + x 0
    let ybar : EuclideanSpace ℝ (Fin 1) :=
      ((densityMeasure V ρ).real V)⁻¹ • ∫ x in V, x ∂(densityMeasure V ρ)
    let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (3 / 5 : ℝ)
    ContDiff ℝ (⊤ : WithTop ℕ∞) ρ ∧
      (∀ x ∈ V, 0 < ρ x) ∧
      (densityMeasure V ρ).real V = 1 ∧
      ybar 0 = 7 / 12 ∧
      ybar ∈ V ∧
      z₀ ∈ V ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), z ≠ ybar →
        ∫ x in V, ‖ybar - x‖ ^ 2 ∂(densityMeasure V ρ) <
          ∫ x in V, ‖z - x‖ ^ 2 ∂(densityMeasure V ρ)) ∧
      ∫ x in V, ‖z₀ - x‖ ∂(densityMeasure V ρ) <
        ∫ x in V, ‖ybar - x‖ ∂(densityMeasure V ρ) := by
  intro V ρ ybar z₀
  have hV_meas : MeasurableSet V := measurableSet_icc_1d 0 1
  have hρ_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) ρ := contDiff_const.add contDiff_pt1_coord0
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  have hρ_pos : ∀ x ∈ V, 0 < ρ x := fun x hx ↦ by change 0 < 1 / 2 + x 0; linarith [hx.1]
  have hρ_nn : ∀ x ∈ V, 0 ≤ ρ x := fun x hx ↦ (hρ_pos x hx).le
  have hmass : (densityMeasure V ρ).real V = 1 := by
    rw [densityMeasure_real_1d zero_le_one Subset.rfl rfl hρ_cont hρ_nn]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * s ^ 2) (1 / 2 + t) t := fun t _ ↦
      ((hasDerivAt_const_mul (1 / 2 : ℝ)).add
        ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
    have hftc : ∫ t in (0 : ℝ)..1, (1 / 2 + t) = 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.add continuous_id).intervalIntegrable 0 1)]
      norm_num
    simpa [ρ, pt1] using hftc
  have hybar0 : ybar 0 = 7 / 12 := by
    dsimp only [ybar]
    rw [hmass, inv_one, one_smul,
      setIntegral_vec1_coord0 zero_le_one Subset.rfl rfl hρ_cont hρ_nn]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2 + (1 / 3 : ℝ) * s ^ 3)
          ((1 / 2 + t) * t) t := fun t _ ↦
      (((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)).add
        ((hasDerivAt_pow 3 t).const_mul (1 / 3 : ℝ))).congr_deriv (by ring)
    have hftc : ∫ t in (0 : ℝ)..1, (1 / 2 + t) * t = 7 / 12 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_const.add continuous_id).mul continuous_id).intervalIntegrable 0 1)]
      norm_num
    simpa [ρ, pt1] using hftc
  have hybarV : ybar ∈ V := by change ybar 0 ∈ Set.Icc (0 : ℝ) 1; rw [hybar0]; norm_num
  have hz₀V : z₀ ∈ V := by change z₀ 0 ∈ Set.Icc (0 : ℝ) 1; norm_num
  have hl2_strict : ∀ z : EuclideanSpace ℝ (Fin 1), z ≠ ybar →
      ∫ x in V, ‖ybar - x‖ ^ 2 ∂(densityMeasure V ρ) <
        ∫ x in V, ‖z - x‖ ^ 2 ∂(densityMeasure V ρ) := fun z hzy ↦ by
    have hid_int := integrableOn_icc_1d zero_le_one Subset.rfl (rfl : V = _) hρ_cont hρ_nn
      continuous_id
    have hsq_int : ∀ w : EuclideanSpace ℝ (Fin 1),
        IntegrableOn (fun x ↦ ‖w - x‖ ^ 2) V (densityMeasure V ρ) := fun w ↦
      integrableOn_icc_1d zero_le_one Subset.rfl rfl hρ_cont hρ_nn
        ((continuous_const.sub continuous_id).norm.pow 2)
    have horth := euclidean_centroid_eq_center_of_mass hV_meas (by linarith [hmass])
      hid_int hsq_int z
    dsimp only at horth
    have hdist_eq : ∀ u x : EuclideanSpace ℝ (Fin 1),
        geodesicDist euclideanControlField u x ^ 2 = ‖u - x‖ ^ 2 := fun u x ↦ by
      rw [(geodesicDist_euclidean u x).1, dist_eq_norm]
    simp_rw [hdist_eq] at horth
    have hpos_term : 0 < (densityMeasure V ρ).real V * ‖z - ybar‖ ^ 2 :=
      mul_pos (by linarith [hmass]) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzy)) 2)
    change ∫ x in V, ‖ybar - x‖ ^ 2 ∂(densityMeasure V ρ) <
      ∫ x in V, ‖z - x‖ ^ 2 ∂(densityMeasure V ρ)
    linarith
  have hl1_eval : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..1, (1 / 2 + t) * |z - t| =
        ((z / 2) * z + ((z - 1 / 2) / 2) * z ^ 2 - (1 / 3) * z ^ 3) +
        (-((z / 2) * 1 + ((z - 1 / 2) / 2) * 1 ^ 2 - (1 / 3) * 1 ^ 3) +
          ((z / 2) * z + ((z - 1 / 2) / 2) * z ^ 2 - (1 / 3) * z ^ 3)) := fun z hz ↦ by
    let F : ℝ → ℝ := fun s ↦ (z / 2) * s + ((z - 1 / 2) / 2) * s ^ 2 - (1 / 3) * s ^ 3
    have hderiv : ∀ s : ℝ, HasDerivAt F ((1 / 2 + s) * (z - s)) s := fun s ↦
      (((hasDerivAt_const_mul (z / 2)).add
        ((hasDerivAt_pow 2 s).const_mul ((z - 1 / 2) / 2))).sub
        ((hasDerivAt_pow 3 s).const_mul (1 / 3 : ℝ))).congr_deriv (by ring)
    have hint_f : ∀ u v : ℝ,
        IntervalIntegrable (fun s ↦ (1 / 2 + s) * (z - s)) volume u v := fun u v ↦
      ((continuous_const.add continuous_id).mul (continuous_const.sub continuous_id)
        ).intervalIntegrable u v
    have hleft : ∫ t in (0 : ℝ)..z, (1 / 2 + t) * (z - t) = F z := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) (hint_f 0 z)]
      simp [F]
    have hright : ∫ t in z..1, (1 / 2 + t) * (t - z) = -F 1 + F z := by
      have hneg : ∫ t in z..1, (1 / 2 + t) * (t - z) = -∫ t in z..1, (1 / 2 + t) * (z - t) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hneg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) (hint_f z 1)]
      ring
    exact intervalIntegral_abs_sub_poly hz.1 hz.2 (continuous_const.add continuous_id) hleft hright
  have hl1_lt : ∫ x in V, ‖z₀ - x‖ ∂(densityMeasure V ρ) <
      ∫ x in V, ‖ybar - x‖ ∂(densityMeasure V ρ) := by
    have hInt_z₀ : ∫ x in V, ‖z₀ - x‖ ∂(densityMeasure V ρ) = 353 / 1500 := by
      rw [setIntegral_densityMeasure_1d zero_le_one Subset.rfl rfl hρ_cont hρ_nn]
      have hcongr : ∫ t in (0 : ℝ)..1, ρ (pt1 t) * ‖z₀ - pt1 t‖ =
          ∫ t in (0 : ℝ)..1, (1 / 2 + t) * |(3 / 5 : ℝ) - t| :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [norm_sub_pt1, pt1_apply]; rfl
      rw [hcongr, hl1_eval (3 / 5) ⟨by norm_num, by norm_num⟩]; norm_num
    have hInt_ybar : ∫ x in V, ‖ybar - x‖ ∂(densityMeasure V ρ) = 1225 / 5184 := by
      rw [setIntegral_densityMeasure_1d zero_le_one Subset.rfl rfl hρ_cont hρ_nn]
      have hcongr : ∫ t in (0 : ℝ)..1, ρ (pt1 t) * ‖ybar - pt1 t‖ =
          ∫ t in (0 : ℝ)..1, (1 / 2 + t) * |(7 / 12 : ℝ) - t| :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [norm_sub_pt1, pt1_apply, hybar0]; rfl
      rw [hcongr, hl1_eval (7 / 12) ⟨by norm_num, by norm_num⟩]; norm_num
    rw [hInt_z₀, hInt_ybar]; norm_num
  exact ⟨hρ_smooth, hρ_pos, hmass, hybar0, hybarV, hz₀V, hl2_strict, hl1_lt⟩

end Remark22Discrepancy

end Papers.arxiv_2106_10663
