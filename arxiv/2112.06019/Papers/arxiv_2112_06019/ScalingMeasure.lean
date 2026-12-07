/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Steinke, "Inequalities for
   $\mathrm{BV}^{\mathbb{A}} $-Functions", arXiv:2112.06019 (v1),
   https://arxiv.org/abs/2112.06019. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OperatorBV.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Papers.arxiv_2112_06019.Defs
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Affine Rescaling Helpers for Measures, $L^1$, and $|\mathbb{A} u|$ (`arXiv:2112.06019v1`)

This module supplies the affine change-of-variables infrastructure used in `BallScaling.lean` for
the Section 3.3 scaling remark following Theorem 8 (lines 822--824) of Pascal Steinke's
*Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019v1`):

1. The scaling-and-translation homeomorphism `scaleShift x₀ hr : E ≃ₜ E` ($y \mapsto x_0 + r y$)
   and its action on balls, spheres, Lebesgue measure, and $\mathcal{H}^{d-1}$ surface measure.
2. Bounded linear pullback/pushforward maps `pullbackLp1CLM` on $L^1$ spaces when
   $\mu = c \cdot \mu_0 \circ e^{-1}$.
3. Chain-rule transformation formulas for $\mathbb{A}$ and exact scaling
   $|\mathbb{A} u|(B(x_0, r)) = r^{d-1} |\mathbb{A}(u \circ e)|(B(0, 1))$
   (`aTotalVariationOn_comp_scaleShift`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

section AffineScalingAndMeasures

/-- Affine scaling-and-translation homeomorphism $y \mapsto x_0 + r y$ mapping the unit ball
$B(0, 1)$ onto $B(x_0, r)$. -/
@[expose] def scaleShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 < r) : E ≃ₜ E where
  toFun y := x₀ + r • y
  invFun x := r⁻¹ • (x - x₀)
  left_inv y := by simp [hr.ne']
  right_inv x := by simp [smul_smul, hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem scaleShift_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 < r) (y : E) : scaleShift x₀ hr y = x₀ + r • y := rfl

theorem scaleShift_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 < r) (x : E) :
    (scaleShift x₀ hr).symm x = r⁻¹ • (x - x₀) := rfl

theorem scaleShift_mem_ball_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 < r) (y : E) :
    scaleShift x₀ hr y ∈ Metric.ball x₀ r ↔ y ∈ Metric.ball (0 : E) 1 := by
  rw [scaleShift_apply, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_zero_right,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mul_lt_iff_lt_one_right hr]

theorem scaleShift_image_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    scaleShift x₀ hr '' Metric.ball (0 : E) 1 = Metric.ball x₀ r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (scaleShift_mem_ball_iff x₀ hr y).mpr hy
  · intro hx
    refine ⟨(scaleShift x₀ hr).symm x, ?_, (scaleShift x₀ hr).apply_symm_apply x⟩
    rw [← scaleShift_mem_ball_iff x₀ hr, (scaleShift x₀ hr).apply_symm_apply x]
    exact hx

theorem scaleShift_image_closure_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    scaleShift x₀ hr '' closure (Metric.ball (0 : E) 1) = closure (Metric.ball x₀ r) := by
  rw [(scaleShift x₀ hr).image_closure, scaleShift_image_ball x₀ hr]

theorem volume_restrict_ball_eq_smul_map {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (volume.restrict (Metric.ball x₀ r) : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (r ^ d) •
        ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).map
          (scaleShift x₀ hr)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := scaleShift x₀ hr
  let τ : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.constVAdd ℝ E x₀
  ext s hs
  rw [smul_apply, smul_eq_mul, Measure.map_apply e.continuous.measurable hs,
    Measure.restrict_apply hs, Measure.restrict_apply (e.continuous.measurable hs)]
  have hpre : e ⁻¹' s ∩ Metric.ball (0 : E) 1 = e ⁻¹' (s ∩ Metric.ball x₀ r) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    rw [scaleShift_mem_ball_iff x₀ hr y]
  rw [hpre]
  have hvol_pre : volume (e ⁻¹' (s ∩ Metric.ball x₀ r)) =
      ∫⁻ y, (s ∩ Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • y) ∂volume := by
    have hms : MeasurableSet (s ∩ Metric.ball x₀ r) := hs.inter measurableSet_ball
    exact (lintegral_indicator_one (e.continuous.measurable hms)).symm
  rw [hvol_pre, Measure.lintegral_comp_smul volume
    (fun z ↦ (s ∩ Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + z)) hr.ne',
    finrank_euclideanSpace_fin]
  have htrans : ∫⁻ y, (s ∩ Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + y) ∂volume =
      ∫⁻ x, (s ∩ Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume := by
    have hcomp := τ.measurePreserving.lintegral_comp_emb τ.toHomeomorph.measurableEmbedding
      ((s ∩ Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ≥0∞)))
    have hτ (y : E) : τ y = x₀ + y := rfl
    simpa [hτ] using hcomp
  rw [htrans, show (s ∩ Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
      (s ∩ Metric.ball x₀ r).indicator 1 from rfl,
    lintegral_indicator_one (hs.inter measurableSet_ball),
    abs_of_pos (inv_pos.mpr (pow_pos hr d)), ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_pos hr d).le, mul_inv_cancel₀ (pow_pos hr d).ne',
    ENNReal.ofReal_one, one_mul]

theorem sphere_measure_eq_smul_map {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere x₀ r) =
      ENNReal.ofReal (r ^ (d - 1)) •
        (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere 0 1)).map
          (scaleShift x₀ hr)) := by
  have h := TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map (d - 1) x₀ hr
  change (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere x₀ r) =
    ENNReal.ofReal (r ^ (d - 1)) •
      (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere 0 1)).map
        (fun u ↦ x₀ + r • u))
  rwa [ENNReal.ofReal_pow hr.le (d - 1)]

theorem sphere_measure_zero_one_eq_smul_map {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere 0 1) =
      ENNReal.ofReal (r ^ (d - 1))⁻¹ •
        (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere x₀ r)).map
          (scaleShift x₀ hr).symm) := by
  let e := scaleShift x₀ hr
  have h1 := congrArg (Measure.map e.symm) (sphere_measure_eq_smul_map x₀ hr)
  rw [Measure.map_smul _ e.symm.continuous.measurable.aemeasurable,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable] at h1
  have hid : e.symm ∘ e = id := funext fun y ↦ e.symm_apply_apply y
  rw [hid, Measure.map_id] at h1
  have h2 := congrArg (ENNReal.ofReal (r ^ (d - 1))⁻¹ • ·) h1.symm
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hr (d - 1)).le),
    inv_mul_cancel₀ (pow_pos hr (d - 1)).ne', ENNReal.ofReal_one, one_smul] at h2
  exact h2

end AffineScalingAndMeasures

section GenericLpPullback

private lemma ae_smul_measure_ennreal_iff {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {c : ℝ≥0∞} (hc0 : c ≠ 0) {p : E → Prop} :
    (∀ᵐ x ∂(c • μ), p x) ↔ ∀ᵐ x ∂μ, p x := by
  simp [ae_iff, hc0]

theorem memLp_one_comp_of_measure_eq_smul_map {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {μ₀ μ : Measure E} {e : E ≃ₜ E} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hmap : μ = c • μ₀.map e) {f : E → F} (hf : MemLp f 1 μ) :
    MemLp (fun y ↦ f (e y)) 1 μ₀ := by
  have hel_eq : eLpNorm f 1 μ = c * eLpNorm (fun y ↦ f (e y)) 1 μ₀ := by
    rw [hmap, eLpNorm_smul_measure_of_ne_zero hc0, e.measurableEmbedding.eLpNorm_map_measure]
    simp [ENNReal.toReal_one, ENNReal.rpow_one]
    rfl
  change eLpNorm (fun y ↦ f (e y)) 1 μ₀ < ⊤
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have h1 := hf.eLpNorm_lt_top
  rw [hel_eq, htop, ENNReal.mul_top hc0] at h1
  exact lt_irrefl ⊤ h1

theorem norm_toLp_comp_of_measure_eq_smul_map {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {μ₀ μ : Measure E} {e : E ≃ₜ E} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : μ = c • μ₀.map e) (w : Lp F 1 μ) :
    ‖MemLp.toLp (fun y ↦ (w : E → F) (e y))
      (memLp_one_comp_of_measure_eq_smul_map hc0 hmap (Lp.memLp w))‖ =
      c.toReal⁻¹ * ‖w‖ := by
  have hw := memLp_one_comp_of_measure_eq_smul_map hc0 hmap (Lp.memLp w)
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hw)]
  let f : E → F := (w : E → F)
  have hel_eq : eLpNorm f 1 μ = c * eLpNorm (fun y ↦ f (e y)) 1 μ₀ := by
    rw [hmap, eLpNorm_smul_measure_of_ne_zero hc0, e.measurableEmbedding.eLpNorm_map_measure]
    simp [ENNReal.toReal_one, ENNReal.rpow_one]
    rfl
  have hel' : (eLpNorm (w : E → F) 1 μ).toReal =
      c.toReal * (eLpNorm (fun y ↦ (w : E → F) (e y)) 1 μ₀).toReal := by
    rw [← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hel_eq
  rw [hel']
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]

/-- Bounded linear $L^1$-pullback along a homeomorphism `e` satisfying `μ = c • μ₀.map e`. -/
def pullbackLp1CLM {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ₀ μ : Measure E} (e : E ≃ₜ E) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : μ = c • μ₀.map e) : Lp F 1 μ →L[ℝ] Lp F 1 μ₀ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ MemLp.toLp (fun y ↦ (w : E → F) (e y))
        (memLp_one_comp_of_measure_eq_smul_map hc0 hmap (Lp.memLp w))
      map_add' := fun u v ↦ by
        apply Lp.ext
        have hae : (fun y ↦ ((u + v : Lp F 1 μ) : E → F) (e y)) =ᵐ[μ₀]
            fun y ↦ (u : E → F) (e y) + (v : E → F) (e y) := by
          have hadd : (fun x ↦ ((u + v : Lp F 1 μ) : E → F) x) =ᵐ[c • μ₀.map e]
              fun x ↦ (u : E → F) x + (v : E → F) x := by
            rw [← hmap]; exact Lp.coeFn_add u v
          have h1 := (ae_smul_measure_ennreal_iff hc0).mp hadd
          exact (e.measurableEmbedding.ae_map_iff.mp h1).mono fun y hy ↦ hy
        exact (MemLp.coeFn_toLp _).trans
          (hae.trans ((MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm |>.trans
            (Lp.coeFn_add _ _).symm))
      map_smul' := fun a w ↦ by
        apply Lp.ext
        have hae : (fun y ↦ ((a • w : Lp F 1 μ) : E → F) (e y)) =ᵐ[μ₀]
            fun y ↦ a • (w : E → F) (e y) := by
          have hsm : (fun x ↦ ((a • w : Lp F 1 μ) : E → F) x) =ᵐ[c • μ₀.map e]
              fun x ↦ a • (w : E → F) x := by
            rw [← hmap]; exact Lp.coeFn_smul a w
          have h1 := (ae_smul_measure_ennreal_iff hc0).mp hsm
          exact (e.measurableEmbedding.ae_map_iff.mp h1).mono fun y hy ↦ hy
        exact (MemLp.coeFn_toLp _).trans
          (hae.trans (((MemLp.coeFn_toLp _).symm.const_smul a).trans
            (Lp.coeFn_smul a _).symm)) }
    c.toReal⁻¹
    (fun w ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_toLp_comp_of_measure_eq_smul_map hc0 hct hmap w).le)

theorem norm_pullbackLp1CLM {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ₀ μ : Measure E} (e : E ≃ₜ E) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : μ = c • μ₀.map e) (w : Lp F 1 μ) :
    ‖pullbackLp1CLM e hc0 hct hmap w‖ = c.toReal⁻¹ * ‖w‖ :=
  norm_toLp_comp_of_measure_eq_smul_map hc0 hct hmap w

theorem coeFn_pullbackLp1CLM {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ₀ μ : Measure E} (e : E ≃ₜ E) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : μ = c • μ₀.map e) (w : Lp F 1 μ) :
    (pullbackLp1CLM e hc0 hct hmap w : E → F) =ᵐ[μ₀] fun y ↦ (w : E → F) (e y) := by
  dsimp only [pullbackLp1CLM]
  exact MemLp.coeFn_toLp (memLp_one_comp_of_measure_eq_smul_map hc0 hmap (Lp.memLp w))

theorem coeFn_pullbackLp1CLM_ae_eq {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ₀ μ : Measure E} (e : E ≃ₜ E) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : μ = c • μ₀.map e) (w : Lp F 1 μ) {f : E → F} (hw : (w : E → F) =ᵐ[μ] f) :
    (pullbackLp1CLM e hc0 hct hmap w : E → F) =ᵐ[μ₀] fun y ↦ f (e y) := by
  have hw' : (w : E → F) =ᵐ[c • μ₀.map e] f := by rw [← hmap]; exact hw
  have h1 : (w : E → F) =ᵐ[μ₀.map e] f := (ae_smul_measure_ennreal_iff hc0).mp hw'
  have h2 : (fun y ↦ (w : E → F) (e y)) =ᵐ[μ₀] fun y ↦ f (e y) :=
    e.measurableEmbedding.ae_map_iff.mp h1
  exact (coeFn_pullbackLp1CLM e hc0 hct hmap w).trans h2

theorem pullbackLp1CLM_symm_comp {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ₀ μ : Measure E} (e : E ≃ₜ E) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : μ = c • μ₀.map e) (hmap' : μ₀ = c⁻¹ • μ.map e.symm) (w : Lp F 1 μ) :
    pullbackLp1CLM e.symm (ENNReal.inv_ne_zero.mpr hct) (ENNReal.inv_ne_top.mpr hc0) hmap'
      (pullbackLp1CLM e hc0 hct hmap w) = w := by
  apply Lp.ext
  have h1 := coeFn_pullbackLp1CLM e.symm (ENNReal.inv_ne_zero.mpr hct)
    (ENNReal.inv_ne_top.mpr hc0) hmap' (pullbackLp1CLM e hc0 hct hmap w)
  have h2 := coeFn_pullbackLp1CLM e hc0 hct hmap w
  have h2' : (fun y ↦ (pullbackLp1CLM e hc0 hct hmap w : E → F) y) =ᵐ[c⁻¹ • μ.map e.symm]
      fun y ↦ (w : E → F) (e y) := by
    rw [← hmap']; exact h2
  have h3 : (fun y ↦ (pullbackLp1CLM e hc0 hct hmap w : E → F) y) =ᵐ[μ.map e.symm]
      fun y ↦ (w : E → F) (e y) :=
    (ae_smul_measure_ennreal_iff (ENNReal.inv_ne_zero.mpr hct)).mp h2'
  have h4 : (fun x ↦ (pullbackLp1CLM e hc0 hct hmap w : E → F) (e.symm x)) =ᵐ[μ]
      fun x ↦ (w : E → F) (e (e.symm x)) :=
    e.symm.measurableEmbedding.ae_map_iff.mp h3
  filter_upwards [h1, h4] with x hx1 hx4
  rw [hx1, hx4, e.apply_symm_apply]

end GenericLpPullback

section TotalVariationScaling

theorem firstOrderApply_comp_scaleShift_symm {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : E →L[ℝ] (V →L[ℝ] W)) (x₀ : E) {r : ℝ} (hr : 0 < r)
    {φ₀ : E → V} (hφ₀ : ContDiff ℝ 1 φ₀) (y : E) :
    firstOrderApply A (fun x ↦ φ₀ ((scaleShift x₀ hr).symm x)) (scaleShift x₀ hr y) =
      r⁻¹ • firstOrderApply A φ₀ y := by
  let e := scaleShift x₀ hr
  have hsymm_fd (x : E) : HasFDerivAt e.symm (r⁻¹ • ContinuousLinearMap.id ℝ E) x := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const x₀ x)).const_smul r⁻¹
    have heq : (e.symm : E → E) = r⁻¹ • (id - fun _ : E ↦ x₀) := rfl
    rw [heq]
    simpa [sub_zero] using h1
  have hcomp_fd : HasFDerivAt (fun x ↦ φ₀ (e.symm x))
      ((fderiv ℝ φ₀ y).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) (e y) := by
    have hφ_at : HasFDerivAt φ₀ (fderiv ℝ φ₀ y) (e.symm (e y)) := by
      rw [e.symm_apply_apply]
      exact (hφ₀.differentiable one_ne_zero y).hasFDerivAt
    simpa [Function.comp_def, e.symm_apply_apply] using hφ_at.comp (e y) (hsymm_fd (e y))
  have hfd_eq : fderiv ℝ (fun x ↦ φ₀ (e.symm x)) (e y) =
      (fderiv ℝ φ₀ y).comp (r⁻¹ • ContinuousLinearMap.id ℝ E) :=
    hcomp_fd.fderiv
  rw [firstOrderApply_def, firstOrderApply_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfd_eq, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, map_smul]

theorem firstOrderApply_comp_scaleShift {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : E →L[ℝ] (V →L[ℝ] W)) (x₀ : E) {r : ℝ} (hr : 0 < r)
    {φ : E → V} (hφ : ContDiff ℝ 1 φ) (y : E) :
    firstOrderApply A (fun z ↦ φ (scaleShift x₀ hr z)) y =
      r • firstOrderApply A φ (scaleShift x₀ hr y) := by
  let e := scaleShift x₀ hr
  have he_fd : HasFDerivAt e (r • ContinuousLinearMap.id ℝ E) y := by
    have h1 := (hasFDerivAt_const x₀ y).add ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r)
    have heq : (e : E → E) = (fun _ : E ↦ x₀) + r • id := rfl
    rw [heq]
    simpa [zero_add] using h1
  have hcomp_fd : HasFDerivAt (fun z ↦ φ (e z))
      ((fderiv ℝ φ (e y)).comp (r • ContinuousLinearMap.id ℝ E)) y :=
    ((hφ.differentiable one_ne_zero (e y)).hasFDerivAt).comp y he_fd
  have hfd_eq : fderiv ℝ (fun z ↦ φ (e z)) y =
      (fderiv ℝ φ (e y)).comp (r • ContinuousLinearMap.id ℝ E) :=
    hcomp_fd.fderiv
  rw [firstOrderApply_def, firstOrderApply_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfd_eq, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, map_smul]

private def pushTestFun {d : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (φ₀ : 𝓓^{1}((⟨Metric.ball 0 1, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin d))), W)) :
    𝓓^{1}((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin d))), W) where
  toFun x := φ₀ ((scaleShift x₀ hr).symm x)
  contDiff' := by
    have hsm : ContDiff ℝ (1 : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • (x - x₀)) :=
      (contDiff_const (𝕜 := ℝ) (c := r⁻¹)).smul
        ((contDiff_id (𝕜 := ℝ)).sub (contDiff_const (𝕜 := ℝ) (c := x₀)))
    exact φ₀.contDiff.comp hsm
  hasCompactSupport' := by
    let e := scaleShift x₀ hr
    refine HasCompactSupport.of_support_subset_isCompact
      (φ₀.hasCompactSupport.isCompact.image e.continuous) fun x hx ↦ ?_
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    by_contra hnot
    exact hx (image_eq_zero_of_notMem_tsupport hnot)
  tsupport_subset' := by
    let e := scaleShift x₀ hr
    have hcl : IsClosed (e '' tsupport (φ₀ : EuclideanSpace ℝ (Fin d) → W)) :=
      (φ₀.hasCompactSupport.isCompact.image e.continuous).isClosed
    have hsub : Function.support (fun x ↦ φ₀ (e.symm x)) ⊆
        e '' tsupport (φ₀ : EuclideanSpace ℝ (Fin d) → W) := fun x hx ↦ by
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      by_contra hnot
      exact hx (image_eq_zero_of_notMem_tsupport hnot)
    refine (closure_minimal hsub hcl).trans ?_
    rintro x ⟨y, hy, rfl⟩
    exact (scaleShift_mem_ball_iff x₀ hr y).mpr (φ₀.tsupport_subset hy)

private def pullTestFun {d : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (φ : 𝓓^{1}((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin d))), W)) :
    𝓓^{1}((⟨Metric.ball 0 1, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin d))), W) where
  toFun y := φ (scaleShift x₀ hr y)
  contDiff' := by
    have hsm : ContDiff ℝ (1 : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ x₀ + r • y) :=
      (contDiff_const (𝕜 := ℝ) (c := x₀)).add
        ((contDiff_const (𝕜 := ℝ) (c := r)).smul (contDiff_id (𝕜 := ℝ)))
    exact φ.contDiff.comp hsm
  hasCompactSupport' := by
    let e := scaleShift x₀ hr
    refine HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.isCompact.image e.symm.continuous) fun y hy ↦ ?_
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    by_contra hnot
    exact hy (image_eq_zero_of_notMem_tsupport hnot)
  tsupport_subset' := by
    let e := scaleShift x₀ hr
    have hcl : IsClosed (e.symm '' tsupport (φ : EuclideanSpace ℝ (Fin d) → W)) :=
      (φ.hasCompactSupport.isCompact.image e.symm.continuous).isClosed
    have hsub : Function.support (fun y ↦ φ (e y)) ⊆
        e.symm '' tsupport (φ : EuclideanSpace ℝ (Fin d) → W) := fun y hy ↦ by
      refine ⟨e y, ?_, e.symm_apply_apply y⟩
      by_contra hnot
      exact hy (image_eq_zero_of_notMem_tsupport hnot)
    refine (closure_minimal hsub hcl).trans ?_
    rintro y ⟨x, hx, rfl⟩
    change e.symm x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    rw [← scaleShift_mem_ball_iff x₀ hr, e.apply_symm_apply]
    exact φ.tsupport_subset hx

private theorem volume_integral_eq_pow_mul_comp_scaleShift {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, g x ∂volume = (r ^ d) • ∫ y, g (scaleShift x₀ hr y) ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let τ : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.constVAdd ℝ E x₀
  have h1 : ∫ x, g x ∂volume = ∫ y, g (x₀ + y) ∂volume := by
    have hcomp := τ.measurePreserving.integral_comp τ.toHomeomorph.measurableEmbedding g
    have hτ (y : E) : τ y = x₀ + y := rfl
    simpa [hτ] using hcomp.symm
  have h2 := Measure.integral_comp_smul (volume : Measure E) (fun y ↦ g (x₀ + y)) r
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr d))] at h2
  have h3 := congrArg ((r ^ d) • ·) h2
  rw [smul_smul, mul_inv_cancel₀ (pow_pos hr d).ne', one_smul] at h3
  rw [h1]
  simpa [scaleShift_apply] using h3.symm

theorem aTotalVariationOn_comp_scaleShift {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hd : 0 < d) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin d) → V) :
    let Ω₀ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    aTotalVariationOn A volume Ω u =
      ENNReal.ofReal (r ^ (d - 1)) *
        aTotalVariationOn A volume Ω₀ (fun y ↦ u (scaleShift x₀ hr y)) := by
  intro Ω₀ Ω
  let e := scaleShift x₀ hr
  have hpow_mul_inv : r ^ d * r⁻¹ = r ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [hd1, pow_succ, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  apply le_antisymm
  · rw [aTotalVariationOn_le_iff]
    intro φ hφ
    let φ₀ := pullTestFun x₀ hr φ
    have hφ₀ : ∀ y, ‖φ₀ y‖ ≤ 1 := fun y ↦ hφ (e y)
    have hint_eq : ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂volume =
        r ^ (d - 1) *
          ∫ y, ⟪u (e y), firstOrderApply (adjointSymbolCLM A) φ₀ y⟫_ℝ ∂volume := by
      rw [volume_integral_eq_pow_mul_comp_scaleShift x₀ hr, smul_eq_mul]
      have hfd (y : EuclideanSpace ℝ (Fin d)) :
          firstOrderApply (adjointSymbolCLM A) φ (scaleShift x₀ hr y) =
            r⁻¹ • firstOrderApply (adjointSymbolCLM A) φ₀ y := by
        have h := firstOrderApply_comp_scaleShift (adjointSymbolCLM A) x₀ hr φ.contDiff y
        change firstOrderApply (adjointSymbolCLM A) φ₀ y =
          r • firstOrderApply (adjointSymbolCLM A) φ (scaleShift x₀ hr y) at h
        rw [h, inv_smul_smul₀ hr.ne']
      simp_rw [hfd, real_inner_smul_right, integral_const_mul, ← mul_assoc, hpow_mul_inv]
      rfl
    rw [hint_eq, ENNReal.ofReal_mul (pow_pos hr (d - 1)).le]
    exact mul_le_mul' le_rfl (ofReal_integral_le_aTotalVariationOn φ₀ hφ₀)
  · have hsub : aTotalVariationOn A volume Ω₀ (fun y ↦ u (e y)) ≤
        ENNReal.ofReal (r ^ (d - 1))⁻¹ * aTotalVariationOn A volume Ω u := by
      rw [aTotalVariationOn_le_iff]
      intro φ₀ hφ₀
      let φ := pushTestFun x₀ hr φ₀
      have hφ : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ hφ₀ (e.symm x)
      have hint_eq :
          ∫ y, ⟪u (e y), firstOrderApply (adjointSymbolCLM A) φ₀ y⟫_ℝ ∂volume =
            (r ^ (d - 1))⁻¹ *
              ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂volume := by
        have hLHS := volume_integral_eq_pow_mul_comp_scaleShift x₀ hr
          (fun x ↦ ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ)
        have hfd (y : EuclideanSpace ℝ (Fin d)) :
            firstOrderApply (adjointSymbolCLM A) φ (scaleShift x₀ hr y) =
              r⁻¹ • firstOrderApply (adjointSymbolCLM A) φ₀ y :=
          firstOrderApply_comp_scaleShift_symm (adjointSymbolCLM A) x₀ hr φ₀.contDiff y
        simp_rw [hfd, real_inner_smul_right, integral_const_mul] at hLHS
        rw [smul_eq_mul, ← mul_assoc, hpow_mul_inv] at hLHS
        rw [hLHS, inv_mul_cancel_left₀ (pow_pos hr (d - 1)).ne']
      rw [hint_eq, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hr (d - 1)).le)]
      exact mul_le_mul' le_rfl (ofReal_integral_le_aTotalVariationOn φ hφ)
    calc ENNReal.ofReal (r ^ (d - 1)) * aTotalVariationOn A volume Ω₀ (fun y ↦ u (e y))
        ≤ ENNReal.ofReal (r ^ (d - 1)) *
            (ENNReal.ofReal (r ^ (d - 1))⁻¹ * aTotalVariationOn A volume Ω u) :=
          mul_le_mul' le_rfl hsub
      _ = aTotalVariationOn A volume Ω u := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hr (d - 1)).le,
            mul_inv_cancel₀ (pow_pos hr (d - 1)).ne', ENNReal.ofReal_one, one_mul]

end TotalVariationScaling

end Papers.arxiv_2112_06019
