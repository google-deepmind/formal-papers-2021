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

public import Papers.arxiv_2112_06019.Defs
public import Papers.arxiv_2112_06019.TracePoincare

import Papers.arxiv_2112_06019.ScalingMeasure
import Papers.arxiv_2112_06019.ScalingNullspace

/-!
# Linear Radius Scaling for the Trace Poincaré Inequality on Balls (`arXiv:2112.06019`)

This module formalizes the scaling remark following Theorem 8 (lines 822--824) of Pascal Steinke's
*Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019`):

1. **Identity with the full boundary trace (`subdomainTraceCLM_self_eq_bvaFrontierTraceCLM`)**:
   when $\omega = \Omega$ and $\Gamma = \partial\Omega$, `subdomainTraceCLM` coincides with
   `bvaFrontierTraceCLM`.
2. **Equivariance of boundary traces and nullspace projections under `scaleShift`**:
   pulling back $u \in \mathrm{BV}^{\mathbb{A}}(B(x_0, r))$ along $y \mapsto x_0 + r y$ commutes
   with `bvaFrontierTraceCLM` and `hypersurfaceNullspaceProjectionL`.
3. **Linear radius scaling on balls (`ball_trace_poincare_linear_scaling`)**: for $d \ge 1$ and
   $\mathbb{C}$-elliptic $\mathbb{A}$, there exists $C_1 > 0$ depending only on $d$ and $\mathbb{A}$
   such that on every ball $\Omega = B(x_0, r)$ ($r > 0$) with $\Gamma = \partial\Omega$,
   $$\|u - \Pi_{\partial B(x_0, r)} \mathrm{tr}(u)\|_{L^1(B(x_0, r))} \le
     (C_1 r) \, |\mathbb{A} u|(B(x_0, r)).$$
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

section BallTraceScaling

/-- When $\omega = \Omega$ and $\Gamma = \partial\Omega$, `subdomainTraceCLM` coincides with
`bvaFrontierTraceCLM`. -/
theorem subdomainTraceCLM_self_eq_bvaFrontierTraceCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩω : MeasureTheory.IsBoundedLipschitzDomain (↑(Ω ⊓ Ω) : Set (EuclideanSpace ℝ (Fin d))))
    (hΓsub : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      frontier (↑(Ω ⊓ Ω) : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVAOn A Ω) :
    subdomainTraceCLM hA hΩω hΓsub u = bvaFrontierTraceCLM hA hΩ u := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq_fn : (subdomainTraceCLM hA hΩω hΓsub : BVAOn A Ω → _) = bvaFrontierTraceCLM hA hΩ := by
    refine eq_bvaFrontierTraceCLM hA hΩ (fun v f hf hv ↦ ?_) (fun v v₀ hstrict ↦ ?_)
    · have hf' : ContinuousOn f (closure ((Ω ⊓ Ω : Opens E) : Set E)) := by rwa [inf_idem]
      have hv' : (v : E → V) =ᵐ[volume.restrict ((Ω ⊓ Ω : Opens E) : Set E)] f := by rwa [inf_idem]
      exact subdomainTraceCLM_ae_eq_of_continuousOn hA hΩω hΓsub hf' hv'
    · rcases (strictTendstoBVA_iff A volume Ω _ _ atTop).mp hstrict with ⟨hL1, htv⟩
      let v_sub (n : ℕ) : BVAOn A (Ω ⊓ Ω) := BVA.restrictL (inf_le_left : Ω ⊓ Ω ≤ Ω) (v n)
      let v₀_sub : BVAOn A (Ω ⊓ Ω) := BVA.restrictL (inf_le_left : Ω ⊓ Ω ≤ Ω) v₀
      have hv_ae (n : ℕ) : (v_sub n : E → V) =ᵐ[volume.restrict ((Ω ⊓ Ω : Opens E) : Set E)]
          (v n : E → V) := BVA.coeFn_restrictL (inf_le_left : Ω ⊓ Ω ≤ Ω) (v n)
      have hv₀_ae : (v₀_sub : E → V) =ᵐ[volume.restrict ((Ω ⊓ Ω : Opens E) : Set E)]
          (v₀ : E → V) := BVA.coeFn_restrictL (inf_le_left : Ω ⊓ Ω ≤ Ω) v₀
      have hL1' : Tendsto (fun n ↦ ∫⁻ x in (Ω ⊓ Ω : Opens E),
          ‖(v_sub n : E → V) x - (v₀_sub : E → V) x‖ₑ ∂volume) atTop (𝓝 0) := by
        refine hL1.congr fun n ↦ ?_
        have h1 : (∫⁻ x in (Ω : Set E), ‖(v n : E → V) x - (v₀ : E → V) x‖ₑ ∂volume) =
            ∫⁻ x in ((Ω ⊓ Ω : Opens E) : Set E), ‖(v n : E → V) x - (v₀ : E → V) x‖ₑ ∂volume := by
          rw [inf_idem]
        rw [h1]
        exact lintegral_congr_ae (((hv_ae n).sub hv₀_ae).symm.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)
      have htv' : Tendsto (fun n ↦ aTotalVariationOn A volume (Ω ⊓ Ω) (v_sub n : E → V)) atTop
          (𝓝 (aTotalVariationOn A volume (Ω ⊓ Ω) (v₀_sub : E → V))) := by
        have h0 : aTotalVariationOn A volume (Ω ⊓ Ω) (v₀_sub : E → V) =
            aTotalVariationOn A volume Ω (v₀ : E → V) := by
          rw [aTotalVariationOn_congr_ae hv₀_ae, inf_idem]
        rw [h0]
        refine htv.congr fun n ↦ ?_
        rw [aTotalVariationOn_congr_ae (hv_ae n), inf_idem]
      have hstrict_sub : StrictTendstoBVA A volume (Ω ⊓ Ω)
          (fun n ↦ (v_sub n : E → V)) (v₀_sub : E → V) atTop :=
        (strictTendstoBVA_iff A volume (Ω ⊓ Ω) _ _ atTop).mpr ⟨hL1', htv'⟩
      let R_Γ : Lp V 1 ((μHE[d - 1] : Measure E).restrict (frontier (↑(Ω ⊓ Ω) : Set E))) →L[ℝ]
          Lp V 1 ((μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))) :=
        Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
          (by rw [one_smul]; exact Measure.restrict_mono hΓsub le_rfl)
      simp_rw [subdomainTraceCLM_apply]
      exact (R_Γ.continuous.tendsto _).comp
        (bvaFrontierTraceCLM_tendsto_of_strictTendsto hA hΩω hstrict_sub)
  exact congrFun heq_fn u

private def bvaPullbackBall {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hd : 0 < d) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (u : BVAOn A ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) :
    BVAOn A ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ :=
  let E := EuclideanSpace ℝ (Fin d)
  let Ω₀ : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let Ω : Opens E := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let e := scaleShift x₀ hr
  let hc0 : ENNReal.ofReal (r ^ d) ≠ 0 := ENNReal.ofReal_pos.mpr (pow_pos hr d) |>.ne'
  let hct : ENNReal.ofReal (r ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  let v₀ := pullbackLp1CLM e hc0 hct (volume_restrict_ball_eq_smul_map x₀ hr) u.toLp
  BVA.ofFunction (fun y ↦ (u : E → V) (e y)) <| by
    have hv₀_ae := coeFn_pullbackLp1CLM e hc0 hct (volume_restrict_ball_eq_smul_map x₀ hr) u.toLp
    have hint : IntegrableOn (fun y ↦ (u : E → V) (e y)) (Ω₀ : Set E) volume :=
      (L1.integrable_coeFn v₀).congr hv₀_ae
    have htv_eq := aTotalVariationOn_comp_scaleShift hd A x₀ hr (u : E → V)
    have htv_lt : aTotalVariationOn A volume Ω₀ (fun y ↦ (u : E → V) (e y)) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hlt := u.aTotalVariationOn_lt_top
      change aTotalVariationOn A volume Ω (u : E → V) < ⊤ at hlt
      rw [htv_eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hr (d - 1))).ne'] at hlt
      exact lt_irrefl ⊤ hlt
    exact memBVA_iff.mpr ⟨hint, htv_lt⟩

private theorem coeFn_bvaPullbackBall {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hd : 0 < d) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (u : BVAOn A ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) :
    (bvaPullbackBall hd A x₀ hr u : EuclideanSpace ℝ (Fin d) → V)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y ↦ (u : EuclideanSpace ℝ (Fin d) → V) (scaleShift x₀ hr y) :=
  BVA.coeFn_ofFunction _ _

private theorem bvaFrontierTraceCLM_pullbackBall {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hd : 0 < d) {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Metric.ball x₀ r))
    (hΩ₀ : MeasureTheory.IsBoundedLipschitzDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (u : BVAOn A ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Opens E := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    let Ω₀ : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
    let σ₀ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω₀ : Set E))
    let hc0 : ENNReal.ofReal (r ^ (d - 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hr (d - 1))).ne'
    let hct : ENNReal.ofReal (r ^ (d - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
    let hmap : σ = ENNReal.ofReal (r ^ (d - 1)) • σ₀.map (scaleShift x₀ hr) := by
      have _ : Nontrivial E :=
        ⟨0, EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, fun h ↦ by
          have h1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
          rw [← h, norm_zero] at h1; norm_num at h1⟩
      change (μHE[d - 1] : Measure E).restrict (frontier (Metric.ball x₀ r)) =
        ENNReal.ofReal (r ^ (d - 1)) •
          (((μHE[d - 1] : Measure E).restrict (frontier (Metric.ball 0 1))).map
            (scaleShift x₀ hr))
      rw [frontier_ball x₀ hr.ne', frontier_ball (0 : E) one_ne_zero]
      exact sphere_measure_eq_smul_map x₀ hr
    pullbackLp1CLM (scaleShift x₀ hr) hc0 hct hmap (bvaFrontierTraceCLM hA hΩ u) =
      bvaFrontierTraceCLM hA hΩ₀ (bvaPullbackBall hd A x₀ hr u) := by
  intro E Ω Ω₀ σ σ₀ hc0 hct hmap
  have _ : Nontrivial E :=
    ⟨0, EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, fun h ↦ by
      have h1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
      rw [← h, norm_zero] at h1; norm_num at h1⟩
  let e := scaleShift x₀ hr
  have hmap' : σ₀ = (ENNReal.ofReal (r ^ (d - 1)))⁻¹ • σ.map e.symm := by
    change (μHE[d - 1] : Measure E).restrict (frontier (Metric.ball 0 1)) =
      (ENNReal.ofReal (r ^ (d - 1)))⁻¹ •
        (((μHE[d - 1] : Measure E).restrict (frontier (Metric.ball x₀ r))).map e.symm)
    rw [frontier_ball x₀ hr.ne', frontier_ball (0 : E) one_ne_zero,
      ← ENNReal.ofReal_inv_of_pos (pow_pos hr (d - 1))]
    exact sphere_measure_zero_one_eq_smul_map x₀ hr
  let pushCLM : Lp V 1 σ₀ →L[ℝ] Lp V 1 σ :=
    pullbackLp1CLM e.symm (ENNReal.inv_ne_zero.mpr hct) (ENNReal.inv_ne_top.mpr hc0) hmap'
  let pullCLM : Lp V 1 σ →L[ℝ] Lp V 1 σ₀ := pullbackLp1CLM e hc0 hct hmap
  let S : BVAOn A Ω → Lp V 1 σ := fun v ↦ pushCLM (bvaFrontierTraceCLM hA hΩ₀
    (bvaPullbackBall hd A x₀ hr v))
  have hS_eq : S = bvaFrontierTraceCLM hA hΩ := by
    refine eq_bvaFrontierTraceCLM hA hΩ (fun v f hf hv ↦ ?_) (fun v v₀ hstrict ↦ ?_)
    · have hf₀ : ContinuousOn (fun y ↦ f (e y)) (closure (Ω₀ : Set E)) := by
        refine hf.comp e.continuous.continuousOn fun y hy ↦ ?_
        change e y ∈ closure (Metric.ball x₀ r)
        rw [← scaleShift_image_closure_ball x₀ hr]
        exact ⟨y, hy, rfl⟩
      have hc_vol0 : ENNReal.ofReal (r ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne'
      have hc_volt : ENNReal.ofReal (r ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hv_pull := coeFn_pullbackLp1CLM_ae_eq e hc_vol0 hc_volt
        (volume_restrict_ball_eq_smul_map x₀ hr) v.toLp hv
      have hv₀ : (bvaPullbackBall hd A x₀ hr v : E → V) =ᵐ[volume.restrict (Ω₀ : Set E)]
          fun y ↦ f (e y) :=
        (coeFn_bvaPullbackBall hd A x₀ hr v).trans
          ((coeFn_pullbackLp1CLM e hc_vol0 hc_volt
            (volume_restrict_ball_eq_smul_map x₀ hr) v.toLp).symm.trans hv_pull)
      have htr₀ := bvaFrontierTraceCLM_ae_eq_of_continuousOn hA hΩ₀ hf₀ hv₀
      have hpush := coeFn_pullbackLp1CLM_ae_eq e.symm (ENNReal.inv_ne_zero.mpr hct)
        (ENNReal.inv_ne_top.mpr hc0) hmap' _ htr₀
      exact hpush.trans (.of_forall fun x ↦ congrArg f (e.apply_symm_apply x))
    · rcases (strictTendstoBVA_iff A volume Ω _ _ atTop).mp hstrict with ⟨hL1, htv⟩
      have hstrict₀ : StrictTendstoBVA A volume Ω₀
          (fun n ↦ (bvaPullbackBall hd A x₀ hr (v n) : E → V))
          (bvaPullbackBall hd A x₀ hr v₀ : E → V) atTop := by
        have hL1₀ : Tendsto (fun n ↦ ∫⁻ y in (Ω₀ : Set E),
            ‖(bvaPullbackBall hd A x₀ hr (v n) : E → V) y -
              (bvaPullbackBall hd A x₀ hr v₀ : E → V) y‖ₑ ∂volume) atTop (𝓝 0) := by
          have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (r ^ d)⁻¹) hL1
            (Or.inr ENNReal.ofReal_ne_top)
          rw [mul_zero] at hlim
          refine hlim.congr fun n ↦ ?_
          have hmap_vol := volume_restrict_ball_eq_smul_map x₀ hr
          have hlhs : ∫⁻ x in (Ω : Set E), ‖(v n : E → V) x - (v₀ : E → V) x‖ₑ ∂volume =
              ENNReal.ofReal (r ^ d) * ∫⁻ y in (Ω₀ : Set E),
                ‖(v n : E → V) (e y) - (v₀ : E → V) (e y)‖ₑ ∂volume := by
            change ∫⁻ x, ‖(v n : E → V) x - (v₀ : E → V) x‖ₑ ∂(volume.restrict (Metric.ball x₀ r)) =
              ENNReal.ofReal (r ^ d) * ∫⁻ y in Metric.ball (0 : E) 1,
                ‖(v n : E → V) (e y) - (v₀ : E → V) (e y)‖ₑ ∂volume
            rw [hmap_vol, lintegral_smul_measure,
              lintegral_map (by fun_prop) e.continuous.measurable, smul_eq_mul]
          rw [hlhs, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hr d).le),
            inv_mul_cancel₀ (pow_pos hr d).ne', ENNReal.ofReal_one, one_mul]
          exact lintegral_congr_ae (((coeFn_bvaPullbackBall hd A x₀ hr (v n)).sub
            (coeFn_bvaPullbackBall hd A x₀ hr v₀)).symm.mono fun y hy ↦ congrArg (‖·‖ₑ) hy)
        have htv₀ : Tendsto (fun n ↦ aTotalVariationOn A volume Ω₀
            (bvaPullbackBall hd A x₀ hr (v n) : E → V)) atTop
            (𝓝 (aTotalVariationOn A volume Ω₀ (bvaPullbackBall hd A x₀ hr v₀ : E → V))) := by
          have h_id (w : BVAOn A Ω) :
              aTotalVariationOn A volume Ω₀ (bvaPullbackBall hd A x₀ hr w : E → V) =
                ENNReal.ofReal (r ^ (d - 1))⁻¹ * aTotalVariationOn A volume Ω (w : E → V) := by
            rw [aTotalVariationOn_congr_ae (coeFn_bvaPullbackBall hd A x₀ hr w),
              aTotalVariationOn_comp_scaleShift hd A x₀ hr (w : E → V), ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hr (d - 1)).le),
              inv_mul_cancel₀ (pow_pos hr (d - 1)).ne', ENNReal.ofReal_one, one_mul]
          simp_rw [h_id]
          exact ENNReal.Tendsto.const_mul htv (Or.inr ENNReal.ofReal_ne_top)
        exact (strictTendstoBVA_iff A volume Ω₀ _ _ atTop).mpr ⟨hL1₀, htv₀⟩
      exact (pushCLM.continuous.tendsto _).comp
        (bvaFrontierTraceCLM_tendsto_of_strictTendsto hA hΩ₀ hstrict₀)
  have h1 := congrArg pullCLM (congrFun hS_eq u).symm
  rw [h1]
  apply Lp.ext
  have hc1 := coeFn_pullbackLp1CLM e.symm (ENNReal.inv_ne_zero.mpr hct)
    (ENNReal.inv_ne_top.mpr hc0) hmap'
    (bvaFrontierTraceCLM hA hΩ₀ (bvaPullbackBall hd A x₀ hr u))
  have hc2 := coeFn_pullbackLp1CLM_ae_eq e hc0 hct hmap
    (pushCLM (bvaFrontierTraceCLM hA hΩ₀ (bvaPullbackBall hd A x₀ hr u))) hc1
  filter_upwards [hc2] with y hy
  rw [hy, e.symm_apply_apply]

/-- **Linear radius scaling on balls (Section 3.3 Remark, lines 822--824)**: for $d \ge 1$ and any
$\mathbb{C}$-elliptic symbol $\mathbb{A} : \mathbb{R}^d \to \mathcal{L}(V, W)$, there exists a
constant $C_1 > 0$ depending only on $d$ and $\mathbb{A}$ (independent of $x_0$ and $r$) such that
for every ball $\Omega = B(x_0, r) \subset \mathbb{R}^d$ ($r > 0$) and every
$u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$,
$$\|u - \Pi_{\partial\Omega} \mathrm{tr}(u)\|_{L^1(B(x_0, r))} \le
  (C_1 r) \, |\mathbb{A} u|(B(x_0, r)).$$ -/
theorem ball_trace_poincare_linear_scaling {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hd : 0 < d) {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    let E := EuclideanSpace ℝ (Fin d)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (x₀ : E) {r : ℝ} (hr : 0 < r),
      let Ω : Opens E := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
      let hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E) :=
        isBoundedLipschitzDomain_ball hd x₀ hr
      let hΓ : IsLipschitzHypersurface (frontier (Ω : Set E)) := hΩ.isLipschitzHypersurface_frontier
      let hΓne : (frontier (Ω : Set E)).Nonempty := by
        have _ : Nontrivial E :=
          ⟨0, EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, fun h ↦ by
            have h1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
            rw [← h, norm_zero] at h1; norm_num at h1⟩
        change (frontier (Metric.ball x₀ r)).Nonempty
        rw [frontier_ball x₀ hr.ne']
        refine ⟨x₀ + r • EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, ?_⟩
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le,
          (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩, mul_one]
      let hΓb : Bornology.IsBounded (frontier (Ω : Set E)) :=
        isBounded_ball.closure.subset frontier_subset_closure
      ∀ u : BVAOn A Ω,
        ‖u.toLp - hypersurfaceNullspaceProjectionCLM hA hΓ hΓne hΓb
            (show Bornology.IsBounded (Ω : Set E) from isBounded_ball)
            (bvaFrontierTraceCLM hA hΩ u)‖ ≤
          (C₁ * r) * (aTotalVariationOn A volume Ω (u : E → V)).toReal := by
  intro E
  have _ : Nontrivial E :=
    ⟨0, EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, fun h ↦ by
      have h1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
      rw [← h, norm_zero] at h1; norm_num at h1⟩
  let Ω₀ : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let Γ₀ : Set E := frontier (Ω₀ : Set E)
  have hΩ₀ : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set E) :=
    isBoundedLipschitzDomain_ball hd 0 one_pos
  have hΩ₀conn : IsConnected (Ω₀ : Set E) :=
    (convex_ball (0 : E) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
  have hΩ₀ω₀ : MeasureTheory.IsBoundedLipschitzDomain ((Ω₀ ⊓ Ω₀ : Opens E) : Set E) := by
    simpa only [inf_idem] using hΩ₀
  have hΓ₀ : IsLipschitzHypersurface Γ₀ := hΩ₀.isLipschitzHypersurface_frontier
  have hΓ₀ne : Γ₀.Nonempty := by
    change (frontier (Metric.ball (0 : E) 1)).Nonempty
    rw [frontier_ball (0 : E) one_ne_zero]
    refine ⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
  have hΓ₀sub : Γ₀ ⊆ frontier ((Ω₀ ⊓ Ω₀ : Opens E) : Set E) := by rw [inf_idem]
  have hΓ₀b : Bornology.IsBounded Γ₀ := isBounded_ball.closure.subset frontier_subset_closure
  obtain ⟨C₁, hC₁, hpoinc₀⟩ :=
    trace_poincare_inequality_for_bva hA hΩ₀ hΩ₀conn hΩ₀ω₀ hΓ₀ hΓ₀ne hΓ₀sub
  refine ⟨C₁, hC₁, fun x₀ {r} hr ↦ ?_⟩
  intro Ω hΩ hΓ hΓne hΓb u
  let e := scaleShift x₀ hr
  let u₀ : BVAOn A Ω₀ := bvaPullbackBall hd A x₀ hr u
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
  let σ₀ : Measure E := (μHE[d - 1] : Measure E).restrict Γ₀
  let P : aNullPolySpace A :=
    hypersurfaceNullspaceProjectionL hA hΓ hΓne hΓb (bvaFrontierTraceCLM hA hΩ u)
  have hc_sph0 : ENNReal.ofReal (r ^ (d - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr (d - 1))).ne'
  have hc_spht : ENNReal.ofReal (r ^ (d - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap_sph : σ = ENNReal.ofReal (r ^ (d - 1)) • σ₀.map e := by
    change (μHE[d - 1] : Measure E).restrict (frontier (Metric.ball x₀ r)) =
      ENNReal.ofReal (r ^ (d - 1)) •
        (((μHE[d - 1] : Measure E).restrict (frontier (Metric.ball 0 1))).map e)
    rw [frontier_ball x₀ hr.ne', frontier_ball (0 : E) one_ne_zero]
    exact sphere_measure_eq_smul_map x₀ hr
  have htr_pull : pullbackLp1CLM e hc_sph0 hc_spht hmap_sph (bvaFrontierTraceCLM hA hΩ u) =
      bvaFrontierTraceCLM hA hΩ₀ u₀ :=
    bvaFrontierTraceCLM_pullbackBall hd hA x₀ hr hΩ hΩ₀ u
  have hproj_scale :
      hypersurfaceNullspaceProjectionL hA hΓ₀ hΓ₀ne hΓ₀b (bvaFrontierTraceCLM hA hΩ₀ u₀) =
        rescaleNullPoly x₀ hr P := by
    rw [hypersurfaceNullspaceProjectionL_eq_iff]
    intro Q₀
    let Q : aNullPolySpace A := (rescaleNullPoly x₀ hr).symm Q₀
    have hQ_eval (y : E) : (Q : E → V) (e y) = (Q₀ : E → V) y := by
      rw [← rescaleNullPoly_apply x₀ hr Q y]
      dsimp only [Q]
      rw [(rescaleNullPoly x₀ hr).apply_symm_apply]
    have hP_orth := (hypersurfaceNullspaceProjectionL_eq_iff hA hΓ hΓne hΓb
      (bvaFrontierTraceCLM hA hΩ u) P).mp rfl Q
    have h_lhs : ∫ x, ⟪(P : E → V) x, (Q : E → V) x⟫_ℝ ∂σ =
        r ^ (d - 1) * ∫ y, ⟪(rescaleNullPoly x₀ hr P : E → V) y, (Q₀ : E → V) y⟫_ℝ ∂σ₀ := by
      rw [hmap_sph, integral_smul_measure, ENNReal.toReal_ofReal (pow_pos hr (d - 1)).le,
        smul_eq_mul, integral_map e.continuous.aemeasurable
          (continuous_inner.comp ((contDiff_of_mem_aNullPolySpace P.2).continuous.prodMk
            (contDiff_of_mem_aNullPolySpace Q.2).continuous)).aestronglyMeasurable]
      congr 1
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [rescaleNullPoly_apply, hQ_eval]
    have h_rhs : ∫ x, ⟪(bvaFrontierTraceCLM hA hΩ u : E → V) x, (Q : E → V) x⟫_ℝ ∂σ =
        r ^ (d - 1) * ∫ y, ⟪(bvaFrontierTraceCLM hA hΩ₀ u₀ : E → V) y, (Q₀ : E → V) y⟫_ℝ ∂σ₀ := by
      have hmeas : AEStronglyMeasurable
          (fun x ↦ ⟪(bvaFrontierTraceCLM hA hΩ u : E → V) x, (Q : E → V) x⟫_ℝ) (σ₀.map e) := by
        have hm1 : AEStronglyMeasurable
            (fun x ↦ ⟪(bvaFrontierTraceCLM hA hΩ u : E → V) x, (Q : E → V) x⟫_ℝ) σ :=
          continuous_inner.comp_aestronglyMeasurable₂
            (Lp.aestronglyMeasurable _)
            (contDiff_of_mem_aNullPolySpace Q.2).continuous.aestronglyMeasurable
        have hmap_inv : σ₀.map e = (ENNReal.ofReal (r ^ (d - 1)))⁻¹ • σ := by
          rw [hmap_sph, smul_smul, ENNReal.inv_mul_cancel hc_sph0 hc_spht, one_smul]
        rw [hmap_inv]
        exact hm1.smul_measure _
      rw [hmap_sph, integral_smul_measure, ENNReal.toReal_ofReal (pow_pos hr (d - 1)).le,
        smul_eq_mul, integral_map e.continuous.aemeasurable hmeas]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [htr_pull ▸ coeFn_pullbackLp1CLM e hc_sph0 hc_spht hmap_sph
        (bvaFrontierTraceCLM hA hΩ u)] with y hy
      rw [hy, hQ_eval]
    have heq_mul : r ^ (d - 1) *
          ∫ y, ⟪(rescaleNullPoly x₀ hr P : E → V) y, (Q₀ : E → V) y⟫_ℝ ∂σ₀ =
        r ^ (d - 1) * ∫ y, ⟪(bvaFrontierTraceCLM hA hΩ₀ u₀ : E → V) y, (Q₀ : E → V) y⟫_ℝ ∂σ₀ := by
      rw [← h_lhs, ← h_rhs]; exact hP_orth
    exact mul_left_cancel₀ (pow_pos hr (d - 1)).ne' heq_mul
  have hc_vol0 : ENNReal.ofReal (r ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne'
  have hc_volt : ENNReal.ofReal (r ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap_vol := volume_restrict_ball_eq_smul_map x₀ hr
  have hΩ_bdd : Bornology.IsBounded (Ω : Set E) := isBounded_ball
  have hΩ₀_bdd : Bornology.IsBounded (Ω₀ : Set E) := isBounded_ball
  let diff : Lp V 1 (volume.restrict (Ω : Set E)) :=
    u.toLp - hypersurfaceNullspaceProjectionCLM hA hΓ hΓne hΓb hΩ_bdd
      (bvaFrontierTraceCLM hA hΩ u)
  have hpull_diff : pullbackLp1CLM e hc_vol0 hc_volt hmap_vol diff =
      u₀.toLp - hypersurfaceNullspaceProjectionCLM hA hΓ₀ hΓ₀ne hΓ₀b hΩ₀_bdd
        (bvaFrontierTraceCLM hA hΩ₀ u₀) := by
    rw [hypersurfaceNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp, hproj_scale]
    apply Lp.ext
    have hdiff_ae : (diff : E → V) =ᵐ[volume.restrict (Ω : Set E)]
        fun x ↦ (u : E → V) x - (P : E → V) x := by
      dsimp only [diff]
      rw [hypersurfaceNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp]
      filter_upwards [Lp.coeFn_sub u.toLp (bvaOfNullPoly hΩ_bdd P).toLp,
        coeFn_bvaOfNullPoly hΩ_bdd P] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have h1 := coeFn_pullbackLp1CLM_ae_eq e hc_vol0 hc_volt hmap_vol diff hdiff_ae
    have h2 : ((u₀.toLp - (bvaOfNullPoly hΩ₀_bdd (rescaleNullPoly x₀ hr P)).toLp :
        Lp V 1 _) : E → V) =ᵐ[volume.restrict (Ω₀ : Set E)]
        fun y ↦ (u : E → V) (e y) - (P : E → V) (e y) := by
      filter_upwards [Lp.coeFn_sub u₀.toLp
          (bvaOfNullPoly hΩ₀_bdd (rescaleNullPoly x₀ hr P)).toLp,
        coeFn_bvaPullbackBall hd A x₀ hr u,
        coeFn_bvaOfNullPoly hΩ₀_bdd (rescaleNullPoly x₀ hr P)] with y hy1 hy2 hy3
      rw [hy1, Pi.sub_apply, hy2, hy3, rescaleNullPoly_apply]
    exact h1.trans h2.symm
  have hnorm_pull := norm_pullbackLp1CLM e hc_vol0 hc_volt hmap_vol diff
  rw [ENNReal.toReal_ofReal (pow_pos hr d).le, hpull_diff] at hnorm_pull
  have hbound₀ := hpoinc₀ u₀
  rw [subdomainTraceCLM_self_eq_bvaFrontierTraceCLM hA hΩ₀ hΩ₀ω₀ hΓ₀sub u₀] at hbound₀
  have htv_eq : (aTotalVariationOn A volume Ω (u : E → V)).toReal =
      r ^ (d - 1) * (aTotalVariationOn A volume Ω₀ (u₀ : E → V)).toReal := by
    rw [aTotalVariationOn_comp_scaleShift hd A x₀ hr (u : E → V),
      ← aTotalVariationOn_congr_ae (coeFn_bvaPullbackBall hd A x₀ hr u),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hr (d - 1)).le]
  have hpow_d : r ^ d = r ^ (d - 1) * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  have hdiff_le :
      (r ^ d)⁻¹ * ‖diff‖ ≤ C₁ * (aTotalVariationOn A volume Ω₀ (u₀ : E → V)).toReal := by
    rw [← hnorm_pull]; exact hbound₀
  have hmul := mul_le_mul_of_nonneg_left hdiff_le (pow_pos hr d).le
  rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hr d).ne', one_mul, hpow_d] at hmul
  calc ‖diff‖
      ≤ r ^ (d - 1) * r * (C₁ * (aTotalVariationOn A volume Ω₀ (u₀ : E → V)).toReal) := hmul
    _ = (C₁ * r) * (r ^ (d - 1) * (aTotalVariationOn A volume Ω₀ (u₀ : E → V)).toReal) := by ring
    _ = (C₁ * r) * (aTotalVariationOn A volume Ω (u : E → V)).toReal := by rw [← htv_eq]

end BallTraceScaling

end Papers.arxiv_2112_06019
