module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angèle Bouley, Claudio Landim,
   "Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary
   Reservoirs", arXiv:2112.01091, https://arxiv.org/abs/2112.01091, DOI:
   https://doi.org/10.1007/s10955-022-02948-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01091.QuasiPotential
public import Papers.arxiv_2112_01091.ClausiusInequality

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Transformation Along Nonequilibrium States

This module formalizes the renormalized work functional, equilibrium consistency, infinite-horizon
Clausius inequality, quasi-static optimality, and relaxation-path excess-work identity from
Section 6 (`\label{sec5}`, lines 1341–1679) of Angèle Bouley and Claudio Landim, *Thermodynamics of
nonequilibrium driven diffusive systems in weak contact with boundary reservoirs*
(`arXiv:2112.01091v2`), all proved under standard Lean axioms:

1. **Housekeeping dissipation in stationary nonequilibrium states**
   (`workFunctional_stationary_const`, `stationary_bulk_dissipation_pos`,
   `stationary_boundary_dissipation_pos`, `workFunctional_stationary_const_pos`,
   `bdTaylorFunctional_eq_zero_of_vDeriv_eq_zero`,
   `stationary_symmCurrent_and_bdTaylor_eq_zero`): linear-in-time housekeeping dissipation along a
   nonequilibrium stationary profile and vanishing of the symmetric current and boundary Taylor
   functional when `VDeriv rhoBar = 0`.
2. **Renormalized work, equilibrium consistency, and Clausius inequality** (`renormalizedWork`,
   `renormalizedWork_stationary_const_eq_zero`,
   `renormalizedWork_eqQuasiPotentialDeriv_eq_dissipation`,
   `renormalizedWork_eq_workFunctional_of_isEquilibriumState`, `totalRenormalizedWork`,
   `tendsto_renormalizedWork_totalRenormalizedWork`, `clausius_inequality_renormalizedWork_Icc`,
   `clausius_inequality_renormalizedWork`).
3. **Quasi-static optimality** (`quasiStaticSymmCurrentDiff`,
   `bulk_symmCurrent_integral_eq_quasiStaticSymmCurrentDiff`,
   `tendsto_totalRenormalizedWork_quasiStatic`,
   `tendsto_totalRenormalizedWork_quasiStatic_of_diff`).
4. **Nonequilibrium relaxation path and quasi-potential** (`renormalizedExcessWork`,
   `renormalizedExcessWork_eq_dissipation`, `renormalizedExcessWork_nonneg`,
   `symmCurrent_dissipation_eq_current_sub_surface`, `renormalizedExcessWork_eq_three_terms`,
   `current_inv_mobility_symmCurrent_eq_div_add_surface`,
   `symmCurrent_dissipation_eq_neg_domainInner_sub_bdTaylor`,
   `renormalizedExcessWork_eq_quasiPotential_add_sub_boundary`,
   `renormalizedExcessWork_relaxation_eq_quasiPotential`).

## Source correspondence

* `main.tex`, Section 6 (`\label{sec5}`, lines 1341–1679):
  - Stationary housekeeping dissipation (lines 1361–1382) — `workFunctional_stationary_const`,
    `stationary_bulk_dissipation_pos`, `stationary_boundary_dissipation_pos`,
    `workFunctional_stationary_const_pos`.
  - `\eqref{5-01}`, stationary vanishing, and Remark `\ref{rm6}` (lines 1384–1430, 1458–1472) —
    `bdTaylorFunctional_eq_zero_of_vDeriv_eq_zero`, `stationary_symmCurrent_and_bdTaylor_eq_zero`,
    `renormalizedWork_stationary_const_eq_zero`,
    `renormalizedWork_eqQuasiPotentialDeriv_eq_dissipation`,
    `renormalizedWork_eq_workFunctional_of_isEquilibriumState`.
  - `\eqref{5-02}`, `\eqref{5-04}`, `\eqref{5-03}` (lines 1431–1514) — `renormalizedWork`,
    `totalRenormalizedWork`, `tendsto_renormalizedWork_totalRenormalizedWork`,
    `clausius_inequality_renormalizedWork_Icc`, `clausius_inequality_renormalizedWork`.
  - `\eqref{5-06}` (lines 1515–1593) — `quasiStaticSymmCurrentDiff`,
    `bulk_symmCurrent_integral_eq_quasiStaticSymmCurrentDiff`,
    `tendsto_totalRenormalizedWork_quasiStatic`,
    `tendsto_totalRenormalizedWork_quasiStatic_of_diff`.
  - `\eqref{5-07}` (lines 1594–1678) — `renormalizedExcessWork`,
    `renormalizedExcessWork_eq_dissipation`, `renormalizedExcessWork_nonneg`,
    `symmCurrent_dissipation_eq_current_sub_surface`, `renormalizedExcessWork_eq_three_terms`,
    `current_inv_mobility_symmCurrent_eq_div_add_surface`,
    `symmCurrent_dissipation_eq_neg_domainInner_sub_bdTaylor`,
    `renormalizedExcessWork_eq_quasiPotential_add_sub_boundary`,
    `renormalizedExcessWork_relaxation_eq_quasiPotential`.

## Formalization Notes

None for Section 6.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2112_01091

/-! ### 1. Housekeeping Dissipation in Stationary Nonequilibrium States -/

section StationaryHousekeeping

variable {d : ℕ}

private lemma contDiffOn_freeEnergyDeriv_sec6 {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M) :
    ContDiffOn ℝ 1 (freeEnergyDeriv M) M.densityRange := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ M.freeEnergy) M.densityRange :=
    hM.contDiffOn_freeEnergy.fderiv_of_isOpen hM.isOpen_densityRange (by norm_num)
  have heq : freeEnergyDeriv M =
      fun r ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ M.freeEnergy r) :=
    funext fun r ↦ by rw [freeEnergyDeriv_def]; rfl
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfd

private lemma continuousOn_gradient_of_contDiffOn_sec6
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (∇ f) U := by
  have hfd : ContinuousOn (fderiv ℝ f) U := fun _ hx ↦
    ((hf.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous).comp_continuousOn
    hfd

private lemma continuousOn_toEuclideanLin_comp_sec6
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set ℝ} (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContinuousOn (fun r ↦ A r i j) W)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContinuousOn rho U) (hmaps : MapsTo rho U W)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContinuousOn v U) :
    ContinuousOn (fun x ↦ Matrix.toEuclideanLin (A (rho x)) (v x)) U := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  have heq : (fun x ↦ Matrix.toEuclideanLin (A (rho x)) (v x)) =
      fun x ↦ e (fun i ↦ ∑ j : Fin d, A (rho x) i j * v x j) := by
    ext x i; simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine e.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  exact continuousOn_finsetSum _ fun j _ ↦ ((hA i j).comp hrho hmaps).mul
    ((PiLp.continuous_apply 2 _ j).continuousOn.comp hv (fun _ _ ↦ mem_univ _))

private lemma continuousOn_mobility_inv_entry {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    (i j : Fin d) : ContinuousOn (fun r ↦ (M.mobility r)⁻¹ i j) M.densityRange := by
  have hmob : ContinuousOn M.mobility M.densityRange :=
    continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦
      (hM.contDiffOn_mobility a b).continuousOn
  have hdet_inv : ContinuousOn (fun r ↦ ((M.mobility r).det)⁻¹) M.densityRange :=
    (continuous_id.matrix_det.comp_continuousOn hmob).inv₀ fun r hr ↦
      (hM.posDef_mobility hr).det_pos.ne'
  have hadj_ij : ContinuousOn (fun r ↦ (M.mobility r).adjugate i j) M.densityRange :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
      (continuous_id.matrix_adjugate.comp_continuousOn hmob))
  refine (hdet_inv.mul hadj_ij).congr fun r _ ↦ ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]; rfl

private lemma contDiffOn_current_sec6 {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hE : ContDiffOn ℝ 1 E U)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContDiffOn ℝ 2 rho U)
    (hmaps : MapsTo rho U M.densityRange) : ContDiffOn ℝ 1 (current M E rho) U := by
  have hrho1 : ContDiffOn ℝ 1 rho U := hrho.of_le (by norm_num)
  have hg : ContDiffOn ℝ 1 (∇ rho) U :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
      |>.contDiff).comp_contDiffOn (hrho.fderiv_of_isOpen hU (by norm_num))
  have hlin : ∀ (A : ℝ → Matrix (Fin d) (Fin d) ℝ),
      (∀ i j, ContDiffOn ℝ 1 (fun r ↦ A r i j) M.densityRange) →
      ∀ {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}, ContDiffOn ℝ 1 v U →
        ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (A (rho x)) (v x)) U :=
    fun A hA {v} hv ↦ contDiffOn_piLp' (p := 2) fun i ↦ by
      have hc : (fun x ↦ (Matrix.toEuclideanLin (A (rho x)) (v x)) i) =
          fun x ↦ ∑ j : Fin d, A (rho x) i j * v x j := by
        ext x; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [hc]; exact ContDiffOn.sum fun j _ ↦ ((hA i j).comp hrho1 hmaps).mul
        ((contDiffOn_piLp_apply (p := 2)).comp hv (fun _ _ ↦ mem_univ _))
  have heq : current M E rho = fun x ↦ -(Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)) +
      Matrix.toEuclideanLin (M.mobility (rho x)) (E x) := funext (current_def M E rho)
  rw [heq]
  exact (hlin M.diffusivity hM.contDiffOn_diffusivity hg).neg.add
    (hlin M.mobility hM.contDiffOn_mobility hE)

private lemma integrable_frontier_mul_inner_outerUnitNormal_sec6
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) (hΩU : closure Ω ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier Ω))
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContinuousOn φ U) :
    Integrable (fun y ↦ g y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  let X := EuclideanSpace ℝ (Fin d)
  let σ : Measure X := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have hfin : IsFiniteMeasure σ := by
    rw [isFiniteMeasure_iff]
    simpa [σ, TauCeti.PDE.euclideanSurfaceMeasure_univ, TauCeti.PDE.euclideanSurfaceMeasure_def,
      Measure.restrict_apply_univ] using
      TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  have hKfr : IsCompact (frontier Ω) :=
    (isCompact_of_isClosed_isBounded isClosed_closure
      (isBoundedLipschitzDomain_iff.mp hΩ).1.closure).of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  have hfrU : frontier Ω ⊆ U := frontier_subset_closure.trans hΩU
  have hσ_eq : σ.restrict (frontier Ω) = σ := by
    rw [show σ = (μHE[d - 1] : Measure X).restrict (frontier Ω) from
        TauCeti.PDE.euclideanSurfaceMeasure_def Ω,
      Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
  have hg_m : AEStronglyMeasurable g σ := by
    rw [← hσ_eq]; exact hg.aestronglyMeasurable isClosed_frontier.measurableSet
  have hφ_m : AEStronglyMeasurable φ σ := by
    rw [← hσ_eq]; exact (hφ.mono hfrU).aestronglyMeasurable isClosed_frontier.measurableSet
  have hnb_m : AEStronglyMeasurable (TauCeti.outerNormalBorel volume (⊤ : Opens X) Ω) σ :=
    (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := (⊤ : Opens X))
      (s := Ω)).aestronglyMeasurable
  have hfr_ae : ∀ᵐ y ∂σ, y ∈ frontier Ω := by
    rw [show σ = (μHE[d - 1] : Measure X).restrict (frontier Ω) from
      TauCeti.PDE.euclideanSurfaceMeasure_def Ω]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hrb_ae : ∀ᵐ y ∂σ, y ∈ TauCeti.reducedBoundary volume (⊤ : Opens X) Ω := by
    have hae1 : ∀ᵐ y ∂(μHE[d - 1] : Measure X),
        (y ∈ TauCeti.reducedBoundary volume (⊤ : Opens X) Ω ↔ y ∈ frontier Ω) := by
      simpa only [eventuallyEqSet_iff] using hΩ.reducedBoundary_ae_eq_frontier
    have hae2 : ∀ᵐ y ∂σ,
        (y ∈ TauCeti.reducedBoundary volume (⊤ : Opens X) Ω ↔ y ∈ frontier Ω) := by
      rw [show σ = (μHE[d - 1] : Measure X).restrict (frontier Ω) from
        TauCeti.PDE.euclideanSurfaceMeasure_def Ω]
      exact ae_restrict_of_ae hae1
    filter_upwards [hae2, hfr_ae] with y hy_iff hy_fr using hy_iff.mpr hy_fr
  have hmeas : AEStronglyMeasurable (fun y ↦ g y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ) σ := by
    refine (hg_m.mul (continuous_inner.comp_aestronglyMeasurable (hφ_m.prodMk hnb_m))).congr ?_
    filter_upwards [hrb_ae] with y hy
    dsimp only [Pi.mul_apply]; rw [TauCeti.outerNormalBorel_of_mem hy, outerUnitNormal_def]
  obtain ⟨Cg, hCg⟩ := hKfr.exists_bound_of_continuousOn hg
  obtain ⟨Cφ, hCφ⟩ := hKfr.exists_bound_of_continuousOn (hφ.mono hfrU)
  change Integrable (fun y ↦ g y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ) σ
  rw [← Measure.restrict_univ (μ := σ)]
  refine (Measure.integrableOn_of_bounded (measure_ne_top σ univ) hmeas
    (M := max Cg 0 * max Cφ 0) ?_).integrable
  rw [Measure.restrict_univ]
  filter_upwards [hrb_ae, hfr_ae] with y hy_rb hy_fr
  have hn : ‖outerUnitNormal Ω y‖ = 1 := by
    rw [outerUnitNormal_def]; exact TauCeti.norm_outerNormal hy_rb
  calc ‖g y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ‖
      ≤ ‖g y‖ * (‖φ y‖ * ‖outerUnitNormal Ω y‖) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖g y‖ * ‖φ y‖ := by rw [hn, mul_one]
    _ ≤ max Cg 0 * max Cφ 0 := mul_le_mul ((hCg y hy_fr).trans (le_max_left _ _))
        ((hCφ y hy_fr).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private lemma euclideanSurfaceMeasure_ball_pos_sec6 {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω)
    {δ : ℝ} (hδ : 0 < δ) : 0 < TauCeti.PDE.euclideanSurfaceMeasure Ω (ball z δ) := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isOpen_ball.measurableSet, pos_iff_ne_zero,
    ne_eq, Measure.euclideanHausdorffMeasure_eq_zero_iff, ← ne_eq, ← pos_iff_ne_zero]
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, hC0, hClip, hCmatch⟩ := hcharts z hz
  let r : ℝ := min (r₀ / 2) (δ / (2 * (1 + M)))
  have hr : 0 < r := lt_min (half_pos hr₀) (div_pos hδ (by positivity))
  have hpos_b : 0 < μH[(d - 1 : ℕ)] (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r) := by
    rw [pos_iff_ne_zero]; intro h0
    rw [← Measure.euclideanHausdorffMeasure_eq_zero_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)] at h0
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (d - 1))) hr).ne' h0
  let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun x ↦ tangentialCoord (C.toCoord x)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hrot : C.toCoord a - C.toCoord b = C.rotation (a - b) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hsub : proj a - proj b = tangentialCoord (C.rotation (a - b)) := by
      rw [← hrot]; ext i; simp [proj]
    rw [hsub]; exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
  have hball_sub :
      ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r ⊆ proj '' (ball z δ ∩ frontier Ω) := by
    intro y' hy'; rw [mem_ball_zero_iff] at hy'
    have hy'_r₀ : ‖y'‖ < r₀ := lt_trans (lt_of_lt_of_le hy' (min_le_left _ _)) (half_lt_self hr₀)
    let p : EuclideanSpace ℝ (Fin d) := C.fromCoord (@euclideanSplitJoin d y' (C.profile y'))
    have hp_fr : p ∈ frontier Ω := C.graphPoint_mem_frontier hd hr₀ hM.le hC0 hClip hCmatch hy'_r₀
    have hp_ball : p ∈ ball z δ := by
      rw [mem_ball, ← hcent, dist_eq_norm]; dsimp only [p]
      rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C.rotation.symm.norm_map]
      have hp_lip : |C.profile y'| ≤ M * ‖y'‖ := by simpa [hC0] using hClip y' 0
      have hsq := norm_sq_euclideanSplitJoin hd y' (C.profile y')
      have hp_sq : (C.profile y') ^ 2 ≤ (M * ‖y'‖) ^ 2 := by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hp_lip
      have hle : ‖@euclideanSplitJoin d y' (C.profile y')‖ ≤ (1 + M) * ‖y'‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; nlinarith [norm_nonneg y']
      have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hy' (min_le_right _ _))
        (by positivity : 0 < 1 + M)
      have hhalf : (1 + M) * (δ / (2 * (1 + M))) = δ / 2 := by field_simp
      linarith
    exact ⟨p, ⟨hp_ball, hp_fr⟩, by simp [proj, p]⟩
  have hle := (measure_mono (μ := μH[(d - 1 : ℕ)]) hball_sub).trans
    (hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1)) (ball z δ ∩ frontier Ω))
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  exact hpos_b.trans_le hle

/-- Along a stationary profile `rhoBar` (`IsStationaryProfile M E lam rhoBar`) with constant
`(E, lam)` over `[0, T]` (`0 ≤ T`), `workFunctional` equals `T` times the sum of the bulk and
boundary housekeeping dissipation rates. -/
theorem workFunctional_stationary_const {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 ≤ T) {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} (hstat : IsStationaryProfile M E lam rhoBar)
    (hrhoBar : ContDiffOn ℝ 2 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hE : ContDiffOn ℝ 1 E U) (hlam_cont : ContinuousOn lam (frontier M.domain))
    (hlam_maps : MapsTo lam (frontier M.domain) M.potentialRange) :
    workFunctional M (fun _ ↦ lam) (fun _ ↦ E) T (fun _ ↦ rhoBar) =
      T * (∫ x in M.domain, ⟪current M E rhoBar x,
        Matrix.toEuclideanLin (M.mobility (rhoBar x))⁻¹ (current M E rhoBar x)⟫_ℝ) +
      T * ∫ y, bdTaylorFunctional M y (lam y) (rhoBar y) (freeEnergyDeriv M (rhoBar y) - lam y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  rw [workFunctional_const M lam E hT rhoBar]
  have hpow := instantaneousPower_eq_dissipation_of_solvesHydrodynamicEq hM hbd hU hΩU
    (hstat.solvesHydrodynamicEq Set.univ) (mem_univ (0 : ℝ))
    hrhoBar hmapsBar hE hlam_cont hlam_maps
  have hdiv0 : (∫ x in M.domain,
      freeEnergyDeriv M (rhoBar x) * (-divergence (current M E rhoBar) x)) = 0 := by
    have hpt : EqOn (fun x ↦ freeEnergyDeriv M (rhoBar x) * (-divergence (current M E rhoBar) x))
        (fun _ ↦ (0 : ℝ)) M.domain := fun x hx ↦ by
      dsimp only; rw [(isStationaryProfile_iff.mp hstat).1 x hx, neg_zero, mul_zero]
    rw [setIntegral_congr_fun hM.isBoundedLipschitzDomain.isOpen.measurableSet hpt, integral_zero]
  rw [hpow, hdiv0, zero_add, mul_add]

/-- If `T > 0` and `current M E rhoBar x₀ ≠ 0` at some `x₀ ∈ M.domain`, then the stationary bulk
housekeeping dissipation over `[0, T]` is strictly positive. -/
theorem stationary_bulk_dissipation_pos {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 < T) {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrhoBar : ContDiffOn ℝ 1 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hE : ContinuousOn E U) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ M.domain)
    (hcur_ne : current M E rhoBar x₀ ≠ 0) :
    0 < T * ∫ x in M.domain, ⟪current M E rhoBar x,
      Matrix.toEuclideanLin (M.mobility (rhoBar x))⁻¹ (current M E rhoBar x)⟫_ℝ := by
  let hΩ := hM.isBoundedLipschitzDomain
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪current M E rhoBar x,
    Matrix.toEuclideanLin (M.mobility (rhoBar x))⁻¹ (current M E rhoBar x)⟫_ℝ
  have hcur_c : ContinuousOn (current M E rhoBar) U := by
    have hD := continuousOn_toEuclideanLin_comp_sec6 M.diffusivity
      (fun i j ↦ (hM.contDiffOn_diffusivity i j).continuousOn) hrhoBar.continuousOn hmapsBar
      (continuousOn_gradient_of_contDiffOn_sec6 hU hrhoBar)
    have hS := continuousOn_toEuclideanLin_comp_sec6 M.mobility
      (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) hrhoBar.continuousOn hmapsBar hE
    exact (hD.neg.add hS).congr fun x _ ↦ (current_apply M E rhoBar x).symm
  have hg_cont : ContinuousOn g U := continuous_inner.comp_continuousOn (hcur_c.prodMk
    (continuousOn_toEuclideanLin_comp_sec6 (fun r ↦ (M.mobility r)⁻¹)
      (continuousOn_mobility_inv_entry hM) hrhoBar.continuousOn hmapsBar hcur_c))
  have hg_int : IntegrableOn g M.domain :=
    ((hg_cont.mono hΩU).integrableOn_compact hM.isCompact_closure_domain).mono_set subset_closure
  have hg_nn : 0 ≤ᵐ[volume.restrict M.domain] g :=
    (ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦
      inner_mobility_inv_self_nonneg hM (hmapsBar (hΩU (subset_closure hx))) _
  have hg_pos₀ : 0 < g x₀ :=
    (inner_mobility_inv_self_pos_iff hM (hmapsBar (hΩU (subset_closure hx₀))) _).mpr hcur_ne
  have hg_at : ContinuousAt g x₀ :=
    (hg_cont.mono (subset_closure.trans hΩU)).continuousAt (hΩ.isOpen.mem_nhds hx₀)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hg_at (g x₀ / 2) (half_pos hg_pos₀)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀
  have hr : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hsub : ball x₀ (min δ₁ δ₂) ⊆ Function.support g ∩ M.domain :=
    subset_inter (fun x hx ↦ by
      have hlt := hball₁ (lt_of_lt_of_le hx (min_le_left _ _))
      rw [Real.dist_eq, abs_lt] at hlt
      exact (lt_of_lt_of_le (half_pos hg_pos₀) (by linarith [hlt.1])).ne')
      ((ball_subset_ball (min_le_right _ _)).trans hball₂)
  refine mul_pos hT ?_
  rw [integral_pos_iff_support_of_nonneg_ae hg_nn hg_int,
    Measure.restrict_apply' hΩ.isOpen.measurableSet]
  exact (measure_ball_pos volume x₀ hr).trans_le (measure_mono hsub)

/-- If `T > 0`, `IsStationaryProfile M E lam rhoBar`, and `freeEnergyDeriv M (rhoBar y₀) ≠ lam y₀`
at some boundary point `y₀ ∈ frontier M.domain`, then the stationary boundary housekeeping
dissipation over `[0, T]` is strictly positive. -/
theorem stationary_boundary_dissipation_pos {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 < T) {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} (hstat : IsStationaryProfile M E lam rhoBar)
    (hrhoBar : ContDiffOn ℝ 2 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hE : ContDiffOn ℝ 1 E U) (hlam_cont : ContinuousOn lam (frontier M.domain))
    (hlam_maps : MapsTo lam (frontier M.domain) M.potentialRange)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ frontier M.domain)
    (hne : freeEnergyDeriv M (rhoBar y₀) ≠ lam y₀) :
    0 < T * ∫ y, bdTaylorFunctional M y (lam y) (rhoBar y) (freeEnergyDeriv M (rhoBar y) - lam y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  let hΩ := hM.isBoundedLipschitzDomain
  let σ := TauCeti.PDE.euclideanSurfaceMeasure M.domain
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    bdTaylorFunctional M y (lam y) (rhoBar y) (freeEnergyDeriv M (rhoBar y) - lam y)
  have hfrU : frontier M.domain ⊆ U := frontier_subset_closure.trans hΩU
  have hf_cont : ContinuousOn (fun y ↦ freeEnergyDeriv M (rhoBar y)) (frontier M.domain) :=
    ((contDiffOn_freeEnergyDeriv_sec6 hM).continuousOn.comp
      hrhoBar.continuousOn hmapsBar).mono hfrU
  have hφ : ContDiffOn ℝ 1 (current M E rhoBar) U :=
    contDiffOn_current_sec6 hM hU hE hrhoBar hmapsBar
  have hfr_ae : ∀ᵐ y ∂σ, y ∈ frontier M.domain := by
    rw [show σ = _ from TauCeti.PDE.euclideanSurfaceMeasure_def M.domain]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hae_eq : (fun y ↦ -(lam y - freeEnergyDeriv M (rhoBar y)) *
        ⟪current M E rhoBar y, outerUnitNormal M.domain y⟫_ℝ) =ᵐ[σ] g :=
    hfr_ae.mono fun y hy ↦ by
      dsimp only [g]
      rw [(isStationaryProfile_iff.mp hstat).2 y hy,
        bdTaylorFunctional_profile_eq hbd (hlam_maps hy) (hmapsBar (hfrU hy))]
  have hg_int : Integrable g σ :=
    (((integrable_frontier_mul_inner_outerUnitNormal_sec6 hΩ hΩU (hlam_cont.sub hf_cont)
      hφ.continuousOn).neg).congr (Filter.Eventually.of_forall fun y ↦ (neg_mul _ _).symm)).congr
      hae_eq
  have hg_nn : 0 ≤ᵐ[σ] g := hfr_ae.mono fun y hy ↦
    bdTaylorFunctional_freeEnergyDeriv_sub_nonneg hM hbd y (hlam_maps hy) (hmapsBar (hfrU hy))
  have hsub_pos : 0 < |freeEnergyDeriv M (rhoBar y₀) - lam y₀| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp ((hf_cont.sub hlam_cont) y₀ hy₀)
    (|freeEnergyDeriv M (rhoBar y₀) - lam y₀| / 2) (half_pos hsub_pos)
  have hae_supp : (ball y₀ δ : Set (EuclideanSpace ℝ (Fin d))) ≤ᵐ[σ] Function.support g := by
    filter_upwards [hfr_ae] with y hy hy_ball
    have hlt := hball hy hy_ball
    rw [Real.dist_eq] at hlt
    dsimp only [Pi.sub_apply] at hlt
    have hne_y : freeEnergyDeriv M (rhoBar y) ≠ lam y := fun heq ↦ by
      rw [heq, sub_self, zero_sub, abs_neg] at hlt; linarith
    exact ((bdTaylorFunctional_freeEnergyDeriv_sub_pos_iff hM hbd y (hlam_maps hy)
      (hmapsBar (hfrU hy))).mpr hne_y).ne'
  refine mul_pos hT ?_
  rw [integral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
  exact (euclideanSurfaceMeasure_ball_pos_sec6 hΩ hy₀ hδ).trans_le (measure_mono_ae hae_supp)

/-- Strict positivity of the total work performed over `[0, T]` (`T > 0`) to maintain a
nonequilibrium stationary profile `rhoBar` with either nonvanishing bulk current or boundary
chemical-potential mismatch. -/
theorem workFunctional_stationary_const_pos {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 < T) {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} (hstat : IsStationaryProfile M E lam rhoBar)
    (hrhoBar : ContDiffOn ℝ 2 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hE : ContDiffOn ℝ 1 E U) (hlam_cont : ContinuousOn lam (frontier M.domain))
    (hlam_maps : MapsTo lam (frontier M.domain) M.potentialRange)
    (hneq : (∃ x₀ ∈ M.domain, current M E rhoBar x₀ ≠ 0) ∨
      (∃ y₀ ∈ frontier M.domain, freeEnergyDeriv M (rhoBar y₀) ≠ lam y₀)) :
    0 < workFunctional M (fun _ ↦ lam) (fun _ ↦ E) T (fun _ ↦ rhoBar) := by
  rw [workFunctional_stationary_const hM hbd hU hΩU hT.le hstat hrhoBar hmapsBar hE hlam_cont
    hlam_maps]
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hbulk_nn : 0 ≤ T * ∫ x in M.domain, ⟪current M E rhoBar x,
      Matrix.toEuclideanLin (M.mobility (rhoBar x))⁻¹ (current M E rhoBar x)⟫_ℝ :=
    mul_nonneg hT.le (setIntegral_nonneg hM.isBoundedLipschitzDomain.isOpen.measurableSet
      fun x hx ↦ inner_mobility_inv_self_nonneg hM (hmapsBar (hΩU (subset_closure hx))) _)
  have hbd_nn : 0 ≤ T * ∫ y,
      bdTaylorFunctional M y (lam y) (rhoBar y) (freeEnergyDeriv M (rhoBar y) - lam y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain :=
    mul_nonneg hT.le (integral_nonneg_of_ae (hfr_ae.mono fun y hy ↦
      bdTaylorFunctional_freeEnergyDeriv_sub_nonneg hM hbd y (hlam_maps hy)
        (hmapsBar (hΩU (frontier_subset_closure hy)))))
  rcases hneq with ⟨x₀, hx₀, hcur_ne⟩ | ⟨y₀, hy₀, hbd_ne⟩
  · linarith [stationary_bulk_dissipation_pos hM hU hΩU hT (hrhoBar.of_le (by norm_num))
      hmapsBar hE.continuousOn hx₀ hcur_ne]
  · linarith [stationary_boundary_dissipation_pos hM hbd hU hΩU hT hstat hrhoBar hmapsBar hE
      hlam_cont hlam_maps hy₀ hbd_ne]

/-- Vanishing of `bdTaylorFunctional` at `rhoBar` whenever `VDeriv rhoBar = 0`. -/
theorem bdTaylorFunctional_eq_zero_of_vDeriv_eq_zero (M : DiffusiveMedium d)
    (y : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} (hV : VDeriv rhoBar = 0) :
    bdTaylorFunctional M y (lam y) (rhoBar y) (VDeriv rhoBar y) = 0 := by
  rw [hV, Pi.zero_apply, bdTaylorFunctional_zero]

/-- Whenever `VDeriv rhoBar = 0`, both the symmetric current `symmCurrent M VDeriv rhoBar` and the
boundary Taylor functional `bdTaylorFunctional M y (lam y) (rhoBar y) (VDeriv rhoBar y)` vanish. -/
theorem stationary_symmCurrent_and_bdTaylor_eq_zero (M : DiffusiveMedium d)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} (hV : VDeriv rhoBar = 0) :
    symmCurrent M VDeriv rhoBar = 0 ∧
      ∀ y, bdTaylorFunctional M y (lam y) (rhoBar y) (VDeriv rhoBar y) = 0 :=
  ⟨symmCurrent_eq_zero_of_vDeriv_eq_zero M hV,
    fun y ↦ bdTaylorFunctional_eq_zero_of_vDeriv_eq_zero M y lam hV⟩

end StationaryHousekeeping

/-! ### 2. Renormalized Work, Equilibrium Consistency, and Clausius Inequality -/

section RenormalizedWorkAndClausius

variable {d : ℕ}

/-- Finite-horizon renormalized work performed over `[0, T]` along a density trajectory `u` with
initial profile `rho`, boundary chemical-potential protocol `lam`, and time-dependent
quasi-potential functional derivative `VDeriv`. -/
def renormalizedWork (M : DiffusiveMedium d)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  freeEnergyFunctional M (u T) - freeEnergyFunctional M rho +
    (∫ t in Set.Icc 0 T, ∫ x in M.domain,
      ⟪symmCurrent M (VDeriv t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M (VDeriv t) (u t) x)⟫_ℝ) +
    ∫ t in Set.Icc 0 T, ∫ y, bdTaylorFunctional M y (lam t y) (u t y) (VDeriv t (u t) y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain

/-- Definitional expansion of `renormalizedWork`. -/
theorem renormalizedWork_def (M : DiffusiveMedium d)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    renormalizedWork M VDeriv lam T rho u =
      freeEnergyFunctional M (u T) - freeEnergyFunctional M rho +
        (∫ t in Set.Icc 0 T, ∫ x in M.domain,
          ⟪symmCurrent M (VDeriv t) (u t) x,
            Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M (VDeriv t) (u t) x)⟫_ℝ) +
        ∫ t in Set.Icc 0 T, ∫ y, bdTaylorFunctional M y (lam t y) (u t y) (VDeriv t (u t) y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by rfl

/-- At `T = 0` with `u 0 = rho`, `renormalizedWork` vanishes. -/
theorem renormalizedWork_zero (M : DiffusiveMedium d)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : u 0 = rho) :
    renormalizedWork M VDeriv lam 0 rho u = 0 := by
  simp [renormalizedWork_def, hu₀]

/-- For constant `(VDeriv, lam)` with `VDeriv rhoBar = 0`, `renormalizedWork` along the constant
stationary trajectory `fun _ ↦ rhoBar` vanishes identically for all `T`. -/
theorem renormalizedWork_stationary_const_eq_zero (M : DiffusiveMedium d)
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    {rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} (hV : VDeriv rhoBar = 0) :
    renormalizedWork M (fun _ ↦ VDeriv) (fun _ ↦ lam) T rhoBar (fun _ ↦ rhoBar) = 0 := by
  obtain ⟨hsymm, hbd0⟩ := stationary_symmCurrent_and_bdTaylor_eq_zero M lam hV
  rw [renormalizedWork_def, sub_self, hsymm]; simp [hbd0]

/-- Along a path of equilibrium states `(E(t), λ(t), rhoBar(t))`, `renormalizedWork` evaluated with
`eqQuasiPotentialDeriv M (rhoBar t)` coincides with the equilibrium free-energy variation plus bulk
current and boundary chemical-potential dissipation. -/
theorem renormalizedWork_eqQuasiPotentialDeriv_eq_dissipation {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U) {T : ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {rho : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : ∀ t ∈ Set.Icc 0 T, IsEquilibriumState M (E t) (lam t) (rhoBar t))
    (hrhoBar : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (rhoBar t) U ∧ MapsTo (rhoBar t) U M.densityRange)
    (hu : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hlam : ∀ t ∈ Set.Icc 0 T, MapsTo (lam t) (frontier M.domain) M.potentialRange) :
    renormalizedWork M (fun t ↦ eqQuasiPotentialDeriv M (rhoBar t)) lam T rho u =
      freeEnergyFunctional M (u T) - freeEnergyFunctional M rho +
        (∫ t in Set.Icc 0 T, ∫ x in M.domain, ⟪current M (E t) (u t) x,
          Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) +
        ∫ t in Set.Icc 0 T, ∫ y,
          bdTaylorFunctional M y (lam t y) (u t y) (freeEnergyDeriv M (u t y) - lam t y)
            ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  have hfrU : frontier M.domain ⊆ U := frontier_subset_closure.trans hΩU
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  rw [renormalizedWork_def]
  have hbulk := setIntegral_congr_fun (μ := volume) measurableSet_Icc fun t ht ↦
    setIntegral_congr_fun (μ := volume) hM.isBoundedLipschitzDomain.isOpen.measurableSet
      (f := fun x ↦ ⟪symmCurrent M (eqQuasiPotentialDeriv M (rhoBar t)) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹
          (symmCurrent M (eqQuasiPotentialDeriv M (rhoBar t)) (u t) x)⟫_ℝ)
      (g := fun x ↦ ⟪current M (E t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ)
      fun x hx ↦ by
        dsimp only
        rw [symmCurrent_eqQuasiPotentialDeriv_eq_current M hM (heq t ht) hU hΩU
          (hrhoBar t ht).1 (hrhoBar t ht).2 (hu t ht).1 (hu t ht).2 hx]
  have hbd_eq := setIntegral_congr_fun (μ := volume) measurableSet_Icc fun t ht ↦
    integral_congr_ae (μ := TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (f := fun y ↦ bdTaylorFunctional M y (lam t y) (u t y)
        (eqQuasiPotentialDeriv M (rhoBar t) (u t) y))
      (g := fun y ↦ bdTaylorFunctional M y (lam t y) (u t y)
        (freeEnergyDeriv M (u t y) - lam t y))
      (hfr_ae.mono fun y hy ↦ by
        dsimp only
        rw [eqQuasiPotentialDeriv_apply,
          (heq t ht).freeEnergyDeriv_eq_lam_frontier hM hbd hy (hlam t ht hy)
            ((hrhoBar t ht).2 (hfrU hy))])
  rw [hbulk, hbd_eq]

/-- Along any smooth hydrodynamic trajectory driven by equilibrium states `(E(t), λ(t), rhoBar(t))`
on `[0, T]`, `renormalizedWork` with `eqQuasiPotentialDeriv M (rhoBar t)` coincides with the bare
thermodynamic work `workFunctional`. -/
theorem renormalizedWork_eq_workFunctional_of_isEquilibriumState {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 ≤ T) {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {rho : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : ∀ t ∈ Set.Icc 0 T, IsEquilibriumState M (E t) (lam t) (rhoBar t))
    (hrhoBar : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (rhoBar t) U ∧ MapsTo (rhoBar t) U M.densityRange)
    (hu_init : u 0 = rho) (hu_sol : SolvesHydrodynamicEq M E lam (Set.Icc 0 T) u)
    (hu_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (E t) U)
    (hlam_reg : ∀ t ∈ Set.Icc 0 T, ContinuousOn (lam t) (frontier M.domain) ∧
      MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hdom : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C)
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) (Set.Icc 0 T))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
      (freeEnergyDeriv M (u t y) - lam t y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Icc 0 T)) :
    renormalizedWork M (fun t ↦ eqQuasiPotentialDeriv M (rhoBar t)) lam T rho u =
      workFunctional M lam E T u := by
  rw [renormalizedWork_eqQuasiPotentialDeriv_eq_dissipation hM hbd hU hΩU heq hrhoBar
      (fun t ht ↦ ⟨(hu_reg t ht).1.of_le (by norm_num), (hu_reg t ht).2⟩)
      (fun t ht ↦ (hlam_reg t ht).2),
    workFunctional_eq_freeEnergy_diff_add_dissipation hM hbd hU hΩU hT hu_init hu_sol hu_reg
      hE_reg hlam_reg hdom hb_int hbd_int]

/-- Infinite-horizon renormalized work along a trajectory `u` from initial profile `rho` to
asymptotic stationary profile `rhoBar₁`. -/
def totalRenormalizedWork (M : DiffusiveMedium d)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoBar₁ rho : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rho +
    (∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam t y) (u t y) (VDeriv t (u t) y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
    ∫ t in Set.Ici 0, ∫ x in M.domain,
      ⟪symmCurrent M (VDeriv t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M (VDeriv t) (u t) x)⟫_ℝ

/-- Definitional expansion of `totalRenormalizedWork`. -/
theorem totalRenormalizedWork_def (M : DiffusiveMedium d)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoBar₁ rho : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    totalRenormalizedWork M VDeriv lam rhoBar₁ rho u =
      freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rho +
        (∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam t y) (u t y) (VDeriv t (u t) y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
        ∫ t in Set.Ici 0, ∫ x in M.domain,
          ⟪symmCurrent M (VDeriv t) (u t) x,
            Matrix.toEuclideanLin (M.mobility (u t x))⁻¹
              (symmCurrent M (VDeriv t) (u t) x)⟫_ℝ := by rfl

private lemma tendsto_setIntegral_Icc_atTop_sec6 {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ici 0)) :
    Tendsto (fun T ↦ ∫ t in Set.Icc 0 T, f t) atTop (𝓝 (∫ t in Set.Ici 0, f t)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ici 0)
  have hf_int : Integrable f μ := hf
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun T : ℝ ↦ (Set.Icc 0 T).indicator f t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with T hT
    exact (indicator_of_mem (mem_Icc.mpr ⟨ht, hT⟩) f).symm
  refine (tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (Filter.Eventually.of_forall fun _ ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Icc)
    (Filter.Eventually.of_forall fun _ ↦
      Filter.Eventually.of_forall fun t ↦ norm_indicator_le_norm_self f t)
    hf_int.norm hlim).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr Icc_subset_Ici_self]

/-- As `T → +∞`, `renormalizedWork` over `[0, T]` converges to `totalRenormalizedWork` whenever
`freeEnergyFunctional M (u T) → freeEnergyFunctional M rhoBar₁` and the bulk and boundary
dissipation rates are integrable on `[0, ∞)`. -/
theorem tendsto_renormalizedWork_totalRenormalizedWork (M : DiffusiveMedium d)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (rhoBar₁ rho : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF_lim : Tendsto (fun T ↦ freeEnergyFunctional M (u T)) atTop
      (𝓝 (freeEnergyFunctional M rhoBar₁)))
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪symmCurrent M (VDeriv t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M (VDeriv t) (u t) x)⟫_ℝ)
      (Set.Ici 0))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
      (VDeriv t (u t) y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0)) :
    Tendsto (fun T ↦ renormalizedWork M VDeriv lam T rho u) atTop
      (𝓝 (totalRenormalizedWork M VDeriv lam rhoBar₁ rho u)) := by
  simp_rw [renormalizedWork_def, totalRenormalizedWork_def]
  have hlim := ((hF_lim.sub_const (freeEnergyFunctional M rho)).add
    (tendsto_setIntegral_Icc_atTop_sec6 hb_int)).add (tendsto_setIntegral_Icc_atTop_sec6 hbd_int)
  rwa [add_right_comm (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rho)] at hlim

/-- Finite-horizon Clausius inequality for `renormalizedWork` under `HasQuadraticBoundaryTaylor M`
and boundary exponential integrability on `[0, T]`. -/
theorem clausius_inequality_renormalizedWork_Icc {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hQ : HasQuadraticBoundaryTaylor M)
    {VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ} (rho : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_maps : ∀ t ∈ Set.Icc 0 T, MapsTo (u t) (closure M.domain) M.densityRange)
    (hlam_maps : ∀ t ∈ Set.Icc 0 T, MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hexp : ∀ t ∈ Set.Icc 0 T, ∀ y ∈ frontier M.domain,
      Integrable (fun x : ℝ ↦ Real.exp (VDeriv t (u t) y * x))
        (M.bdJumpMeasure (lam t y) (u t y))) :
    freeEnergyFunctional M (u T) - freeEnergyFunctional M rho ≤
      renormalizedWork M VDeriv lam T rho u := by
  rw [renormalizedWork_def]
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hbulk_nn : 0 ≤ ∫ t in Set.Icc 0 T, ∫ x in M.domain,
      ⟪symmCurrent M (VDeriv t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M (VDeriv t) (u t) x)⟫_ℝ :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦
      setIntegral_nonneg hM.isBoundedLipschitzDomain.isOpen.measurableSet fun x hx ↦
        inner_mobility_inv_self_nonneg hM (hu_maps t ht (subset_closure hx)) _
  have hbd_nn : 0 ≤ ∫ t in Set.Icc 0 T, ∫ y,
      bdTaylorFunctional M y (lam t y) (u t y) (VDeriv t (u t) y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦ integral_nonneg_of_ae (hfr_ae.mono fun y hy ↦
      hQ.nonneg y (hlam_maps t ht hy) (hu_maps t ht (frontier_subset_closure hy))
        (hexp t ht y hy))
  linarith

/-- Infinite-horizon Clausius inequality for renormalized work: under `HasQuadraticBoundaryTaylor M`
and exponential integrability of `VDeriv t (u t) y` on `frontier M.domain`,
`freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rho ≤ totalRenormalizedWork`. -/
theorem clausius_inequality_renormalizedWork {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hQ : HasQuadraticBoundaryTaylor M)
    {VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (rhoBar₁ rho : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_maps : ∀ t ∈ Set.Ici 0, MapsTo (u t) (closure M.domain) M.densityRange)
    (hlam_maps : ∀ t ∈ Set.Ici 0, MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hexp : ∀ t ∈ Set.Ici 0, ∀ y ∈ frontier M.domain,
      Integrable (fun x : ℝ ↦ Real.exp (VDeriv t (u t) y * x))
        (M.bdJumpMeasure (lam t y) (u t y))) :
    freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rho ≤
      totalRenormalizedWork M VDeriv lam rhoBar₁ rho u := by
  rw [totalRenormalizedWork_def]
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hbd_nn : 0 ≤ ∫ t in Set.Ici 0, ∫ y,
      bdTaylorFunctional M y (lam t y) (u t y) (VDeriv t (u t) y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain :=
    setIntegral_nonneg measurableSet_Ici fun t ht ↦ integral_nonneg_of_ae (hfr_ae.mono fun y hy ↦
      hQ.nonneg y (hlam_maps t ht hy) (hu_maps t ht (frontier_subset_closure hy))
        (hexp t ht y hy))
  have hbulk_nn : 0 ≤ ∫ t in Set.Ici 0, ∫ x in M.domain,
      ⟪symmCurrent M (VDeriv t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M (VDeriv t) (u t) x)⟫_ℝ :=
    setIntegral_nonneg measurableSet_Ici fun t ht ↦
      setIntegral_nonneg hM.isBoundedLipschitzDomain.isOpen.measurableSet fun x hx ↦
        inner_mobility_inv_self_nonneg hM (hu_maps t ht (subset_closure hx)) _
  linarith

end RenormalizedWorkAndClausius

/-! ### 3. Quasi-Static Transformations and Optimality -/

section QuasiStaticNonequilibrium

variable {d : ℕ}

/-- Symmetric-current deviation between the time-rescaled trajectory `u t` and the frozen-time
stationary profile `rhoBar (δ * t)` under driving `VDeriv (δ * t)`. -/
def quasiStaticSymmCurrentDiff (M : DiffusiveMedium d)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoBar u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  symmCurrent M (VDeriv (δ * t)) (u t) x - symmCurrent M (VDeriv (δ * t)) (rhoBar (δ * t)) x

/-- Definitional expansion of `quasiStaticSymmCurrentDiff`. -/
theorem quasiStaticSymmCurrentDiff_def (M : DiffusiveMedium d)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoBar u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ) :
    quasiStaticSymmCurrentDiff M VDeriv rhoBar u δ t = fun x ↦
      symmCurrent M (VDeriv (δ * t)) (u t) x -
        symmCurrent M (VDeriv (δ * t)) (rhoBar (δ * t)) x := by rfl

/-- Pointwise evaluation of `quasiStaticSymmCurrentDiff`. -/
@[simp, grind =]
theorem quasiStaticSymmCurrentDiff_apply (M : DiffusiveMedium d)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoBar u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quasiStaticSymmCurrentDiff M VDeriv rhoBar u δ t x =
      symmCurrent M (VDeriv (δ * t)) (u t) x -
        symmCurrent M (VDeriv (δ * t)) (rhoBar (δ * t)) x := by rfl

/-- When `VDeriv (δ * t) (rhoBar (δ * t)) = 0`, `quasiStaticSymmCurrentDiff` equals the symmetric
current along `u t`. -/
theorem quasiStaticSymmCurrentDiff_eq_symmCurrent (M : DiffusiveMedium d)
    {VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) {δ t : ℝ}
    (hV0 : VDeriv (δ * t) (rhoBar (δ * t)) = 0) :
    quasiStaticSymmCurrentDiff M VDeriv rhoBar u δ t = symmCurrent M (VDeriv (δ * t)) (u t) := by
  ext x; rw [quasiStaticSymmCurrentDiff_apply, symmCurrent_eq_zero_of_vDeriv_eq_zero M hV0,
    Pi.zero_apply, sub_zero]

/-- Rewriting the infinite-horizon bulk symmetric-current dissipation integral in terms of
`quasiStaticSymmCurrentDiff` whenever `VDeriv s (rhoBar s) = 0` for all `s ≥ 0`. -/
theorem bulk_symmCurrent_integral_eq_quasiStaticSymmCurrentDiff (M : DiffusiveMedium d)
    {VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hV0 : ∀ s ≥ 0, VDeriv s (rhoBar s) = 0) :
    (∫ t in Set.Ici 0, ∫ x in M.domain, ⟪symmCurrent M (VDeriv (δ * t)) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M (VDeriv (δ * t)) (u t) x)⟫_ℝ) =
      ∫ t in Set.Ici 0, ∫ x in M.domain, ⟪quasiStaticSymmCurrentDiff M VDeriv rhoBar u δ t x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹
          (quasiStaticSymmCurrentDiff M VDeriv rhoBar u δ t x)⟫_ℝ :=
  setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
    rw [quasiStaticSymmCurrentDiff_eq_symmCurrent M u (hV0 (δ * t) (mul_nonneg hδ ht))]

private lemma compact_mobility_inv_quadratic_bound {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {K_r : Set ℝ} (hKr_sub : K_r ⊆ M.densityRange)
    (hKr : IsCompact K_r) :
    ∃ C_σ ≥ 0, ∀ r ∈ K_r, ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, Matrix.toEuclideanLin (M.mobility r)⁻¹ v⟫_ℝ ≤ C_σ * ‖v‖ ^ 2 := by
  let s : ℝ → ℝ := fun r ↦ ∑ i : Fin d, ∑ j : Fin d, |(M.mobility r)⁻¹ i j|
  have hs_cont : ContinuousOn s K_r := continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuous_abs.comp_continuousOn ((continuousOn_mobility_inv_entry hM i j).mono hKr_sub)
  obtain ⟨Cm, hCm⟩ := hKr.exists_bound_of_continuousOn hs_cont
  refine ⟨max Cm 0, le_max_right _ _, fun r hr v ↦ ?_⟩
  have hsr : s r ≤ max Cm 0 := by
    have hs_nn : 0 ≤ s r := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h := hCm r hr
    rw [Real.norm_of_nonneg hs_nn] at h
    exact h.trans (le_max_left _ _)
  have hinner : ⟪v, Matrix.toEuclideanLin (M.mobility r)⁻¹ v⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, v i * ((M.mobility r)⁻¹ i j * v j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (_ : ℝ) (v i), Finset.mul_sum]
  rw [hinner]
  refine (le_trans ?_ (mul_le_mul_of_nonneg_right hsr (sq_nonneg _)))
  dsimp only [s]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  calc v i * ((M.mobility r)⁻¹ i j * v j)
      ≤ |v i * ((M.mobility r)⁻¹ i j * v j)| := le_abs_self _
    _ = |(M.mobility r)⁻¹ i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
    _ ≤ |(M.mobility r)⁻¹ i j| * (‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = |(M.mobility r)⁻¹ i j| * ‖v‖ ^ 2 := by ring

private lemma integral_le_mul_const_sec6 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ x ∂μ, f x ≤ c) :
    ∫ x, f x ∂μ ≤ μ.real Set.univ * c := by
  by_cases hf : Integrable f μ
  · simpa [integral_const, smul_eq_mul] using integral_mono_ae hf (integrable_const c) h
  · rw [integral_undef hf]; exact mul_nonneg ENNReal.toReal_nonneg hc

private lemma tendsto_integral_quasiStatic_bound_sec6 {T δ₁ γ : ℝ} (K : ℝ)
    (hT : 0 < T) (hδ₁ : 0 < δ₁) (hγ : 0 < γ) {f : ℝ → ℝ → ℝ}
    (hf_int : ∀ δ ∈ Set.Ioo 0 δ₁, IntegrableOn (f δ) (Set.Ici 0))
    (hf_nn : ∀ δ ∈ Set.Ioo 0 δ₁, ∀ t ∈ Set.Ici 0, 0 ≤ f δ t)
    (hf_win : ∀ δ ∈ Set.Ioo 0 δ₁, ∀ t ∈ Set.Icc 0 (T / δ), f δ t ≤ K * δ ^ 2)
    (hf_tail : ∀ δ ∈ Set.Ioo 0 δ₁, ∀ t ≥ T / δ,
      f δ t ≤ K * δ ^ 2 * Real.exp (-2 * γ * (t - T / δ))) :
    Tendsto (fun δ ↦ ∫ t in Set.Ici 0, f δ t) (𝓝[>] 0) (𝓝 0) := by
  have hupper_lim : Tendsto (fun δ : ℝ ↦ K * T * δ + K * δ ^ 2 / (2 * γ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ ↦ K * T * δ + K * δ ^ 2 / (2 * γ)) :=
      (continuous_const.mul continuous_id).add
        ((continuous_const.mul (continuous_id.pow 2)).div_const (2 * γ))
    simpa only [show K * T * (0 : ℝ) + K * (0 : ℝ) ^ 2 / (2 * γ) = 0 by ring] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Filter.Eventually.mono (Ioo_mem_nhdsGT hδ₁) fun δ hδ ↦
      setIntegral_nonneg measurableSet_Ici (hf_nn δ hδ)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁] with δ hδ
  let a : ℝ := T / δ
  have ha : 0 < a := div_pos hT hδ.1
  have hdisj : Disjoint (Set.Icc 0 a) (Set.Ioi a) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  rw [← Icc_union_Ioi_eq_Ici ha.le, setIntegral_union hdisj measurableSet_Ioi
    ((hf_int δ hδ).mono_set Icc_subset_Ici_self) ((hf_int δ hδ).mono_set (Ioi_subset_Ici ha.le))]
  have h1 : (∫ t in Set.Icc 0 a, f δ t) ≤ K * T * δ := by
    have hle := setIntegral_mono_on ((hf_int δ hδ).mono_set Icc_subset_Ici_self)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc (hf_win δ hδ)
    rw [setIntegral_const, Real.volume_real_Icc_of_le ha.le, sub_zero, smul_eq_mul] at hle
    have ha_eq : a * (K * δ ^ 2) = K * T * δ := by dsimp only [a]; field_simp [hδ.1.ne']
    linarith
  let g' : ℝ → ℝ := fun t ↦ Real.exp (-2 * γ * (t - a))
  let G : ℝ → ℝ := fun t ↦ -(1 / (2 * γ)) * Real.exp (-2 * γ * (t - a))
  have hg'_int : IntegrableOn g' (Set.Ioi a) := by
    have hrew : g' = fun t ↦ Real.exp (2 * γ * a) * Real.exp (-(2 * γ) * t) := funext fun t ↦ by
      dsimp only [g']; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]; exact (exp_neg_integrableOn_Ioi a (by positivity : 0 < 2 * γ)).const_mul _
  have hG_deriv : ∀ t ∈ Set.Ici a, HasDerivAt G (g' t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * γ * (τ - a)) (-2 * γ) t := by
      convert ((hasDerivAt_id' t).sub_const a).const_mul (-2 * γ) using 1; ring
    convert hlin.exp.const_mul (-(1 / (2 * γ))) using 1; dsimp only [g']; field_simp [hγ.ne']
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hlin_bot : Tendsto (fun t : ℝ ↦ -2 * γ * (t - a)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_atTop_add_const_right atTop (-a) tendsto_id)
    change Tendsto (fun t ↦ -(1 / (2 * γ)) * (Real.exp ∘ fun τ ↦ -2 * γ * (τ - a)) t) atTop (𝓝 0)
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp hlin_bot).const_mul (-(1 / (2 * γ)))
  have hg'_val : ∫ t in Set.Ioi a, g' t = 1 / (2 * γ) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv (fun _ _ ↦ (Real.exp_pos _).le) hG_lim]
    simp [G]
  have h2 : (∫ t in Set.Ioi a, f δ t) ≤ K * δ ^ 2 / (2 * γ) := by
    have hle := setIntegral_mono_on ((hf_int δ hδ).mono_set (Ioi_subset_Ici ha.le))
      (hg'_int.const_mul (K * δ ^ 2)) measurableSet_Ioi fun t ht ↦ hf_tail δ hδ t ht.le
    rw [integral_const_mul, hg'_val, mul_one_div] at hle; exact hle
  linarith

/-- Quasi-static optimality of renormalized work: under `HasQuadraticBoundaryTaylor M`, compact
density and chemical-potential confinement, and uniform `O(δ)` tracking on `[0, T / δ]` with
exponential relaxation tail on `[T / δ, ∞)` for the symmetric current and `VDeriv`,
`totalRenormalizedWork` converges to
`freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀` as `δ → 0⁺`. -/
theorem tendsto_totalRenormalizedWork_quasiStatic {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hQ : HasQuadraticBoundaryTaylor M)
    {T δ₀ : ℝ} (hT : 0 < T) (hδ₀ : 0 < δ₀)
    {K_l : Set ℝ} (hKl_sub : K_l ⊆ M.potentialRange) (hKl : IsCompact K_l)
    {K_r : Set ℝ} (hKr_sub : K_r ⊆ M.densityRange) (hKr : IsCompact K_r)
    {VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam_K : ∀ s ≥ 0, MapsTo (lam s) (frontier M.domain) K_l)
    (hu_K : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ici 0, MapsTo (u δ t) (closure M.domain) K_r)
    (hexp : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ici 0, ∀ y ∈ frontier M.domain,
      Integrable (fun x : ℝ ↦ Real.exp (VDeriv (δ * t) (u δ t) y * x))
        (M.bdJumpMeasure (lam (δ * t) y) (u δ t y)))
    (hb_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ x in M.domain,
      ⟪symmCurrent M (VDeriv (δ * t)) (u δ t) x,
        Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
          (symmCurrent M (VDeriv (δ * t)) (u δ t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ y,
      bdTaylorFunctional M y (lam (δ * t) y) (u δ t y) (VDeriv (δ * t) (u δ t) y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0))
    (htrack : ∃ C_tr > 0, ∃ γ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Icc 0 (T / δ),
        (∀ x ∈ M.domain, ‖symmCurrent M (VDeriv (δ * t)) (u δ t) x‖ ≤ C_tr * δ) ∧
        (∀ y ∈ frontier M.domain, |VDeriv (δ * t) (u δ t) y| ≤ C_tr * δ)) ∧
      (∀ t ≥ T / δ,
        (∀ x ∈ M.domain,
          ‖symmCurrent M (VDeriv (δ * t)) (u δ t) x‖ ≤
            C_tr * δ * Real.exp (-γ * (t - T / δ))) ∧
        (∀ y ∈ frontier M.domain,
          |VDeriv (δ * t) (u δ t) y| ≤ C_tr * δ * Real.exp (-γ * (t - T / δ))))) :
    Tendsto
      (fun δ ↦ totalRenormalizedWork M (fun t ↦ VDeriv (δ * t)) (fun t ↦ lam (δ * t))
        rhoBar₁ rhoBar₀ (u δ))
      (𝓝[>] 0) (𝓝 (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀)) := by
  obtain ⟨C_σ, hCσ, hmob_bd⟩ := compact_mobility_inv_quadratic_bound hM hKr_sub hKr
  obtain ⟨δ_q, hδ_q, C₀, hC₀, hquad⟩ := hQ.exists_quadratic_bound hKl_sub hKl hKr_sub hKr
  obtain ⟨C_tr, hCtr, γ, hγ, htr⟩ := htrack
  let hΩ := hM.isBoundedLipschitzDomain
  let μ_dom := volume.restrict M.domain
  let σ : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.PDE.euclideanSurfaceMeasure M.domain
  have hfin_dom : IsFiniteMeasure μ_dom := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hfin_σ : IsFiniteMeasure σ := hM.isFiniteMeasure_euclideanSurface
  have hdom_ae : ∀ᵐ x ∂μ_dom, x ∈ M.domain := ae_restrict_mem hΩ.isOpen.measurableSet
  have hfr_ae : ∀ᵐ y ∂σ, y ∈ frontier M.domain := by
    rw [show σ = _ from TauCeti.PDE.euclideanSurfaceMeasure_def M.domain]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  let Kb : ℝ := μ_dom.real Set.univ * (C_σ * C_tr ^ 2)
  have hexp_sq : ∀ t δ : ℝ, (Real.exp (-γ * (t - T / δ))) ^ 2 =
      Real.exp (-2 * γ * (t - T / δ)) := fun t δ ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
  have hbulk_0 : Tendsto (fun δ ↦ ∫ t in Set.Ici 0, ∫ x in M.domain,
      ⟪symmCurrent M (VDeriv (δ * t)) (u δ t) x,
        Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
          (symmCurrent M (VDeriv (δ * t)) (u δ t) x)⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_integral_quasiStatic_bound_sec6 Kb hT hδ₀ hγ hb_int
      (fun δ hδ t ht ↦ setIntegral_nonneg hΩ.isOpen.measurableSet fun x hx ↦
        inner_mobility_inv_self_nonneg hM (hKr_sub (hu_K δ hδ t ht (subset_closure hx))) _)
      (fun δ hδ t ht ↦ ?_) (fun δ hδ t ht ↦ ?_)
    · have hle := integral_le_mul_const_sec6 μ_dom (c := C_σ * C_tr ^ 2 * δ ^ 2) (by positivity)
        (hdom_ae.mono fun x hx ↦ by
          have h1 := hmob_bd (u δ t x) (hu_K δ hδ t (Icc_subset_Ici_self ht) (subset_closure hx))
            (symmCurrent M (VDeriv (δ * t)) (u δ t) x)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (((htr δ hδ).1 t ht).1 x hx) 2
          calc _ ≤ C_σ * (C_tr * δ) ^ 2 := h1.trans (mul_le_mul_of_nonneg_left hsq hCσ)
            _ = C_σ * C_tr ^ 2 * δ ^ 2 := by ring)
      dsimp only [Kb]; linarith
    · have ht0 : t ∈ Set.Ici (0 : ℝ) := le_trans (div_nonneg hT.le hδ.1.le) ht
      have hle := integral_le_mul_const_sec6 μ_dom
        (c := C_σ * C_tr ^ 2 * δ ^ 2 * Real.exp (-2 * γ * (t - T / δ))) (by positivity)
        (hdom_ae.mono fun x hx ↦ by
          have h1 := hmob_bd (u δ t x) (hu_K δ hδ t ht0 (subset_closure hx))
            (symmCurrent M (VDeriv (δ * t)) (u δ t) x)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (((htr δ hδ).2 t ht).1 x hx) 2
          calc _ ≤ C_σ * (C_tr * δ * Real.exp (-γ * (t - T / δ))) ^ 2 :=
                h1.trans (mul_le_mul_of_nonneg_left hsq hCσ)
            _ = C_σ * C_tr ^ 2 * δ ^ 2 * (Real.exp (-γ * (t - T / δ))) ^ 2 := by ring
            _ = C_σ * C_tr ^ 2 * δ ^ 2 * Real.exp (-2 * γ * (t - T / δ)) := by rw [hexp_sq])
      dsimp only [Kb]; linarith
  let Kbd : ℝ := σ.real Set.univ * (C₀ * C_tr ^ 2)
  have hbd_0 : Tendsto (fun δ ↦ ∫ t in Set.Ici 0, ∫ y,
      bdTaylorFunctional M y (lam (δ * t) y) (u δ t y) (VDeriv (δ * t) (u δ t) y) ∂σ)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_integral_quasiStatic_bound_sec6 Kbd hT (lt_min hδ₀ (div_pos hδ_q hCtr)) hγ
      (fun δ hδ ↦ hbd_int δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩)
      (fun δ hδ t ht ↦ integral_nonneg_of_ae (hfr_ae.mono fun y hy ↦ by
        have hδ0 : δ ∈ Set.Ioo 0 δ₀ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
        exact hQ.nonneg y (hKl_sub (hlam_K (δ * t) (mul_nonneg hδ.1.le ht) hy))
          (hKr_sub (hu_K δ hδ0 t ht (frontier_subset_closure hy))) (hexp δ hδ0 t ht y hy)))
      (fun δ hδ t ht ↦ ?_) (fun δ hδ t ht ↦ ?_)
    · have hδ0 : δ ∈ Set.Ioo 0 δ₀ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
      have hCtr_δ : C_tr * δ ≤ δ_q :=
        ((lt_div_iff₀' hCtr).mp (hδ.2.trans_le (min_le_right _ _))).le
      have hle := integral_le_mul_const_sec6 σ (c := C₀ * C_tr ^ 2 * δ ^ 2) (by positivity)
        (hfr_ae.mono fun y hy ↦ by
          have hp := ((htr δ hδ0).1 t ht).2 y hy
          have hq := hquad y hy _ (hlam_K _ (mul_nonneg hδ.1.le ht.1) hy) _
            (hu_K δ hδ0 t (Icc_subset_Ici_self ht) (frontier_subset_closure hy)) _ (hp.trans hCtr_δ)
          have hsq : (VDeriv (δ * t) (u δ t) y) ^ 2 ≤ (C_tr * δ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
          calc _ ≤ C₀ * (C_tr * δ) ^ 2 := hq.trans (mul_le_mul_of_nonneg_left hsq hC₀)
            _ = C₀ * C_tr ^ 2 * δ ^ 2 := by ring)
      dsimp only [Kbd]; linarith
    · have hδ0 : δ ∈ Set.Ioo 0 δ₀ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
      have hCtr_δ : C_tr * δ ≤ δ_q :=
        ((lt_div_iff₀' hCtr).mp (hδ.2.trans_le (min_le_right _ _))).le
      have ht0 : t ∈ Set.Ici (0 : ℝ) := le_trans (div_nonneg hT.le hδ.1.le) ht
      have hle := integral_le_mul_const_sec6 σ
        (c := C₀ * C_tr ^ 2 * δ ^ 2 * Real.exp (-2 * γ * (t - T / δ))) (by positivity)
        (hfr_ae.mono fun y hy ↦ by
          have hp := ((htr δ hδ0).2 t ht).2 y hy
          have hexp1 : Real.exp (-γ * (t - T / δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hp_le : |VDeriv (δ * t) (u δ t) y| ≤ δ_q :=
            hp.trans ((mul_le_of_le_one_right (mul_nonneg hCtr.le hδ.1.le) hexp1).trans hCtr_δ)
          have hq := hquad y hy _ (hlam_K _ (mul_nonneg hδ.1.le ht0) hy) _
            (hu_K δ hδ0 t ht0 (frontier_subset_closure hy)) _ hp_le
          have hsq : (VDeriv (δ * t) (u δ t) y) ^ 2 ≤
              (C_tr * δ * Real.exp (-γ * (t - T / δ))) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
          calc _ ≤ C₀ * (C_tr * δ * Real.exp (-γ * (t - T / δ))) ^ 2 :=
                hq.trans (mul_le_mul_of_nonneg_left hsq hC₀)
            _ = C₀ * C_tr ^ 2 * δ ^ 2 * (Real.exp (-γ * (t - T / δ))) ^ 2 := by ring
            _ = C₀ * C_tr ^ 2 * δ ^ 2 * Real.exp (-2 * γ * (t - T / δ)) := by rw [hexp_sq])
      dsimp only [Kbd]; linarith
  simp_rw [totalRenormalizedWork_def]
  simpa only [add_zero] using (tendsto_const_nhds.add hbd_0).add hbulk_0

/-- Quasi-static optimality formulated directly in terms of `quasiStaticSymmCurrentDiff` and the
deviations from the frozen stationary profiles `rhoBar (δ * t)` on `[0, T / δ]` and `rhoBar₁` on
`[T / δ, ∞)`. -/
theorem tendsto_totalRenormalizedWork_quasiStatic_of_diff {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hQ : HasQuadraticBoundaryTaylor M)
    {T δ₀ : ℝ} (hT : 0 < T) (hδ₀ : 0 < δ₀)
    {K_l : Set ℝ} (hKl_sub : K_l ⊆ M.potentialRange) (hKl : IsCompact K_l)
    {K_r : Set ℝ} (hKr_sub : K_r ⊆ M.densityRange) (hKr : IsCompact K_r)
    {VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam rhoBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : ∀ s ≥ 0, VDeriv s (rhoBar s) = 0) (hpost : ∀ s ≥ T, rhoBar s = rhoBar₁)
    (hlam_K : ∀ s ≥ 0, MapsTo (lam s) (frontier M.domain) K_l)
    (hu_K : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ici 0, MapsTo (u δ t) (closure M.domain) K_r)
    (hexp : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ici 0, ∀ y ∈ frontier M.domain,
      Integrable (fun x : ℝ ↦ Real.exp (VDeriv (δ * t) (u δ t) y * x))
        (M.bdJumpMeasure (lam (δ * t) y) (u δ t y)))
    (hb_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ x in M.domain,
      ⟪symmCurrent M (VDeriv (δ * t)) (u δ t) x,
        Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
          (symmCurrent M (VDeriv (δ * t)) (u δ t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ y,
      bdTaylorFunctional M y (lam (δ * t) y) (u δ t y) (VDeriv (δ * t) (u δ t) y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0))
    (htrack_diff : ∃ C_tr > 0, ∃ γ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Icc 0 (T / δ),
        (∀ x ∈ M.domain, ‖quasiStaticSymmCurrentDiff M VDeriv rhoBar (u δ) δ t x‖ ≤ C_tr * δ) ∧
        (∀ y ∈ frontier M.domain,
          |VDeriv (δ * t) (u δ t) y - VDeriv (δ * t) (rhoBar (δ * t)) y| ≤ C_tr * δ)) ∧
      (∀ t ≥ T / δ,
        (∀ x ∈ M.domain, ‖symmCurrent M (VDeriv (δ * t)) (u δ t) x -
          symmCurrent M (VDeriv (δ * t)) rhoBar₁ x‖ ≤ C_tr * δ * Real.exp (-γ * (t - T / δ))) ∧
        (∀ y ∈ frontier M.domain, |VDeriv (δ * t) (u δ t) y - VDeriv (δ * t) rhoBar₁ y| ≤
          C_tr * δ * Real.exp (-γ * (t - T / δ))))) :
    Tendsto
      (fun δ ↦ totalRenormalizedWork M (fun t ↦ VDeriv (δ * t)) (fun t ↦ lam (δ * t))
        rhoBar₁ rhoBar₀ (u δ))
      (𝓝[>] 0) (𝓝 (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀)) := by
  obtain ⟨C_tr, hCtr, γ, hγ, htr⟩ := htrack_diff
  refine tendsto_totalRenormalizedWork_quasiStatic hM hQ hT hδ₀ hKl_sub hKl hKr_sub hKr
    rhoBar₁ rhoBar₀ hlam_K hu_K hexp hb_int hbd_int ⟨C_tr, hCtr, γ, hγ, fun δ hδ ↦ ⟨?_, ?_⟩⟩
  · intro t ht
    have hs : 0 ≤ δ * t := mul_nonneg hδ.1.le ht.1
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hd := ((htr δ hδ).1 t ht).1 x hx
      rwa [quasiStaticSymmCurrentDiff_eq_symmCurrent M (u δ) (hV0 _ hs)] at hd
    · have hd := ((htr δ hδ).1 t ht).2 y hy
      rwa [hV0 _ hs, Pi.zero_apply, sub_zero] at hd
  · intro t ht
    have hsT : δ * t ≥ T := by
      have h := mul_le_mul_of_nonneg_left ht hδ.1.le; rwa [mul_div_cancel₀ T hδ.1.ne'] at h
    have hV1 : VDeriv (δ * t) rhoBar₁ = 0 :=
      hpost (δ * t) hsT ▸ hV0 (δ * t) (le_trans hT.le hsT)
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hd := ((htr δ hδ).2 t ht).1 x hx
      rwa [symmCurrent_eq_zero_of_vDeriv_eq_zero M hV1, Pi.zero_apply, sub_zero] at hd
    · have hd := ((htr δ hδ).2 t ht).2 y hy
      rwa [hV1, Pi.zero_apply, sub_zero] at hd

end QuasiStaticNonequilibrium

/-! ### 4. Relaxation Path: Excess Renormalized Work Equals Quasi-Potential -/

section RelaxationAndQuasiPotential

variable {d : ℕ}

/-- Excess renormalized work along a relaxation trajectory `u` starting at `rhoBar₀` and relaxing
under time-independent driving `(VDeriv₁, lam₁)` toward `rhoBar₁`, defined as
`totalRenormalizedWork` minus `freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀`. -/
def renormalizedExcessWork (M : DiffusiveMedium d)
    (VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  totalRenormalizedWork M (fun _ ↦ VDeriv₁) (fun _ ↦ lam₁) rhoBar₁ rhoBar₀ u -
    (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀)

/-- Definitional expansion of `renormalizedExcessWork`. -/
theorem renormalizedExcessWork_def (M : DiffusiveMedium d)
    (VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    renormalizedExcessWork M VDeriv₁ lam₁ rhoBar₁ rhoBar₀ u =
      totalRenormalizedWork M (fun _ ↦ VDeriv₁) (fun _ ↦ lam₁) rhoBar₁ rhoBar₀ u -
        (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀) := by rfl

/-- `renormalizedExcessWork` equals the sum of the boundary Taylor and bulk symmetric-current
dissipation integrals over `[0, ∞)`. -/
theorem renormalizedExcessWork_eq_dissipation (M : DiffusiveMedium d)
    (VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    renormalizedExcessWork M VDeriv₁ lam₁ rhoBar₁ rhoBar₀ u =
      (∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
      ∫ t in Set.Ici 0, ∫ x in M.domain,
        ⟪symmCurrent M VDeriv₁ (u t) x,
          Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ := by
  rw [renormalizedExcessWork_def, totalRenormalizedWork_def]; ring

/-- Nonnegativity of `renormalizedExcessWork` under `HasQuadraticBoundaryTaylor M` and boundary
exponential integrability. -/
theorem renormalizedExcessWork_nonneg {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hQ : HasQuadraticBoundaryTaylor M)
    {VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam₁ : EuclideanSpace ℝ (Fin d) → ℝ} (rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_maps : ∀ t ∈ Set.Ici 0, MapsTo (u t) (closure M.domain) M.densityRange)
    (hlam₁ : MapsTo lam₁ (frontier M.domain) M.potentialRange)
    (hexp : ∀ t ∈ Set.Ici 0, ∀ y ∈ frontier M.domain,
      Integrable (fun x : ℝ ↦ Real.exp (VDeriv₁ (u t) y * x))
        (M.bdJumpMeasure (lam₁ y) (u t y))) :
    0 ≤ renormalizedExcessWork M VDeriv₁ lam₁ rhoBar₁ rhoBar₀ u := by
  rw [renormalizedExcessWork_def, sub_nonneg]
  exact clausius_inequality_renormalizedWork hM hQ rhoBar₁ rhoBar₀ hu_maps (fun _ _ ↦ hlam₁) hexp

/-- Instantaneous Hamilton–Jacobi orthogonality split: writing
`symmCurrent = current - antiSymmCurrent` and applying
`integral_antiSymm_inv_mobility_symm_eq_surface_integral` under `SolvesHamiltonJacobi` decomposes
the bulk symmetric-current dissipation into `∫_Ω ⟪J_{E₁}, σ⁻¹ J^s⟫ dx` minus the boundary moment
integral `∫_{∂Ω} bdMoment * κ dS`. -/
theorem symmCurrent_dissipation_eq_current_sub_surface {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hE₁ : ContinuousOn E₁ U)
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U M.densityRange)
    (hV : ContDiffOn ℝ 1 (VDeriv₁ rho) U) (hHJ : SolvesHamiltonJacobi M E₁ lam₁ VDeriv₁ rho) :
    (∫ x in M.domain, ⟪symmCurrent M VDeriv₁ rho x,
        Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv₁ rho x)⟫_ℝ) =
      (∫ x in M.domain, ⟪current M E₁ rho x,
        Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv₁ rho x)⟫_ℝ) -
      ∫ y, bdMoment M (lam₁ y) (rho y) (VDeriv₁ rho y) * M.kappa y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  let hΩ := hM.isBoundedLipschitzDomain
  have hgV := continuousOn_gradient_of_contDiffOn_sec6 hU hV
  have hcur_c : ContinuousOn (current M E₁ rho) U := by
    have hD := continuousOn_toEuclideanLin_comp_sec6 M.diffusivity
      (fun i j ↦ (hM.contDiffOn_diffusivity i j).continuousOn) hrho.continuousOn hmaps
      (continuousOn_gradient_of_contDiffOn_sec6 hU hrho)
    have hS := continuousOn_toEuclideanLin_comp_sec6 M.mobility
      (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) hrho.continuousOn hmaps hE₁
    exact (hD.neg.add hS).congr fun x _ ↦ (current_apply M E₁ rho x).symm
  have hSV_c := continuousOn_toEuclideanLin_comp_sec6 M.mobility
    (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) hrho.continuousOn hmaps hgV
  have hinv_symm : ∀ x ∈ M.domain,
      Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv₁ rho x) =
        -∇ (VDeriv₁ rho) x := fun x hx ↦ by
    rw [symmCurrent_apply, map_neg,
      posDef_toEuclideanLin_inv_cancel_left (hM.posDef_mobility (hmaps (hΩU (subset_closure hx))))]
  have hint_cur : IntegrableOn (fun x ↦ ⟪current M E₁ rho x,
      Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv₁ rho x)⟫_ℝ) M.domain :=
    ((((continuous_inner (𝕜 := ℝ)).comp_continuousOn (hcur_c.prodMk hgV.neg)).mono
      hΩU).integrableOn_compact hM.isCompact_closure_domain |>.mono_set subset_closure).congr_fun
      (fun x hx ↦ by dsimp only [Function.comp_apply, Pi.neg_apply]; rw [← hinv_symm x hx])
      hΩ.isOpen.measurableSet
  have ha_c : ContinuousOn (antiSymmCurrent M E₁ VDeriv₁ rho) U :=
    (hcur_c.add hSV_c).congr fun x _ ↦
      antiSymmCurrent_eq_current_add_mobility_grad M E₁ VDeriv₁ rho x
  have hint_anti : IntegrableOn (fun x ↦ ⟪antiSymmCurrent M E₁ VDeriv₁ rho x,
      Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv₁ rho x)⟫_ℝ) M.domain :=
    ((((continuous_inner (𝕜 := ℝ)).comp_continuousOn (ha_c.prodMk hgV.neg)).mono
      hΩU).integrableOn_compact hM.isCompact_closure_domain |>.mono_set subset_closure).congr_fun
      (fun x hx ↦ by dsimp only [Function.comp_apply, Pi.neg_apply]; rw [← hinv_symm x hx])
      hΩ.isOpen.measurableSet
  have hpt : EqOn (fun x ↦ ⟪symmCurrent M VDeriv₁ rho x,
        Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv₁ rho x)⟫_ℝ)
      (fun x ↦ ⟪current M E₁ rho x,
          Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv₁ rho x)⟫_ℝ -
        ⟪antiSymmCurrent M E₁ VDeriv₁ rho x,
          Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv₁ rho x)⟫_ℝ)
      M.domain := fun x _ ↦ by
    have hjs :=
      eq_sub_of_add_eq (current_eq_symmCurrent_add_antiSymmCurrent M E₁ VDeriv₁ rho x).symm
    dsimp only; rw [← inner_sub_left, ← hjs]
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hpt, integral_sub hint_cur hint_anti,
    integral_antiSymm_inv_mobility_symm_eq_surface_integral M hM E₁ lam₁ VDeriv₁ rho
      (hmaps.mono_left (subset_closure.trans hΩU)) hHJ]

/-- Three-term representation of `renormalizedExcessWork` along a trajectory satisfying
`SolvesHamiltonJacobi` at each `t ≥ 0`. -/
theorem renormalizedExcessWork_eq_three_terms {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam₁ rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hE₁ : ContinuousOn E₁ U)
    (hu_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 1 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hV_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 1 (VDeriv₁ (u t)) U)
    (hHJ : ∀ t ∈ Set.Ici 0, SolvesHamiltonJacobi M E₁ lam₁ VDeriv₁ (u t))
    (hcur_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M E₁ (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ)
      (Set.Ici 0))
    (hmom_int : IntegrableOn (fun t ↦ ∫ y, bdMoment M (lam₁ y) (u t y) (VDeriv₁ (u t) y) * M.kappa y
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0)) :
    renormalizedExcessWork M VDeriv₁ lam₁ rhoBar₁ rhoBar₀ u =
      (∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
      (∫ t in Set.Ici 0, ∫ x in M.domain, ⟪current M E₁ (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ) -
      ∫ t in Set.Ici 0, ∫ y, bdMoment M (lam₁ y) (u t y) (VDeriv₁ (u t) y) * M.kappa y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  rw [renormalizedExcessWork_eq_dissipation]
  have hpt : EqOn (fun t ↦ ∫ x in M.domain, ⟪symmCurrent M VDeriv₁ (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ)
      (fun t ↦ (∫ x in M.domain, ⟪current M E₁ (u t) x,
          Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ) -
        ∫ y, bdMoment M (lam₁ y) (u t y) (VDeriv₁ (u t) y) * M.kappa y
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0) := fun t ht ↦
    symmCurrent_dissipation_eq_current_sub_surface hM hU hΩU hE₁ (hu_reg t ht).1 (hu_reg t ht).2
      (hV_reg t ht) (hHJ t ht)
  rw [setIntegral_congr_fun measurableSet_Ici hpt, integral_sub hcur_int hmom_int]; ring

/-- Spatial integration by parts of the bulk inner product between `current M E₁ (u t)` and
`σ(u t)⁻¹ (symmCurrent M VDeriv₁ (u t))`: cancelling `σ⁻¹` against `-σ ∇(VDeriv₁ (u t))`, applying
Gauss–Green, and substituting the boundary condition of `SolvesHydrodynamicEq` on `frontier`. -/
theorem current_inv_mobility_symmCurrent_eq_div_add_surface {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sol : SolvesHydrodynamicEq M (fun _ ↦ E₁) (fun _ ↦ lam₁) I u) {t : ℝ} (ht : t ∈ I)
    (hE₁ : ContDiffOn ℝ 1 E₁ U) (hu : ContDiffOn ℝ 2 (u t) U)
    (hu_maps : MapsTo (u t) U M.densityRange) (hV : ContDiffOn ℝ 1 (VDeriv₁ (u t)) U) :
    (∫ x in M.domain, ⟪current M E₁ (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ) =
      (∫ x in M.domain, divergence (current M E₁ (u t)) x * VDeriv₁ (u t) x) +
      ∫ y, VDeriv₁ (u t) y * bdMomentDerivP M (lam₁ y) (u t y) 0 * M.kappa y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  let hΩ := hM.isBoundedLipschitzDomain
  let g : EuclideanSpace ℝ (Fin d) → ℝ := VDeriv₁ (u t)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := current M E₁ (u t)
  have hφ : ContDiffOn ℝ 1 φ U := contDiffOn_current_sec6 hM hU hE₁ hu hu_maps
  have hbulk_eq : (∫ x in M.domain,
        ⟪φ x, Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ) =
      -(∫ x in M.domain, ⟪∇ g x, φ x⟫_ℝ) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hpos := hM.posDef_mobility (hu_maps (hΩU (subset_closure hx)))
    dsimp only [g, φ, Pi.neg_apply]
    rw [symmCurrent_apply, map_neg, posDef_toEuclideanLin_inv_cancel_left hpos,
      inner_neg_right, real_inner_comm]
  have hgg' : (∫ x in M.domain, ⟪∇ g x, φ x⟫_ℝ) + (∫ x in M.domain, g x * divergence φ x) =
      ∫ y, g y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    simpa only [divergence_def, outerUnitNormal_def] using
      hΩ.integral_inner_gradient_add_mul_trace_eq_surface hU hΩU hV hφ
  have hdiv_comm : (∫ x in M.domain, g x * divergence φ x) =
      ∫ x in M.domain, divergence φ x * g x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ mul_comm _ _
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hbd_eq : -(∫ y, g y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
      ∫ y, VDeriv₁ (u t) y * bdMomentDerivP M (lam₁ y) (u t y) 0 * M.kappa y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    rw [← integral_neg]
    refine integral_congr_ae (hfr_ae.mono fun y hy ↦ ?_)
    have hbc := (solvesHydrodynamicEq_iff.mp hu_sol).2 t ht y hy
    dsimp only [g, φ, Pi.neg_apply] at *
    rw [hbc, bdHamiltonianDerivF_def, Pi.zero_apply]; ring
  change (∫ x in M.domain,
        ⟪φ x, Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ) =
      (∫ x in M.domain, divergence φ x * g x) +
      ∫ y, VDeriv₁ (u t) y * bdMomentDerivP M (lam₁ y) (u t y) 0 * M.kappa y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain
  linarith [hbulk_eq, hgg', hdiv_comm, hbd_eq]

/-- Instantaneous boundary Taylor cancellation: combining `SolvesHamiltonJacobi`, Gauss–Green, and
`SolvesHydrodynamicEq` reduces the bulk symmetric-current dissipation rate to
`-domainInner M.domain (u_dt t) (VDeriv₁ (u t))` minus the surface integral of
`bdTaylorFunctional`. -/
theorem symmCurrent_dissipation_eq_neg_domainInner_sub_bdTaylor {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sol : SolvesHydrodynamicEq M (fun _ ↦ E₁) (fun _ ↦ lam₁) I u) {t : ℝ} (ht : t ∈ I)
    (hu_dt : ∀ x ∈ M.domain, HasDerivAt (fun s ↦ u s x) (u_dt t x) t)
    (hE₁ : ContDiffOn ℝ 1 E₁ U) (hu : ContDiffOn ℝ 2 (u t) U)
    (hu_maps : MapsTo (u t) U M.densityRange) (hV : ContDiffOn ℝ 1 (VDeriv₁ (u t)) U)
    (hHJ : SolvesHamiltonJacobi M E₁ lam₁ VDeriv₁ (u t))
    (hbd_surf_int : Integrable
      (fun y ↦ bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y))
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain)) :
    (∫ x in M.domain, ⟪symmCurrent M VDeriv₁ (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ) =
      -domainInner M.domain (u_dt t) (VDeriv₁ (u t)) -
      ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  let hΩ := hM.isBoundedLipschitzDomain
  let σ := TauCeti.PDE.euclideanSurfaceMeasure M.domain
  rw [symmCurrent_dissipation_eq_current_sub_surface hM hU hΩU hE₁.continuousOn
      (hu.of_le (by norm_num)) hu_maps hV hHJ,
    current_inv_mobility_symmCurrent_eq_div_add_surface hM hU hΩU hu_sol ht hE₁ hu hu_maps hV]
  have hdiv_eq : (∫ x in M.domain, divergence (current M E₁ (u t)) x * VDeriv₁ (u t) x) =
      -domainInner M.domain (u_dt t) (VDeriv₁ (u t)) := by
    rw [domainInner_def, ← integral_neg]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hdt_eq := (hu_dt x hx).unique ((solvesHydrodynamicEq_iff.mp hu_sol).1 t ht x hx)
    rw [hdt_eq]; ring
  have hfr_ae : ∀ᵐ y ∂σ, y ∈ frontier M.domain := by
    rw [show σ = _ from TauCeti.PDE.euclideanSurfaceMeasure_def M.domain]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hφ : ContDiffOn ℝ 1 (current M E₁ (u t)) U := contDiffOn_current_sec6 hM hU hE₁ hu hu_maps
  have hf1_int : Integrable
      (fun y ↦ VDeriv₁ (u t) y * bdMomentDerivP M (lam₁ y) (u t y) 0 * M.kappa y) σ := by
    refine ((integrable_frontier_mul_inner_outerUnitNormal_sec6 hΩ hΩU
      (hV.continuousOn.mono (frontier_subset_closure.trans hΩU)) hφ.continuousOn).neg).congr
      (hfr_ae.mono fun y hy ↦ ?_)
    have hbc := (solvesHydrodynamicEq_iff.mp hu_sol).2 t ht y hy
    dsimp only [Pi.neg_apply] at *
    rw [hbc, bdHamiltonianDerivF_def, Pi.zero_apply]; ring
  have hf2_int : Integrable
      (fun y ↦ bdMoment M (lam₁ y) (u t y) (VDeriv₁ (u t) y) * M.kappa y) σ := by
    refine (hbd_surf_int.add hf1_int).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]; rw [bdTaylorFunctional_eq_sub]; ring
  have hsurf_sub :
      (∫ y, VDeriv₁ (u t) y * bdMomentDerivP M (lam₁ y) (u t y) 0 * M.kappa y ∂σ) -
        (∫ y, bdMoment M (lam₁ y) (u t y) (VDeriv₁ (u t) y) * M.kappa y ∂σ) =
      -∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y) ∂σ := by
    rw [← integral_sub hf1_int hf2_int, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.neg_apply]; rw [bdTaylorFunctional_eq_sub]; ring
  linarith [hdiv_eq, hsurf_sub]

/-- Boundary-cancellation decomposition of `renormalizedExcessWork` along a relaxation trajectory:
`renormalizedExcessWork` equals `V rhoBar₀` plus and minus the infinite-horizon surface integral of
`bdTaylorFunctional`. -/
theorem renormalizedExcessWork_eq_quasiPotential_add_sub_boundary {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam₁ rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hE₁ : ContDiffOn ℝ 1 E₁ U) (hu_init : u 0 = rhoBar₀)
    (hu_sol : SolvesHydrodynamicEq M (fun _ ↦ E₁) (fun _ ↦ lam₁) (Set.Ici 0) u)
    (hu_dt : ∀ t ∈ Set.Ici 0, ∀ x ∈ M.domain, HasDerivAt (fun s ↦ u s x) (u_dt t x) t)
    (hu_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hV_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 1 (VDeriv₁ (u t)) U)
    (hHJ : ∀ t ∈ Set.Ici 0, SolvesHamiltonJacobi M E₁ lam₁ VDeriv₁ (u t))
    (hbd_surf_int : ∀ t ∈ Set.Ici 0, Integrable
      (fun y ↦ bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y))
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (hV_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivAt (fun τ ↦ V (u τ)) (domainInner M.domain (u_dt t) (VDeriv₁ (u t))) t)
    (hV_bar : V rhoBar₁ = 0)
    (hV_lim : Tendsto (fun T ↦ V (u T)) atTop (𝓝 (V rhoBar₁)))
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪symmCurrent M VDeriv₁ (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y)
      (VDeriv₁ (u t) y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0)) :
    renormalizedExcessWork M VDeriv₁ lam₁ rhoBar₁ rhoBar₀ u =
      V rhoBar₀ +
        (∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) -
        ∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  let A : ℝ → ℝ := fun t ↦ ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y)
    ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain
  let B : ℝ → ℝ := fun t ↦ ∫ x in M.domain, ⟪symmCurrent M VDeriv₁ (u t) x,
    Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ
  let D : ℝ → ℝ := fun t ↦ domainInner M.domain (u_dt t) (VDeriv₁ (u t))
  have hB_pt : EqOn B (fun t ↦ -D t - A t) (Set.Ici 0) := fun t ht ↦
    symmCurrent_dissipation_eq_neg_domainInner_sub_bdTaylor hM hU hΩU hu_sol ht (hu_dt t ht) hE₁
      (hu_reg t ht).1 (hu_reg t ht).2 (hV_reg t ht) (hHJ t ht) (hbd_surf_int t ht)
  have hnegD_int : IntegrableOn (fun t ↦ -D t) (Set.Ici 0) :=
    (hb_int.add hbd_int).congr_fun
      (fun t ht ↦ by dsimp only [Pi.add_apply]; have hb := hB_pt ht; dsimp only at hb; linarith)
      measurableSet_Ici
  have hD_int : IntegrableOn D (Set.Ici 0) :=
    hnegD_int.neg.congr_fun (fun t _ ↦ neg_neg (D t)) measurableSet_Ici
  have hftc_Icc : ∀ T ≥ (0 : ℝ), (∫ t in Set.Icc 0 T, -D t) = V rhoBar₀ - V (u T) := fun T hT ↦ by
    have hcont : ContinuousOn (fun τ ↦ V (u τ)) (Set.Icc 0 T) := fun τ hτ ↦
      (hV_deriv τ (Icc_subset_Ici_self hτ)).continuousAt.continuousWithinAt
    have hD_iint : IntervalIntegrable D volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hD_int.mono_set Icc_subset_Ici_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont
      (fun t ht ↦ hV_deriv t (Ioo_subset_Icc_self.trans Icc_subset_Ici_self ht)) hD_iint
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, hu_init] at hftc
    rw [integral_neg, hftc]; ring
  have hnegD_val : (∫ t in Set.Ici 0, -D t) = V rhoBar₀ := by
    have hrhs : Tendsto (fun T ↦ V rhoBar₀ - V (u T)) atTop (𝓝 (V rhoBar₀)) := by
      have hsub := hV_lim.const_sub (V rhoBar₀); rwa [hV_bar, sub_zero] at hsub
    exact tendsto_nhds_unique ((tendsto_setIntegral_Icc_atTop_sec6 hnegD_int).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono hftc_Icc)) hrhs
  have hB_val : (∫ t in Set.Ici 0, B t) = V rhoBar₀ - ∫ t in Set.Ici 0, A t := by
    rw [setIntegral_congr_fun measurableSet_Ici hB_pt, integral_sub hnegD_int hbd_int, hnegD_val]
  rw [renormalizedExcessWork_eq_dissipation]
  change (∫ t in Set.Ici 0, A t) + (∫ t in Set.Ici 0, B t) =
    V rhoBar₀ + (∫ t in Set.Ici 0, A t) - ∫ t in Set.Ici 0, A t
  linarith [hB_val]

/-- Along a smooth hydrodynamic relaxation trajectory `u` starting at `rhoBar₀` under constant
driving `(E₁, lam₁)` with `SolvesHamiltonJacobi M E₁ lam₁ VDeriv₁ (u t)` and
`V (u T) → V rhoBar₁ = 0` as `T → +∞`, the excess renormalized work equals the quasi-potential
`V rhoBar₀`. -/
theorem renormalizedExcessWork_relaxation_eq_quasiPotential {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam₁ rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {VDeriv₁ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hE₁ : ContDiffOn ℝ 1 E₁ U) (hu_init : u 0 = rhoBar₀)
    (hu_sol : SolvesHydrodynamicEq M (fun _ ↦ E₁) (fun _ ↦ lam₁) (Set.Ici 0) u)
    (hu_dt : ∀ t ∈ Set.Ici 0, ∀ x ∈ M.domain, HasDerivAt (fun s ↦ u s x) (u_dt t x) t)
    (hu_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hV_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 1 (VDeriv₁ (u t)) U)
    (hHJ : ∀ t ∈ Set.Ici 0, SolvesHamiltonJacobi M E₁ lam₁ VDeriv₁ (u t))
    (hbd_surf_int : ∀ t ∈ Set.Ici 0, Integrable
      (fun y ↦ bdTaylorFunctional M y (lam₁ y) (u t y) (VDeriv₁ (u t) y))
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (hV_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivAt (fun τ ↦ V (u τ)) (domainInner M.domain (u_dt t) (VDeriv₁ (u t))) t)
    (hV_bar : V rhoBar₁ = 0)
    (hV_lim : Tendsto (fun T ↦ V (u T)) atTop (𝓝 (V rhoBar₁)))
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪symmCurrent M VDeriv₁ (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (symmCurrent M VDeriv₁ (u t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y)
      (VDeriv₁ (u t) y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0)) :
    renormalizedExcessWork M VDeriv₁ lam₁ rhoBar₁ rhoBar₀ u = V rhoBar₀ := by
  rw [renormalizedExcessWork_eq_quasiPotential_add_sub_boundary hM hU hΩU hE₁ hu_init hu_sol
    hu_dt hu_reg hV_reg hHJ hbd_surf_int hV_deriv hV_bar hV_lim hb_int hbd_int]
  ring

end RelaxationAndQuasiPotential

end Papers.arxiv_2112_01091

end
