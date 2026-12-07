/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2102_01137.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Weak Formulations, Support Inheritance, and Fubini Integrability

Structural properties of energy solutions to the generalized Einstein–de Sitter semilinear damped
wave equation from `Papers/arxiv_2102_01137/Defs.lean`:

## Main declarations

* `Papers.arxiv_2102_01137.IsEnergySolution.ut_one`: recovery of initial velocity
  `u_t(1) = ε • g` from `WeakEq`.
* `Papers.arxiv_2102_01137.IsEnergySolution.weakEq_iff_integratedWeakEq`,
  `Papers.arxiv_2102_01137.IsEnergySolution.integratedWeakEq`: equivalence between `WeakEq`
  and `IntegratedWeakEq`.
* `Papers.arxiv_2102_01137.IsEnergySolution.integrableOn_utJoint_rpow`: local `L^p`
  integrability of `utJoint` on `K ×ˢ [a, b]` for `1 ≤ a ≤ b < T`.
* `Papers.arxiv_2102_01137.HasCompactPropagation.gradient_ae_eq_zero`,
  `Papers.arxiv_2102_01137.HasCompactPropagation.ut_ae_eq_zero`: finite-speed support inheritance
  for weak spatial gradients and time derivatives.
* `Papers.arxiv_2102_01137.HasCompactPropagation.nonlin_mul_weight_fubini`: space-time Fubini
  integrability of `|u_t|^p w` against continuous weights.
* `Papers.arxiv_2102_01137.isEnergySolution_zero`: global zero energy solution witness
  establishing non-vacuity and sharpness of nontrivial data.

## Source correspondence

* `arXiv:2102.01137v2`:
  - ``, ``:
    `Papers.arxiv_2102_01137.IsEnergySolution.integrableOn_utJoint_rpow`,
    `Papers.arxiv_2102_01137.isEnergySolution_zero`
  - `` ↔ ``:
    `Papers.arxiv_2102_01137.IsEnergySolution.weakEq_iff_integratedWeakEq`
  - ``: `Papers.arxiv_2102_01137.HasCompactPropagation.gradient_ae_eq_zero`,
    `Papers.arxiv_2102_01137.HasCompactPropagation.ut_ae_eq_zero`,
    `Papers.arxiv_2102_01137.isEnergySolution_zero`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_01137

open MeasureTheory Set Filter TopologicalSpace Metric Laplacian Gradient
open scoped Distributions ContDiff InnerProductSpace Topology

/-! ### Test-function differential helpers and time integration by parts -/

private def timeDerivTestFunction {N : ℕ} {T : WithTop ℝ} (Φ : 𝓓(timeSliceOpen N T, ℝ)) :
    𝓓(timeSliceOpen N T, ℝ) :=
  LineDeriv.lineDerivOp ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ)) Φ

private theorem timeDerivTestFunction_apply {N : ℕ} {T : WithTop ℝ}
    (Φ : 𝓓(timeSliceOpen N T, ℝ)) (q : EuclideanSpace ℝ (Fin N) × ℝ) :
    timeDerivTestFunction Φ q = timeDeriv Φ q := by
  rw [timeDerivTestFunction, TestFunction.lineDerivOp_apply_eq_fderiv, timeDeriv_def]
  have hcomp : HasDerivAt (fun t ↦ Φ (q.1, t))
      (fderiv ℝ (Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (q.1, q.2) (0, 1)) q.2 := by
    simpa [Function.comp_def] using
      ((Φ.contDiff.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
        (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2)))
  exact hcomp.deriv.symm

private theorem lineDerivOp_fst_apply {N : ℕ} {T : WithTop ℝ} (Ψ : 𝓓(timeSliceOpen N T, ℝ))
    (v x : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    (LineDeriv.lineDerivOp (v, (0 : ℝ)) Ψ) (x, s) =
      fderiv ℝ (fun y ↦ Ψ (y, s)) x v := by
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  have hslice : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (y, s))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
  have hΨ : HasFDerivAt (Ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, s)) (x, s) :=
    (Ψ.contDiff.differentiable (by simp) (x, s)).hasFDerivAt
  have hcomp := DFunLike.congr_fun (hΨ.comp x hslice).fderiv v
  simpa [Function.comp_def] using hcomp.symm

private def spatialLaplacianTestFunction {N : ℕ} {T : WithTop ℝ}
    (Φ : 𝓓(timeSliceOpen N T, ℝ)) : 𝓓(timeSliceOpen N T, ℝ) :=
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  ∑ i : Fin N, LineDeriv.lineDerivOp (b i, (0 : ℝ))
    (LineDeriv.lineDerivOp (b i, (0 : ℝ)) Φ)

private theorem spatialLaplacianTestFunction_apply {N : ℕ} {T : WithTop ℝ}
    (Φ : 𝓓(timeSliceOpen N T, ℝ)) (x : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    spatialLaplacianTestFunction Φ (x, s) = spatialLaplacian Φ (x, s) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hsum : spatialLaplacianTestFunction Φ (x, s) =
      ∑ i : Fin N, (LineDeriv.lineDerivOp (b i, (0 : ℝ))
        (LineDeriv.lineDerivOp (b i, (0 : ℝ)) Φ)) (x, s) := by
    simp [spatialLaplacianTestFunction, b]
  rw [hsum, spatialLaplacian_def]
  have hΦs : ContDiff ℝ 2 (fun y ↦ Φ (y, s)) :=
    (Φ.contDiff.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Φ (y, s))) x :=
    (hΦs.fderiv_right (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lineDerivOp_fst_apply]
  have hfn : (fun y ↦ (LineDeriv.lineDerivOp (b i, (0 : ℝ)) Φ) (y, s)) =
      fun y ↦ fderiv ℝ (fun z ↦ Φ (z, s)) y (b i) :=
    funext fun y ↦ lineDerivOp_fst_apply Φ (b i) y s
  rw [hfn]

private theorem hasDerivAt_ambientToLp_spatialSlice {N : ℕ} {T : WithTop ℝ}
    (Φ : 𝓓(timeSliceOpen N T, ℝ)) (s : ℝ) :
    HasDerivAt
      (fun τ ↦ TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
        (testFunctionSpatialSlice Φ τ))
      (TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
        (testFunctionSpatialSlice (timeDerivTestFunction Φ) s)) s := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  let K : Set (EuclideanSpace ℝ (Fin N)) :=
    Prod.fst '' tsupport (Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
  have hK : IsCompact K := Φ.hasCompactSupport.image continuous_fst
  have hK_fin : (volume : Measure (EuclideanSpace ℝ (Fin N))).real K ≥ 0 := ENNReal.toReal_nonneg
  have hK_lt : (volume : Measure (EuclideanSpace ℝ (Fin N))) K < ⊤ := hK.measure_ne_top.lt_top
  set C : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin N))).real K) ^ (1 / 2 : ℝ) + 1
  have hC : 0 < C := by positivity
  set δ0 : ℝ := ε / (2 * C)
  have hδ0 : 0 < δ0 := by positivity
  have hKC : IsCompact (K ×ˢ closedBall s 1) := hK.prod (isCompact_closedBall s 1)
  have huc : UniformContinuousOn (timeDerivTestFunction Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (K ×ˢ closedBall s 1) :=
    hKC.uniformContinuousOn_of_continuous (timeDerivTestFunction Φ).continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ1, hδ1_pos, huc1⟩ := huc δ0 hδ0
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds s (lt_min zero_lt_one hδ1_pos)] with τ hτ hτne
  rw [mem_compl_singleton_iff] at hτne
  have hτ_dist : |τ - s| < min 1 δ1 := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
  have hτ_1 : |τ - s| ≤ 1 := (hτ_dist.le).trans (min_le_left 1 δ1)
  have hτ_δ1 : |τ - s| < δ1 := lt_of_lt_of_le hτ_dist (min_le_right 1 δ1)
  let Dτ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
    (τ - s)⁻¹ • (testFunctionSpatialSlice Φ τ - testFunctionSpatialSlice Φ s) -
      testFunctionSpatialSlice (timeDerivTestFunction Φ) s
  have hslope_eq : slope
      (fun r ↦ TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
        (testFunctionSpatialSlice Φ r)) s τ -
      TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
        (testFunctionSpatialSlice (timeDerivTestFunction Φ) s) =
      TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) Dτ := by
    rw [slope_def_module, ← map_sub, ← map_smul, ← map_sub]
  rw [dist_eq_norm, hslope_eq]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N), |Dτ x| ≤ K.indicator (fun _ ↦ δ0) x := by
    intro x
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      let φx : ℝ → ℝ := fun r ↦ Φ (x, r) - r * timeDerivTestFunction Φ (x, s)
      have hφx : ∀ r, HasDerivAt φx
          (timeDerivTestFunction Φ (x, r) - timeDerivTestFunction Φ (x, s)) r := fun r ↦ by
        have hcomp : HasDerivAt (fun r' ↦ Φ (x, r')) (timeDerivTestFunction Φ (x, r)) r := by
          rw [timeDerivTestFunction_apply, timeDeriv_def]
          exact ((Φ.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable
            (by simp) r).hasDerivAt
        exact (hcomp.sub ((hasDerivAt_id r).mul_const (timeDerivTestFunction Φ (x, s)))).congr_deriv
          (by simp)
      have hbound : ∀ r ∈ segment ℝ s τ,
          ‖timeDerivTestFunction Φ (x, r) - timeDerivTestFunction Φ (x, s)‖ ≤ δ0 := by
        intro r hr
        have hr_cb : r ∈ closedBall s 1 := by
          rw [mem_closedBall, Real.dist_eq]
          have hrs := segment_subset_uIcc s τ hr
          rcases le_total s τ with hst | hts
          · rw [uIcc_of_le hst] at hrs
            rw [abs_of_nonneg (sub_nonneg.mpr hrs.1)]
            linarith [hrs.2, (abs_le.mp hτ_1).2]
          · rw [uIcc_of_ge hts] at hrs
            rw [abs_of_nonpos (sub_nonpos.mpr hrs.2)]
            linarith [hrs.1, (abs_le.mp hτ_1).1]
        have hd_pair : dist (x, r) (x, s) < δ1 := by
          rw [Prod.dist_eq, Real.dist_eq, dist_self, sup_of_le_right (abs_nonneg _)]
          have hrs := segment_subset_uIcc s τ hr
          rcases le_total s τ with hst | hts
          · rw [uIcc_of_le hst] at hrs
            have hle : |r - s| ≤ |τ - s| := by
              rw [abs_of_nonneg (sub_nonneg.mpr hrs.1), abs_of_nonneg (sub_nonneg.mpr hst)]
              linarith [hrs.2]
            exact hle.trans_lt hτ_δ1
          · rw [uIcc_of_ge hts] at hrs
            have hle : |r - s| ≤ |τ - s| := by
              rw [abs_of_nonpos (sub_nonpos.mpr hrs.2), abs_of_nonpos (sub_nonpos.mpr hts)]
              linarith [hrs.1]
            exact hle.trans_lt hτ_δ1
        exact (huc1 (x, r) ⟨hxK, hr_cb⟩ (x, s) ⟨hxK, mem_closedBall_self zero_le_one⟩ hd_pair).le
      have hmvt := (convex_segment s τ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hφx r).hasDerivWithinAt) (fun r hr ↦ hbound r hr)
        (left_mem_segment ℝ s τ) (right_mem_segment ℝ s τ)
      have hdiff_eq : φx τ - φx s =
          (Φ (x, τ) - Φ (x, s)) - (τ - s) * timeDerivTestFunction Φ (x, s) := by
        dsimp [φx]; ring
      rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hD : Dτ x = (τ - s)⁻¹ * ((Φ (x, τ) - Φ (x, s)) -
          (τ - s) * timeDerivTestFunction Φ (x, s)) := by
        simp only [Dτ, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, testFunctionSpatialSlice_apply]
        have hne : τ - s ≠ 0 := sub_ne_zero.mpr hτne
        field_simp [hne]
      rw [hD, abs_mul, abs_inv]
      have hpos_ts : 0 < |τ - s| := abs_pos.mpr (sub_ne_zero.mpr hτne)
      rw [inv_mul_le_iff₀ hpos_ts, mul_comm |τ - s| δ0]
      exact hmvt
    · rw [indicator_of_notMem hxK]
      have hxΦ1 : Φ (x, τ) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hxK ⟨(x, τ), h, rfl⟩
      have hxΦ2 : Φ (x, s) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hxK ⟨(x, s), h, rfl⟩
      have hxt : timeDerivTestFunction Φ (x, s) = 0 := by
        have hsub : tsupport (timeDerivTestFunction Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) ⊆
            tsupport (Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) := by
          rw [timeDerivTestFunction]
          exact TestFunction.tsupport_lineDerivOp_subset Φ _
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hxK ⟨(x, s), hsub h, rfl⟩
      simp [Dτ, hxΦ1, hxΦ2, hxt]
  have hsq : ‖TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) Dτ‖ ^ 2 ≤
      δ0 ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin N))).real K := by
    rw [TestFunction.norm_ambientToLp_sq]
    have hDτ_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖Dτ x‖ ^ 2) :=
      ((Dτ.continuous.memLp_of_hasCompactSupport Dτ.hasCompactSupport).norm.integrable_sq)
    have hK_int : Integrable (K.indicator (fun _ ↦ δ0 ^ 2))
        (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
      (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK_lt.ne)
    calc ∫ x : EuclideanSpace ℝ (Fin N), ‖Dτ x‖ ^ 2
        ≤ ∫ x : EuclideanSpace ℝ (Fin N), K.indicator (fun _ ↦ δ0 ^ 2) x := by
          refine integral_mono hDτ_int hK_int fun x ↦ ?_
          rw [Real.norm_eq_abs]
          by_cases hxK : x ∈ K
          · rw [indicator_of_mem hxK]
            have h1 := hpt x
            rw [indicator_of_mem hxK] at h1
            nlinarith [abs_nonneg (Dτ x), hδ0.le]
          · have h1 := hpt x
            rw [indicator_of_notMem hxK] at h1 ⊢
            have hz : |Dτ x| = 0 := le_antisymm h1 (abs_nonneg _)
            simp [hz]
      _ = δ0 ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin N))).real K := by
          rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
  have hnorm_le :
      ‖TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) Dτ‖ ≤ δ0 * C := by
    have hK_nonneg : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin N))).real K := hK_fin
    have hrhs_le : δ0 ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin N))).real K ≤
        (δ0 * ((volume : Measure (EuclideanSpace ℝ (Fin N))).real K) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_two ((volume : Measure _).real K ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hK_nonneg]
      norm_num
    have hsqrt := Real.sqrt_le_sqrt (hsq.trans hrhs_le)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
    exact hsqrt.trans (mul_le_mul_of_nonneg_left (by simp [C]) hδ0.le)
  refine lt_of_le_of_lt hnorm_le ?_
  dsimp [δ0]
  rw [show ε / (2 * C) * C = ε / 2 by field_simp [hC.ne']]
  exact half_lt_self hε

private theorem integral_timeDeriv_pairing_ibp {N : ℕ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (hu_cont : ContinuousOn u (timeInterval T))
    (hut_cont : ContinuousOn ut (timeInterval T))
    (hu_deriv : ∀ t ∈ timeInterval T,
      HasDerivWithinAt (fun s ↦ h1ValueToL2 N (u s)) (ut t) (timeInterval T) t)
    (Φ : 𝓓(timeSliceOpen N T, ℝ)) {t : ℝ} (ht : t ∈ timeInterval T) :
    ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), ut s x * Φ (x, s) =
      (∫ x : EuclideanSpace ℝ (Fin N), TauCeti.W1p.value (u t) x * Φ (x, t)) -
        (∫ x : EuclideanSpace ℝ (Fin N), TauCeti.W1p.value (u 1) x * Φ (x, 1)) -
        ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
          TauCeti.W1p.value (u s) x * timeDeriv Φ (x, s) := by
  let γ : ℝ → L2Space N := fun s ↦
    TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (testFunctionSpatialSlice Φ s)
  let γ' : ℝ → L2Space N := fun s ↦
    TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (testFunctionSpatialSlice (timeDerivTestFunction Φ) s)
  let F : ℝ → ℝ := fun s ↦ ⟪h1ValueToL2 N (u s), γ s⟫_ℝ
  have hF_deriv : ∀ s ∈ Icc (1 : ℝ) t,
      HasDerivWithinAt F (⟪ut s, γ s⟫_ℝ + ⟪h1ValueToL2 N (u s), γ' s⟫_ℝ) (Icc 1 t) s := by
    intro s hs
    have hsT : s ∈ timeInterval T := Icc_subset_timeInterval ht hs
    have hu_d : HasDerivWithinAt (fun r ↦ h1ValueToL2 N (u r)) (ut s) (Icc 1 t) s :=
      (hu_deriv s hsT).mono (Icc_subset_timeInterval ht)
    have hγ_d : HasDerivWithinAt γ (γ' s) (Icc 1 t) s :=
      (hasDerivAt_ambientToLp_spatialSlice Φ s).hasDerivWithinAt
    exact (hu_d.inner ℝ hγ_d).congr_deriv (add_comm _ _)
  have hF_cont : ContinuousOn F (Icc 1 t) := by
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_ambientToLp_spatialSlice Φ s).continuousAt
    exact ((h1ValueToL2 N).continuous.comp_continuousOn
      (hu_cont.mono (Icc_subset_timeInterval ht))).inner hγ_cont.continuousOn
  have hG1_cont : ContinuousOn (fun s ↦ ⟪ut s, γ s⟫_ℝ) (Icc 1 t) := by
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_ambientToLp_spatialSlice Φ s).continuousAt
    exact (hut_cont.mono (Icc_subset_timeInterval ht)).inner hγ_cont.continuousOn
  have hG2_cont : ContinuousOn (fun s ↦ ⟪h1ValueToL2 N (u s), γ' s⟫_ℝ) (Icc 1 t) := by
    have hγ'_cont : Continuous γ' := continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_ambientToLp_spatialSlice (timeDerivTestFunction Φ) s).continuousAt
    exact ((h1ValueToL2 N).continuous.comp_continuousOn
      (hu_cont.mono (Icc_subset_timeInterval ht))).inner hγ'_cont.continuousOn
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht).1
  have hFTC : ∫ s in (1 : ℝ)..t, (⟪ut s, γ s⟫_ℝ + ⟪h1ValueToL2 N (u s), γ' s⟫_ℝ) =
      F t - F 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht1 hF_cont ?_
      ((hG1_cont.add hG2_cont).intervalIntegrable_of_Icc ht1)
    intro s hs
    exact ((hF_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hF_eval (r : ℝ) : F r = ∫ x : EuclideanSpace ℝ (Fin N),
      TauCeti.W1p.value (u r) x * Φ (x, r) := by
    dsimp [F, γ]
    rw [TestFunction.inner_ambientToLp]
    refine integral_congr_ae ?_
    filter_upwards [h1ValueToL2_apply_ae (u r)] with x hx
    simp [RCLike.inner_apply, hx, mul_comm]
  have hG1_eval (r : ℝ) : ⟪ut r, γ r⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin N), ut r x * Φ (x, r) := by
    dsimp [γ]
    rw [TestFunction.inner_ambientToLp]
    simp [RCLike.inner_apply, mul_comm]
  have hG2_eval (r : ℝ) : ⟪h1ValueToL2 N (u r), γ' r⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin N), TauCeti.W1p.value (u r) x * timeDeriv Φ (x, r) := by
    dsimp [γ']
    rw [TestFunction.inner_ambientToLp]
    refine integral_congr_ae ?_
    filter_upwards [h1ValueToL2_apply_ae (u r)] with x hx
    simp [RCLike.inner_apply, hx, timeDerivTestFunction_apply, mul_comm]
  rw [intervalIntegral.integral_add (hG1_cont.intervalIntegrable_of_Icc ht1)
    (hG2_cont.intervalIntegrable_of_Icc ht1)] at hFTC
  simp_rw [hG1_eval, hG2_eval, hF_eval] at hFTC
  linarith

private lemma timeDeriv_div_mul_testFunction {N : ℕ} {T : WithTop ℝ} (μ : ℝ)
    (Φ : 𝓓(timeSliceOpen N T, ℝ)) (x : EuclideanSpace ℝ (Fin N)) {s : ℝ} (hs : s ≠ 0) :
    timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) =
      (-μ / s ^ 2) * Φ (x, s) + (μ / s) * timeDeriv Φ (x, s) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ μ / r) (-μ / s ^ 2) s := by
    rw [show (fun r : ℝ ↦ μ / r) = fun r ↦ μ * r⁻¹ by ext r; ring]
    exact ((hasDerivAt_inv hs).const_mul μ).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ Φ (x, r)) (timeDeriv Φ (x, s)) s := by
    rw [timeDeriv_def]
    exact ((Φ.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) s).hasDerivAt
  rw [timeDeriv_def]
  exact (h1.mul h2).deriv

private lemma integral_value_mul_timeDeriv_div_mul {N : ℕ} {T : WithTop ℝ} (μ : ℝ)
    (u : ℝ → H1Space N) (Φ : 𝓓(timeSliceOpen N T, ℝ)) {s : ℝ} (hs : s ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) =
      (-μ / s ^ 2) * ⟪h1ValueToL2 N (u s),
          TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
            (testFunctionSpatialSlice Φ s)⟫_ℝ +
        (μ / s) * ⟪h1ValueToL2 N (u s),
          TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
            (testFunctionSpatialSlice (timeDerivTestFunction Φ) s)⟫_ℝ := by
  let sp := testFunctionSpatialSlice Φ s
  let td := testFunctionSpatialSlice (timeDerivTestFunction Φ) s
  have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (-μ / s ^ 2) * (TauCeti.W1p.value (u s) x * Φ (x, s))) :=
    ((TauCeti.W1p.memLp_value (u s)).integrable_mul
      (sp.continuous.memLp_of_hasCompactSupport (p := 2) sp.hasCompactSupport)).const_mul
      (-μ / s ^ 2) |>.congr (by filter_upwards with x; simp [sp])
  have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (μ / s) * (TauCeti.W1p.value (u s) x * timeDeriv Φ (x, s))) :=
    ((TauCeti.W1p.memLp_value (u s)).integrable_mul
      (td.continuous.memLp_of_hasCompactSupport (p := 2) td.hasCompactSupport)).const_mul
      (μ / s) |>.congr (by filter_upwards with x; simp [td, timeDerivTestFunction_apply])
  have h1' : (-μ / s ^ 2) * ⟪h1ValueToL2 N (u s), TestFunction.ambientToLp 2 volume sp⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin N),
        (-μ / s ^ 2) * (TauCeti.W1p.value (u s) x * Φ (x, s)) := by
    rw [TestFunction.inner_ambientToLp, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1ValueToL2_apply_ae (u s)] with x hx
    simp [RCLike.inner_apply, hx, sp, mul_comm]
  have h2' : (μ / s) * ⟪h1ValueToL2 N (u s), TestFunction.ambientToLp 2 volume td⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin N),
        (μ / s) * (TauCeti.W1p.value (u s) x * timeDeriv Φ (x, s)) := by
    rw [TestFunction.inner_ambientToLp, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1ValueToL2_apply_ae (u s)] with x hx
    simp [RCLike.inner_apply, hx, td, timeDerivTestFunction_apply, mul_comm]
  rw [h1', h2', ← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [timeDeriv_div_mul_testFunction μ Φ x hs]
  ring

private theorem integral_damping_pairing_ibp {N : ℕ} {T : WithTop ℝ} (μ : ℝ)
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (hu_cont : ContinuousOn u (timeInterval T))
    (hut_cont : ContinuousOn ut (timeInterval T))
    (hu_deriv : ∀ t ∈ timeInterval T,
      HasDerivWithinAt (fun s ↦ h1ValueToL2 N (u s)) (ut t) (timeInterval T) t)
    (Φ : 𝓓(timeSliceOpen N T, ℝ)) {t : ℝ} (ht : t ∈ timeInterval T) :
    ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), (μ / s) * ut s x * Φ (x, s) =
      (∫ x : EuclideanSpace ℝ (Fin N), (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t)) -
        (∫ x : EuclideanSpace ℝ (Fin N), μ * TauCeti.W1p.value (u 1) x * Φ (x, 1)) -
        ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
          TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) := by
  let γ0 : ℝ → L2Space N := fun s ↦
    TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (testFunctionSpatialSlice Φ s)
  let γ0' : ℝ → L2Space N := fun s ↦
    TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (testFunctionSpatialSlice (timeDerivTestFunction Φ) s)
  let γ : ℝ → L2Space N := fun s ↦ (μ / s) • γ0 s
  let γ' : ℝ → L2Space N := fun s ↦ (μ / s) • γ0' s + (-μ / s ^ 2) • γ0 s
  have hγ_deriv : ∀ s ∈ Icc (1 : ℝ) t, HasDerivAt γ (γ' s) s := by
    intro s hs
    have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
    have hcoeff : HasDerivAt (fun r : ℝ ↦ μ / r) (-μ / s ^ 2) s := by
      rw [show (fun r : ℝ ↦ μ / r) = fun r ↦ μ * r⁻¹ by ext r; ring]
      exact ((hasDerivAt_inv hs_pos.ne').const_mul μ).congr_deriv (by ring)
    exact hcoeff.smul (hasDerivAt_ambientToLp_spatialSlice Φ s)
  let F : ℝ → ℝ := fun s ↦ ⟪h1ValueToL2 N (u s), γ s⟫_ℝ
  have hF_deriv : ∀ s ∈ Icc (1 : ℝ) t,
      HasDerivWithinAt F (⟪ut s, γ s⟫_ℝ + ⟪h1ValueToL2 N (u s), γ' s⟫_ℝ) (Icc 1 t) s := by
    intro s hs
    have hu_d : HasDerivWithinAt (fun r ↦ h1ValueToL2 N (u r)) (ut s) (Icc 1 t) s :=
      (hu_deriv s (Icc_subset_timeInterval ht hs)).mono (Icc_subset_timeInterval ht)
    exact (hu_d.inner ℝ (hγ_deriv s hs).hasDerivWithinAt).congr_deriv (add_comm _ _)
  have hγ_cont : ContinuousOn γ (Icc 1 t) := fun s hs ↦
    (hγ_deriv s hs).continuousAt.continuousWithinAt
  have hγ'_cont : ContinuousOn γ' (Icc 1 t) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ (-μ / s ^ 2)) (Icc 1 t) :=
      continuousOn_const.div (continuousOn_pow 2) fun s hs ↦
        pow_ne_zero 2 (zero_lt_one.trans_le hs.1).ne'
    have h2 : ContinuousOn (fun s : ℝ ↦ μ / s) (Icc 1 t) :=
      continuousOn_const.div continuousOn_id fun s hs ↦ (zero_lt_one.trans_le hs.1).ne'
    have hγ0_cont : Continuous γ0 := continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_ambientToLp_spatialSlice Φ s).continuousAt
    have hγ0'_cont : Continuous γ0' := continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_ambientToLp_spatialSlice (timeDerivTestFunction Φ) s).continuousAt
    exact (h2.smul hγ0'_cont.continuousOn).add (h1.smul hγ0_cont.continuousOn)
  have hu_icc : ContinuousOn (fun s ↦ h1ValueToL2 N (u s)) (Icc 1 t) :=
    (h1ValueToL2 N).continuous.comp_continuousOn (hu_cont.mono (Icc_subset_timeInterval ht))
  have hF_cont : ContinuousOn F (Icc 1 t) := hu_icc.inner hγ_cont
  have hG1_cont : ContinuousOn (fun s ↦ ⟪ut s, γ s⟫_ℝ) (Icc 1 t) :=
    (hut_cont.mono (Icc_subset_timeInterval ht)).inner hγ_cont
  have hG2_cont : ContinuousOn (fun s ↦ ⟪h1ValueToL2 N (u s), γ' s⟫_ℝ) (Icc 1 t) :=
    hu_icc.inner hγ'_cont
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht).1
  have hFTC : ∫ s in (1 : ℝ)..t, (⟪ut s, γ s⟫_ℝ + ⟪h1ValueToL2 N (u s), γ' s⟫_ℝ) =
      F t - F 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht1 hF_cont ?_
      ((hG1_cont.add hG2_cont).intervalIntegrable_of_Icc ht1)
    intro s hs
    exact ((hF_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hF_eval (r : ℝ) : F r =
      ∫ x : EuclideanSpace ℝ (Fin N), (μ / r) * TauCeti.W1p.value (u r) x * Φ (x, r) := by
    dsimp [F, γ, γ0]
    rw [inner_smul_right, TestFunction.inner_ambientToLp, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1ValueToL2_apply_ae (u r)] with x hx
    simp [RCLike.inner_apply, hx]; ring
  have hG1_eval (r : ℝ) : ⟪ut r, γ r⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin N), (μ / r) * ut r x * Φ (x, r) := by
    dsimp [γ, γ0]
    rw [inner_smul_right, TestFunction.inner_ambientToLp, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [RCLike.inner_apply]; ring
  have hG2_eval (r : ℝ) (hr : 1 ≤ r) : ⟪h1ValueToL2 N (u r), γ' r⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u r) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, r) := by
    rw [integral_value_mul_timeDeriv_div_mul μ u Φ (zero_lt_one.trans_le hr).ne']
    dsimp [γ', γ0, γ0']
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring
  rw [intervalIntegral.integral_add (hG1_cont.intervalIntegrable_of_Icc ht1)
    (hG2_cont.intervalIntegrable_of_Icc ht1)] at hFTC
  have hcongr2 : ∫ s in (1 : ℝ)..t, ⟪h1ValueToL2 N (u s), γ' s⟫_ℝ =
      ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht1] at hs
    exact hG2_eval s hs.1
  simp_rw [hG1_eval, hF_eval] at hFTC
  rw [hcongr2] at hFTC
  simp only [div_one] at hFTC
  linarith

/-! ### Main consequences of `IsEnergySolution` and `HasCompactPropagation` -/

/-- For an energy solution `u`, testing `WeakEq` at `t = 1` recovers the initial velocity
condition `u_t(1) = ε • g` in `L²(ℝ^N)`. -/
theorem IsEnergySolution.ut_one {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (h : IsEnergySolution N k μ pExp f g ε T u ut) :
    ut 1 = ε • g := by
  obtain ⟨utJoint, _, _, _, hweak⟩ := h.exists_utJoint
  have h1T : (1 : WithTop ℝ) < T := h.one_lt_T
  obtain ⟨rT, hrT1, hrTT⟩ : ∃ rT : ℝ, 1 < rT ∧ (rT : WithTop ℝ) < T := by
    cases T with
    | top => exact ⟨2, one_lt_two, WithTop.coe_lt_top _⟩
    | coe b =>
        have hb : (1 : ℝ) < b := WithTop.coe_lt_coe.mp h1T
        exact ⟨(1 + b) / 2, by linarith, WithTop.coe_lt_coe.mpr (by linarith)⟩
  let O : Opens ℝ := ⟨Iio rT, isOpen_Iio⟩
  obtain ⟨ηfun, hη_cd, _, hη_one, hη_supp, hη_ts⟩ :=
    isCompact_singleton.exists_contDiff_cutoff (U := (O : Set ℝ)) O.isOpen
      (fun x hx ↦ by rw [mem_singleton_iff.mp hx]; exact hrT1)
  let η : 𝓓(O, ℝ) := ⟨ηfun, hη_cd, hη_supp, hη_ts⟩
  have hprod_sub : ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) ×ˢ (O : Set ℝ) ⊆
      (timeSliceOpen N T : Set (EuclideanSpace ℝ (Fin N) × ℝ)) := by
    rintro ⟨x, s⟩ ⟨_, hsO⟩
    exact mem_timeSliceOpen.mpr (lt_trans (WithTop.coe_lt_coe.mpr hsO) hrTT)
  apply Lp.ext
  have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦ ut 1 x - ε * g x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x : EuclideanSpace ℝ (Fin N) ↦ ut 1 x - ε * g x) ?_ ?_
    · exact ((Lp.memLp (ut 1)).sub ((Lp.memLp g).const_smul ε)).locallyIntegrable
        (by norm_num : (1 : ENNReal) ≤ 2)
    · intro φ hφ hφc
      let φTest : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
        ⟨φ, hφ, hφc, subset_univ _⟩
      let Φ : 𝓓(timeSliceOpen N T, ℝ) := TestFunction.prodSMulCLM η hprod_sub φTest
      have heq1 := ((weakEq_iff.mp hweak) Φ 1 (one_mem_timeInterval h1T)).2
      simp only [intervalIntegral.integral_same, sub_zero, add_zero] at heq1
      have hη1 : ηfun 1 = 1 := interior_subset (hη_one (mem_singleton (1 : ℝ)))
      have hΦ1 : ∀ x, Φ (x, 1) = φ x := fun x ↦ by
        simp [Φ, TestFunction.prodSMulCLM_apply, η, hη1, φTest]
      simp_rw [hΦ1] at heq1
      have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ φ x * ut 1 x) :=
        (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc).integrable_mul (Lp.memLp (ut 1))
      have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ φ x * (ε * g x)) :=
        (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc).integrable_mul
          ((Lp.memLp g).const_mul ε)
      have hdiff : ∫ x : EuclideanSpace ℝ (Fin N), φ x * (ut 1 x - ε * g x) =
          (∫ x, φ x * ut 1 x) - ∫ x, φ x * (ε * g x) := by
        simpa [mul_sub] using integral_sub hi1 hi2
      rw [show (fun x ↦ φ x • (ut 1 x - ε * g x)) = fun x ↦ φ x * (ut 1 x - ε * g x) by
        ext x; simp [smul_eq_mul]]
      rw [hdiff]
      have h2 : ∫ x : EuclideanSpace ℝ (Fin N), φ x * (ε * g x) =
          ε * ∫ x : EuclideanSpace ℝ (Fin N), g x * φ x := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      have h1 : ∫ x : EuclideanSpace ℝ (Fin N), φ x * ut 1 x =
          ∫ x : EuclideanSpace ℝ (Fin N), ut 1 x * φ x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [h1, h2]
      exact sub_eq_zero.mpr (sub_eq_zero.mp heq1)
  have hsmul : ⇑(ε • g) =ᵐ[volume] fun x ↦ ε * g x := Lp.coeFn_smul ε g
  filter_upwards [hae, hsmul] with x hx hsg
  rw [Pi.zero_apply] at hx
  rw [hsg]
  exact sub_eq_zero.mp hx

private lemma integral_laplacian_pairing_eq_neg {N : ℕ} {T : WithTop ℝ} (u : ℝ → H1Space N)
    (Φ : 𝓓(timeSliceOpen N T, ℝ)) (s : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        ⟪TauCeti.W1p.gradient (u s) x, spatialGrad Φ (x, s)⟫_ℝ =
      -∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * spatialLaplacian Φ (x, s) := by
  have hslice :=
    (TauCeti.W1p.hasWeakFDerivOn (u s)).integral_laplacian_smul_eq_neg_integral_inner
      (testFunctionSpatialSlice Φ s)
  have hfn : (testFunctionSpatialSlice Φ s : EuclideanSpace ℝ (Fin N) → ℝ) = fun y ↦ Φ (y, s) :=
    funext (testFunctionSpatialSlice_apply Φ s)
  have hLHS : ∫ x, Δ (testFunctionSpatialSlice Φ s : EuclideanSpace ℝ (Fin N) → ℝ) x •
      TauCeti.W1p.value (u s) x =
      ∫ x, TauCeti.W1p.value (u s) x * spatialLaplacian Φ (x, s) := by
    rw [hfn]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [smul_eq_mul, mul_comm, spatialLaplacian_def])
  have hRHS : ∫ x, ⟪∇ (testFunctionSpatialSlice Φ s : EuclideanSpace ℝ (Fin N) → ℝ) x,
      TauCeti.W1p.gradient (u s) x⟫_ℝ =
      ∫ x, ⟪TauCeti.W1p.gradient (u s) x, spatialGrad Φ (x, s)⟫_ℝ := by
    rw [hfn]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [real_inner_comm, spatialGrad_def])
  rw [hLHS, hRHS] at hslice
  linarith

private lemma linear_weakEq_bdry_at_one {N : ℕ} {T : WithTop ℝ} (μ : ℝ) {f : H1Space N} {ε : ℝ}
    {u : ℝ → H1Space N} (hu_one : u 1 = ε • f) (Φ : 𝓓(timeSliceOpen N T, ℝ)) :
    (∫ x : EuclideanSpace ℝ (Fin N), TauCeti.W1p.value (u 1) x * timeDeriv Φ (x, 1)) -
        (∫ x : EuclideanSpace ℝ (Fin N), μ * TauCeti.W1p.value (u 1) x * Φ (x, 1)) =
      -(ε * ∫ x : EuclideanSpace ℝ (Fin N),
        (-TauCeti.W1p.value f x * timeDeriv Φ (x, 1) + μ * TauCeti.W1p.value f x * Φ (x, 1))) := by
  have hu1_val : (TauCeti.W1p.value (u 1) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
      fun x ↦ ε * TauCeti.W1p.value f x := by
    have h := TauCeti.W1p.value_smul_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin N)))) (p := 2) ε f
    have htop_eq : (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [hu_one]
    refine (h.filter_mono (ae_mono htop_eq.ge)).mono fun x hx ↦ ?_
    simpa [Pi.smul_apply, smul_eq_mul] using hx
  have hu1_t : ∫ x : EuclideanSpace ℝ (Fin N), TauCeti.W1p.value (u 1) x * timeDeriv Φ (x, 1) =
      ε * ∫ x : EuclideanSpace ℝ (Fin N), TauCeti.W1p.value f x * timeDeriv Φ (x, 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hu1_val] with x hx
    rw [hx]; ring
  have hu1_v : ∫ x : EuclideanSpace ℝ (Fin N), μ * TauCeti.W1p.value (u 1) x * Φ (x, 1) =
      ε * ∫ x : EuclideanSpace ℝ (Fin N), μ * TauCeti.W1p.value f x * Φ (x, 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hu1_val] with x hx
    rw [hx]; ring
  let td1 := testFunctionSpatialSlice (timeDerivTestFunction Φ) 1
  let sPhi1 := testFunctionSpatialSlice Φ 1
  have hi_f1 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      TauCeti.W1p.value f x * timeDeriv Φ (x, 1)) :=
    ((TauCeti.W1p.memLp_value f).integrable_mul
      (td1.continuous.memLp_of_hasCompactSupport (p := 2) td1.hasCompactSupport)).congr
      (by filter_upwards with x; simp [td1, timeDerivTestFunction_apply])
  have hi_f2 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      μ * TauCeti.W1p.value f x * Φ (x, 1)) :=
    ((TauCeti.W1p.memLp_value f).integrable_mul
      (sPhi1.continuous.memLp_of_hasCompactSupport (p := 2) sPhi1.hasCompactSupport)).const_mul μ
      |>.congr (by filter_upwards with x; simp [sPhi1, mul_assoc])
  have hre : (fun x : EuclideanSpace ℝ (Fin N) ↦
      -TauCeti.W1p.value f x * timeDeriv Φ (x, 1) + μ * TauCeti.W1p.value f x * Φ (x, 1)) =
      fun x ↦ -(TauCeti.W1p.value f x * timeDeriv Φ (x, 1)) +
        μ * TauCeti.W1p.value f x * Φ (x, 1) := by
    ext x; ring
  have hadd : ∫ x, -(TauCeti.W1p.value f x * timeDeriv Φ (x, 1)) +
      μ * TauCeti.W1p.value f x * Φ (x, 1) =
      (∫ x, -(TauCeti.W1p.value f x * timeDeriv Φ (x, 1))) +
        ∫ x, μ * TauCeti.W1p.value f x * Φ (x, 1) := by
    simpa only [Pi.neg_apply] using integral_add hi_f1.neg hi_f2
  rw [hu1_t, hu1_v, hre, hadd, integral_neg]
  ring

private lemma integral_lhs_at_t_split {N : ℕ} {T : WithTop ℝ} (μ : ℝ) (u : ℝ → H1Space N)
    (ut : ℝ → L2Space N) (Φ : 𝓓(timeSliceOpen N T, ℝ)) (t : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin N),
      (ut t x * Φ (x, t) - TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) +
        (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t))) =
      (∫ x, ut t x * Φ (x, t)) -
        (∫ x, TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t)) +
        (∫ x, (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t)) := by
  let sPhit := testFunctionSpatialSlice Φ t
  let tdt := testFunctionSpatialSlice (timeDerivTestFunction Φ) t
  have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ut t x * Φ (x, t)) :=
    ((Lp.memLp (ut t)).integrable_mul
      (sPhit.continuous.memLp_of_hasCompactSupport (p := 2) sPhit.hasCompactSupport)).congr
      (by filter_upwards with x; simp [sPhit])
  have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t)) :=
    ((TauCeti.W1p.memLp_value (u t)).integrable_mul
      (tdt.continuous.memLp_of_hasCompactSupport (p := 2) tdt.hasCompactSupport)).congr
      (by filter_upwards with x; simp [tdt, timeDerivTestFunction_apply])
  have hi3 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t)) :=
    ((TauCeti.W1p.memLp_value (u t)).integrable_mul
      (sPhit.continuous.memLp_of_hasCompactSupport (p := 2)
        sPhit.hasCompactSupport)).const_mul (μ / t)
      |>.congr (by filter_upwards with x; simp [sPhit, mul_assoc])
  have hadd12 : ∫ x, ut t x * Φ (x, t) - TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) =
      (∫ x, ut t x * Φ (x, t)) - ∫ x, TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) := by
    simpa only [Pi.sub_apply] using integral_sub hi1 hi2
  have hadd123 : ∫ x, ut t x * Φ (x, t) - TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) +
      (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t) =
      (∫ x, ut t x * Φ (x, t) - TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t)) +
        ∫ x, (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t) := by
    simpa only [Pi.sub_apply] using integral_add (hi1.sub hi2) hi3
  rw [hadd123, hadd12]

private lemma integral_spaceTime_adjoint_slice {N : ℕ} (k μ : ℝ) {T : WithTop ℝ}
    (u : ℝ → H1Space N) (Φ : 𝓓(timeSliceOpen N T, ℝ)) {s : ℝ} (hs : s ≠ 0) :
    (∫ x : EuclideanSpace ℝ (Fin N),
      TauCeti.W1p.value (u s) x *
        (timeDeriv (timeDeriv Φ) (x, s) - s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
          timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) =
      (∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * timeDeriv (timeDeriv Φ) (x, s)) -
      (s ^ (-2 * k) * ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * spatialLaplacian Φ (x, s)) -
      ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) := by
  let sp := testFunctionSpatialSlice Φ s
  let td := testFunctionSpatialSlice (timeDerivTestFunction Φ) s
  let Φtt := timeDerivTestFunction (timeDerivTestFunction Φ)
  let sΦtt := testFunctionSpatialSlice Φtt s
  let ΔΦ := spatialLaplacianTestFunction Φ
  let sΔΦ := testFunctionSpatialSlice ΔΦ s
  have htd_fn : (timeDerivTestFunction Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) = timeDeriv Φ :=
    funext (timeDerivTestFunction_apply Φ)
  have hΦtt : ∀ q, Φtt q = timeDeriv (timeDeriv Φ) q := fun q ↦ by
    dsimp [Φtt]; rw [timeDerivTestFunction_apply, htd_fn]
  have h1 : Integrable (fun x ↦ TauCeti.W1p.value (u s) x * timeDeriv (timeDeriv Φ) (x, s)) :=
    ((TauCeti.W1p.memLp_value (u s)).integrable_mul
      (sΦtt.continuous.memLp_of_hasCompactSupport (p := 2) sΦtt.hasCompactSupport)).congr
      (by filter_upwards with x; simp [sΦtt, hΦtt])
  have h2 : Integrable (fun x ↦
      TauCeti.W1p.value (u s) x * (s ^ (-2 * k) * spatialLaplacian Φ (x, s))) := by
    have hL : Integrable (fun x ↦
        TauCeti.W1p.value (u s) x * spatialLaplacian Φ (x, s)) :=
      ((TauCeti.W1p.memLp_value (u s)).integrable_mul
        (sΔΦ.continuous.memLp_of_hasCompactSupport (p := 2) sΔΦ.hasCompactSupport)).congr
        (by filter_upwards with x; simp [sΔΦ, ΔΦ, spatialLaplacianTestFunction_apply])
    exact (hL.const_mul (s ^ (-2 * k))).congr (by filter_upwards with x; ring)
  have h3 : Integrable (fun x ↦
      TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s)) := by
    have hi_a : Integrable (fun x ↦ (-μ / s ^ 2) * (TauCeti.W1p.value (u s) x * Φ (x, s))) :=
      ((TauCeti.W1p.memLp_value (u s)).integrable_mul
        (sp.continuous.memLp_of_hasCompactSupport (p := 2) sp.hasCompactSupport)).const_mul
        (-μ / s ^ 2) |>.congr (by filter_upwards with x; simp [sp])
    have hi_b : Integrable (fun x ↦
        (μ / s) * (TauCeti.W1p.value (u s) x * timeDeriv Φ (x, s))) :=
      ((TauCeti.W1p.memLp_value (u s)).integrable_mul
        (td.continuous.memLp_of_hasCompactSupport (p := 2) td.hasCompactSupport)).const_mul
        (μ / s) |>.congr (by filter_upwards with x; simp [td, timeDerivTestFunction_apply])
    exact (hi_a.add hi_b).congr (by
      filter_upwards with x; simp only [Pi.add_apply]
      rw [timeDeriv_div_mul_testFunction μ Φ x hs]; ring)
  have hre : (fun x : EuclideanSpace ℝ (Fin N) ↦
      TauCeti.W1p.value (u s) x *
        (timeDeriv (timeDeriv Φ) (x, s) - s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
          timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) =
      fun x ↦
        (TauCeti.W1p.value (u s) x * timeDeriv (timeDeriv Φ) (x, s) -
          TauCeti.W1p.value (u s) x * (s ^ (-2 * k) * spatialLaplacian Φ (x, s))) -
          TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) := by
    ext x; ring
  have hsub123 : ∫ x, (TauCeti.W1p.value (u s) x * timeDeriv (timeDeriv Φ) (x, s) -
        TauCeti.W1p.value (u s) x * (s ^ (-2 * k) * spatialLaplacian Φ (x, s))) -
        TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) =
      (∫ x, TauCeti.W1p.value (u s) x * timeDeriv (timeDeriv Φ) (x, s) -
        TauCeti.W1p.value (u s) x * (s ^ (-2 * k) * spatialLaplacian Φ (x, s))) -
        ∫ x, TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) := by
    simpa only [Pi.sub_apply] using integral_sub (h1.sub h2) h3
  have hsub12 : ∫ x, TauCeti.W1p.value (u s) x * timeDeriv (timeDeriv Φ) (x, s) -
        TauCeti.W1p.value (u s) x * (s ^ (-2 * k) * spatialLaplacian Φ (x, s)) =
      (∫ x, TauCeti.W1p.value (u s) x * timeDeriv (timeDeriv Φ) (x, s)) -
        ∫ x, TauCeti.W1p.value (u s) x * (s ^ (-2 * k) * spatialLaplacian Φ (x, s)) := by
    simpa only [Pi.sub_apply] using integral_sub h1 h2
  rw [hre, hsub123, hsub12, ← integral_const_mul]
  congr 1; congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private lemma linear_weakEq_spaceTime_split {N : ℕ} (k μ : ℝ) {T : WithTop ℝ}
    {u : ℝ → H1Space N} (hu_cont : ContinuousOn u (timeInterval T))
    (Φ : 𝓓(timeSliceOpen N T, ℝ)) {t : ℝ} (ht : t ∈ timeInterval T) :
    (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
      TauCeti.W1p.value (u s) x *
        (timeDeriv (timeDeriv Φ) (x, s) - s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
          timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) =
      (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * timeDeriv (timeDeriv Φ) (x, s)) -
      (∫ s in (1 : ℝ)..t, s ^ (-2 * k) * ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * spatialLaplacian Φ (x, s)) -
      ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) := by
  let Φtt := timeDerivTestFunction (timeDerivTestFunction Φ)
  let ΔΦ := spatialLaplacianTestFunction Φ
  let γ0 (s : ℝ) := TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (testFunctionSpatialSlice Φ s)
  let γ1 (s : ℝ) := TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (testFunctionSpatialSlice (timeDerivTestFunction Φ) s)
  let γ2 (s : ℝ) := TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (testFunctionSpatialSlice Φtt s)
  let γL (s : ℝ) := TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (testFunctionSpatialSlice ΔΦ s)
  let s1 (s : ℝ) := ∫ x : EuclideanSpace ℝ (Fin N),
    TauCeti.W1p.value (u s) x * timeDeriv (timeDeriv Φ) (x, s)
  let s2 (s : ℝ) := s ^ (-2 * k) *
    ∫ x : EuclideanSpace ℝ (Fin N), TauCeti.W1p.value (u s) x * spatialLaplacian Φ (x, s)
  let s3 (s : ℝ) := ∫ x : EuclideanSpace ℝ (Fin N),
    TauCeti.W1p.value (u s) x * timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s)
  have htd_fn : (timeDerivTestFunction Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) = timeDeriv Φ :=
    funext (timeDerivTestFunction_apply Φ)
  have hΦtt : ∀ q, Φtt q = timeDeriv (timeDeriv Φ) q := fun q ↦ by
    dsimp [Φtt]; rw [timeDerivTestFunction_apply, htd_fn]
  have hu_icc : ContinuousOn (fun s ↦ h1ValueToL2 N (u s)) (Icc 1 t) :=
    (h1ValueToL2 N).continuous.comp_continuousOn (hu_cont.mono (Icc_subset_timeInterval ht))
  have hs1_eq (s : ℝ) : s1 s = ⟪h1ValueToL2 N (u s), γ2 s⟫_ℝ := by
    dsimp [s1, γ2]; rw [TestFunction.inner_ambientToLp]; refine integral_congr_ae ?_
    filter_upwards [h1ValueToL2_apply_ae (u s)] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, testFunctionSpatialSlice_apply, hΦtt,
      mul_comm]
  have hs2_eq (s : ℝ) : s2 s = s ^ (-2 * k) * ⟪h1ValueToL2 N (u s), γL s⟫_ℝ := by
    dsimp [s2, γL]; rw [TestFunction.inner_ambientToLp]; congr 1; refine integral_congr_ae ?_
    filter_upwards [h1ValueToL2_apply_ae (u s)] with x hx
    simp [RCLike.inner_apply, hx, ΔΦ, spatialLaplacianTestFunction_apply, mul_comm]
  have hγ0_cont : Continuous γ0 := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_ambientToLp_spatialSlice Φ s).continuousAt
  have hγ1_cont : Continuous γ1 := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_ambientToLp_spatialSlice (timeDerivTestFunction Φ) s).continuousAt
  have hγ2_cont : Continuous γ2 := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_ambientToLp_spatialSlice Φtt s).continuousAt
  have hγL_cont : Continuous γL := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_ambientToLp_spatialSlice ΔΦ s).continuousAt
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht).1
  have hs1_int : IntervalIntegrable s1 volume 1 t :=
    ((hu_icc.inner hγ2_cont.continuousOn).congr fun s _ ↦ hs1_eq s).intervalIntegrable_of_Icc ht1
  have hs2_int : IntervalIntegrable s2 volume 1 t := by
    have hpow : ContinuousOn (fun s : ℝ ↦ s ^ (-2 * k)) (Icc 1 t) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦
        Or.inl (zero_lt_one.trans_le hs.1).ne'
    exact ((hpow.mul (hu_icc.inner hγL_cont.continuousOn)).congr fun s _ ↦
      hs2_eq s).intervalIntegrable_of_Icc ht1
  have hs3_int : IntervalIntegrable s3 volume 1 t := by
    have h1 : ContinuousOn (fun s : ℝ ↦ -μ / s ^ 2) (Icc 1 t) :=
      continuousOn_const.div (continuousOn_pow 2) fun s hs ↦
        pow_ne_zero 2 (zero_lt_one.trans_le hs.1).ne'
    have h2 : ContinuousOn (fun s : ℝ ↦ μ / s) (Icc 1 t) :=
      continuousOn_const.div continuousOn_id fun s hs ↦ (zero_lt_one.trans_le hs.1).ne'
    exact (((h1.mul (hu_icc.inner hγ0_cont.continuousOn)).add
      (h2.mul (hu_icc.inner hγ1_cont.continuousOn))).congr fun s hs ↦
      integral_value_mul_timeDeriv_div_mul μ u Φ
        (zero_lt_one.trans_le hs.1).ne').intervalIntegrable_of_Icc ht1
  calc ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x *
          (timeDeriv (timeDeriv Φ) (x, s) - s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
            timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))
      = ∫ s in (1 : ℝ)..t, (s1 s - s2 s - s3 s) :=
        intervalIntegral.integral_congr fun s hs ↦
          integral_spaceTime_adjoint_slice k μ u Φ
            (zero_lt_one.trans_le (uIcc_of_le ht1 ▸ hs).1).ne'
    _ = (∫ s in (1 : ℝ)..t, s1 s - s2 s) - (∫ s in (1 : ℝ)..t, s3 s) :=
        intervalIntegral.integral_sub (hs1_int.sub hs2_int) hs3_int
    _ = (∫ s in (1 : ℝ)..t, s1 s) - (∫ s in (1 : ℝ)..t, s2 s) - (∫ s in (1 : ℝ)..t, s3 s) := by
        rw [intervalIntegral.integral_sub hs1_int hs2_int]

private theorem linear_weakEq_identity {N : ℕ} (k μ : ℝ) {f : H1Space N} {ε : ℝ}
    {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (hu_cont : ContinuousOn u (timeInterval T))
    (hut_cont : ContinuousOn ut (timeInterval T))
    (hu_deriv : ∀ t ∈ timeInterval T,
      HasDerivWithinAt (fun s ↦ h1ValueToL2 N (u s)) (ut t) (timeInterval T) t)
    (hu_one : u 1 = ε • f) (Φ : 𝓓(timeSliceOpen N T, ℝ)) {t : ℝ} (ht : t ∈ timeInterval T) :
    (∫ x : EuclideanSpace ℝ (Fin N), ut t x * Φ (x, t)) -
      (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), ut s x * timeDeriv Φ (x, s)) +
      (∫ s in (1 : ℝ)..t, s ^ (-2 * k) *
        ∫ x : EuclideanSpace ℝ (Fin N), ⟪TauCeti.W1p.gradient (u s) x, spatialGrad Φ (x, s)⟫_ℝ) +
      (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), (μ / s) * ut s x * Φ (x, s)) =
    (∫ x : EuclideanSpace ℝ (Fin N),
      (ut t x * Φ (x, t) - TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) +
        (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t))) +
      (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x *
          (timeDeriv (timeDeriv Φ) (x, s) - s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
            timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) -
      ε * ∫ x : EuclideanSpace ℝ (Fin N),
        (-TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
          μ * TauCeti.W1p.value f x * Φ (x, 1)) := by
  have hibp_t := integral_timeDeriv_pairing_ibp hu_cont hut_cont hu_deriv
    (timeDerivTestFunction Φ) ht
  have htd_fn : (timeDerivTestFunction Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) = timeDeriv Φ :=
    funext (timeDerivTestFunction_apply Φ)
  rw [htd_fn] at hibp_t
  have hibp_d := integral_damping_pairing_ibp μ hu_cont hut_cont hu_deriv Φ ht
  have hI2 : (∫ s in (1 : ℝ)..t, s ^ (-2 * k) *
      ∫ x : EuclideanSpace ℝ (Fin N), ⟪TauCeti.W1p.gradient (u s) x, spatialGrad Φ (x, s)⟫_ℝ) =
      -(∫ s in (1 : ℝ)..t, s ^ (-2 * k) * ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * spatialLaplacian Φ (x, s)) := by
    simp_rw [integral_laplacian_pairing_eq_neg u Φ, mul_neg]
    exact intervalIntegral.integral_neg
  have hbdry := linear_weakEq_bdry_at_one μ hu_one Φ
  have hLHSt := integral_lhs_at_t_split μ u ut Φ t
  have hsplit := linear_weakEq_spaceTime_split k μ hu_cont Φ ht
  linarith

/-- Under the standing regularity and initial condition `u(1) = ε • f` of an energy solution,
`WeakEq` is equivalent to the integrated-by-parts weak identity `IntegratedWeakEq`. -/
theorem IsEnergySolution.weakEq_iff_integratedWeakEq {N : ℕ} {k μ pExp : ℝ}
    {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} {utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (timeInterval T))
    (hut_cont : ContinuousOn ut (timeInterval T))
    (hu_deriv : ∀ t ∈ timeInterval T,
      HasDerivWithinAt (fun s ↦ h1ValueToL2 N (u s)) (ut t) (timeInterval T) t)
    (hu_one : u 1 = ε • f) :
    WeakEq N k μ pExp g ε T u ut utJoint ↔
      IntegratedWeakEq N k μ pExp f g ε T u ut utJoint := by
  have hbdry_split (Φ : 𝓓(timeSliceOpen N T, ℝ)) :
      (∫ x : EuclideanSpace ℝ (Fin N),
        (-TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
          (μ * TauCeti.W1p.value f x + g x) * Φ (x, 1))) =
        (∫ x, (-TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
          μ * TauCeti.W1p.value f x * Φ (x, 1))) +
          (∫ x, g x * Φ (x, 1)) := by
    let sPhi1 := testFunctionSpatialSlice Φ 1
    let td1 := testFunctionSpatialSlice (timeDerivTestFunction Φ) 1
    have hi_fg : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
        -TauCeti.W1p.value f x * timeDeriv Φ (x, 1) + μ * TauCeti.W1p.value f x * Φ (x, 1)) := by
      have hi1 : Integrable (fun x ↦ TauCeti.W1p.value f x * timeDeriv Φ (x, 1)) :=
        ((TauCeti.W1p.memLp_value f).integrable_mul
          (td1.continuous.memLp_of_hasCompactSupport (p := 2) td1.hasCompactSupport)).congr
          (by filter_upwards with x; simp [td1, timeDerivTestFunction_apply])
      have hi2 : Integrable (fun x ↦ μ * TauCeti.W1p.value f x * Φ (x, 1)) :=
        ((TauCeti.W1p.memLp_value f).integrable_mul
          (sPhi1.continuous.memLp_of_hasCompactSupport (p := 2)
            sPhi1.hasCompactSupport)).const_mul μ |>.congr
          (by filter_upwards with x; simp [sPhi1, mul_assoc])
      have hre : (fun x : EuclideanSpace ℝ (Fin N) ↦
          -TauCeti.W1p.value f x * timeDeriv Φ (x, 1) + μ * TauCeti.W1p.value f x * Φ (x, 1)) =
          fun x ↦ -(TauCeti.W1p.value f x * timeDeriv Φ (x, 1)) +
            μ * TauCeti.W1p.value f x * Φ (x, 1) := by ext x; ring
      rw [hre]
      exact (hi1.neg.add hi2).congr (by filter_upwards with x; simp)
    have hi_g : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ g x * Φ (x, 1)) :=
      ((Lp.memLp g).integrable_mul
        (sPhi1.continuous.memLp_of_hasCompactSupport (p := 2) sPhi1.hasCompactSupport)).congr
        (by filter_upwards with x; simp [sPhi1])
    have hadd : ∫ x, (-TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
          μ * TauCeti.W1p.value f x * Φ (x, 1)) + g x * Φ (x, 1) =
        (∫ x, -TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
          μ * TauCeti.W1p.value f x * Φ (x, 1)) + ∫ x, g x * Φ (x, 1) := by
      simpa only [Pi.add_apply] using integral_add hi_fg hi_g
    rw [← hadd]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [weakEq_iff, integratedWeakEq_iff]
  constructor <;> intro h Φ t ht
  · obtain ⟨hint, hwe⟩ := h Φ t ht
    have hid := linear_weakEq_identity k μ hu_cont hut_cont hu_deriv hu_one Φ ht
    refine ⟨hint, ?_⟩
    rw [hbdry_split Φ]
    linarith
  · obtain ⟨hint, hrep⟩ := h Φ t ht
    have hid := linear_weakEq_identity k μ hu_cont hut_cont hu_deriv hu_one Φ ht
    refine ⟨hint, ?_⟩
    rw [hbdry_split Φ] at hrep
    linarith

/-- Energy solutions satisfy `IntegratedWeakEq` for every joint measurable velocity
representative witnessing `WeakEq`. -/
theorem IsEnergySolution.integratedWeakEq {N : ℕ} {k μ pExp : ℝ} {f : H1Space N}
    {g : L2Space N} {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    {utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hweak : WeakEq N k μ pExp g ε T u ut utJoint) :
    IntegratedWeakEq N k μ pExp f g ε T u ut utJoint :=
  (IsEnergySolution.weakEq_iff_integratedWeakEq hsol.continuousOn_u
    hsol.continuousOn_ut (fun _ ht ↦ hsol.hasDerivWithinAt ht) hsol.u_one).mp hweak

/-- Local `L^p` integrability of `utJoint` on `K ×ˢ [a, b]` for any compact `K ⊂ ℝ^N` and
`1 ≤ a ≤ b < T`, deduced from `WeakEq` via a compactly supported space-time cutoff equal to
`1` on `K ×ˢ [1, b]`. -/
theorem IsEnergySolution.integrableOn_utJoint_rpow {N : ℕ} {k μ pExp : ℝ}
    {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    {utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hweak : WeakEq N k μ pExp g ε T u ut utJoint)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : (b : WithTop ℝ) < T) :
    IntegrableOn (fun q ↦ |utJoint q| ^ pExp) (K ×ˢ Icc a b) := by
  have hKb_cpct : IsCompact (K ×ˢ Icc (1 : ℝ) b) := hK.prod isCompact_Icc
  have hsub : K ×ˢ Icc (1 : ℝ) b ⊆
      (timeSliceOpen N T : Set (EuclideanSpace ℝ (Fin N) × ℝ)) := by
    rintro ⟨x, s⟩ ⟨_, hs⟩
    exact mem_timeSliceOpen.mpr (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) hb)
  obtain ⟨Φfun, hΦ_cd, _, hΦ_one, hΦ_supp, hΦ_ts⟩ :=
    hKb_cpct.exists_contDiff_cutoff (timeSliceOpen N T).isOpen hsub
  let Φ : 𝓓(timeSliceOpen N T, ℝ) := ⟨Φfun, hΦ_cd, hΦ_supp, hΦ_ts⟩
  have hbT : b ∈ timeInterval T := mem_timeInterval.mpr ⟨ha.trans hab, hb⟩
  have hint_prod :
      IntegrableOn (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ |utJoint q| ^ pExp * Φ q)
        (univ ×ˢ Icc (1 : ℝ) b) :=
    ((weakEq_iff.mp hweak) Φ b hbT).1
  have hsub_ab : K ×ˢ Icc a b ⊆ univ ×ˢ Icc (1 : ℝ) b := by
    rintro ⟨x, s⟩ ⟨_, hs⟩
    exact ⟨mem_univ x, ha.trans hs.1, hs.2⟩
  have hmeas : MeasurableSet (K ×ˢ Icc a b) := hK.measurableSet.prod measurableSet_Icc
  refine (hint_prod.mono_set hsub_ab).congr_fun (fun q hq ↦ ?_) hmeas
  have hq1 : q ∈ K ×ˢ Icc (1 : ℝ) b := ⟨hq.1, ha.trans hq.2.1, hq.2.2⟩
  have hΦq : Φ q = 1 := interior_subset (hΦ_one hq1)
  simp [hΦq]

/-- Spatial weak gradient vanishes almost everywhere outside the propagation cone
`‖x‖ ≤ φ_k(t) + R`. -/
theorem HasCompactPropagation.gradient_ae_eq_zero {N : ℕ} {k R : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} (hsupp : HasCompactPropagation N k R T u) {t : ℝ}
    (ht : t ∈ timeInterval T) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      scaleFun k t + R < ‖x‖ → TauCeti.W1p.gradient (u t) x = 0 := by
  have hclosed : IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R)) :=
    isClosed_closedBall
  have htop_eq : (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hval' : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _)),
      x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R) →
        TauCeti.W1p.value (u t) x = 0 := by
    refine ((hasCompactPropagation_iff.mp hsupp) t ht).filter_mono
      (ae_mono Measure.restrict_le_self) |>.mono fun x hx hnx ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hnx
    exact hx hnx
  have hg := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed hclosed hval'
  refine (hg.filter_mono (ae_mono htop_eq.ge)).mono fun x hx hlt ↦ ?_
  exact hx (by simpa [mem_closedBall_zero_iff, not_le] using hlt)

/-- Time derivative `u_t(t)` vanishes almost everywhere outside the propagation cone
`‖x‖ ≤ φ_k(t) + R`. -/
theorem HasCompactPropagation.ut_ae_eq_zero {N : ℕ} {k μ pExp R : ℝ} {f : H1Space N}
    {g : L2Space N} {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      scaleFun k t + R < ‖x‖ → ut t x = 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin N)) := {x | scaleFun k t + R < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  refine hΩ_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (f := (ut t : EuclideanSpace ℝ (Fin N) → ℝ)) ?_ ?_
  · exact ((Lp.memLp (ut t)).locallyIntegrable
      (by norm_num : (1 : ENNReal) ≤ 2)).locallyIntegrableOn Ω
  · intro φ hφ hφc hφs
    have hφ_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ φ x * ut t x) :=
      (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc).integrable_mul (Lp.memLp (ut t))
    rw [show (fun x ↦ φ x • ut t x) = fun x ↦ φ x * ut t x by ext x; simp [smul_eq_mul]]
    by_cases hφ0 : φ = 0
    · simp [hφ0]
    have hts_ne : (tsupport φ).Nonempty := by
      by_contra hmt
      rw [Set.not_nonempty_iff_eq_empty] at hmt
      apply hφ0
      ext x
      exact image_eq_zero_of_notMem_tsupport (by simp [hmt])
    obtain ⟨x0, hx0_ts, hx0_min⟩ :=
      hφc.exists_isMinOn hts_ne continuous_norm.continuousOn
    have hx0_lt : scaleFun k t + R < ‖x0‖ := hφs hx0_ts
    have hcont_sc : ContinuousAt (fun s ↦ scaleFun k s + R) t :=
      ((continuousOn_scaleFun k).continuousAt
        (isOpen_Ioi.mem_nhds (pos_of_mem_timeInterval ht))).add continuousAt_const
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_sc
      (‖x0‖ - (scaleFun k t + R)) (sub_pos.mpr hx0_lt)
    let φTest : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
      ⟨φ, hφ, hφc, subset_univ _⟩
    let lφ : L2Space N :=
      TestFunction.ambientToLp 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) φTest
    let F : ℝ → ℝ := fun s ↦ ⟪lφ, h1ValueToL2 N (u s)⟫_ℝ
    have hF_deriv : HasDerivWithinAt F ⟪lφ, ut t⟫_ℝ (timeInterval T) t := by
      simpa using (hasDerivWithinAt_const t _ lφ).inner ℝ (hsol.hasDerivWithinAt ht)
    have hF_zero : ∀ s ∈ ball t δ ∩ timeInterval T, F s = 0 := by
      intro s ⟨hs_ball, hs_T⟩
      have hsc_s : scaleFun k s + R < ‖x0‖ := by
        have hd : |scaleFun k s + R - (scaleFun k t + R)| < ‖x0‖ - (scaleFun k t + R) :=
          hδ_lt (by simpa [Real.dist_eq] using hs_ball)
        linarith [(abs_lt.mp hd).2]
      dsimp [F]
      rw [inner_h1ValueToL2_eq_integral]
      have hae_s : (fun x : EuclideanSpace ℝ (Fin N) ↦ lφ x * TauCeti.W1p.value (u s) x) =ᵐ[volume]
          0 := by
        have hlφ : (lφ : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] φ :=
          TestFunction.coeFn_ambientToLp φTest
        filter_upwards [hlφ, (hasCompactPropagation_iff.mp hsupp) s hs_T] with x hxl hx0
        by_cases hxts : x ∈ tsupport φ
        · have hlt : scaleFun k s + R < ‖x‖ := lt_of_lt_of_le hsc_s (hx0_min hxts)
          simp [hxl, hx0 hlt]
        · have hzx : φ x = 0 := image_eq_zero_of_notMem_tsupport hxts
          simp [hxl, hzx]
      rw [integral_congr_ae hae_s]
      simp
    have hev_eq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝[timeInterval T] t] F := by
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Metric.ball_mem_nhds t hδ_pos] with s hs_ball hs_T
      exact (hF_zero s ⟨hs_ball, hs_T⟩).symm
    have h0_deriv : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) ⟪lφ, ut t⟫_ℝ (timeInterval T) t :=
      hF_deriv.congr_of_eventuallyEq hev_eq (hF_zero t ⟨Metric.mem_ball_self hδ_pos, ht⟩).symm
    have hinner0 : ⟪lφ, ut t⟫_ℝ = 0 :=
      ((uniqueDiffOn_timeInterval hsol.one_lt_T) t ht).eq_deriv _ h0_deriv
        (hasDerivWithinAt_const t _ 0)
    have hpair : ⟪lφ, ut t⟫_ℝ = ∫ x : EuclideanSpace ℝ (Fin N), φ x * ut t x := by
      dsimp [lφ]
      rw [real_inner_comm, TestFunction.inner_ambientToLp]
      simp [RCLike.inner_apply, φTest]
    linarith

/-- Space-time Fubini integrability and slice agreement for `|u_t|^p * w` on any compact time
subinterval `[a, b] ⊂ [1, T)`, when `u_t` vanishes a.e. outside the propagation cone
`‖x‖ ≤ φ_k(s) + R`. -/
theorem HasCompactPropagation.nonlin_mul_weight_fubini {N : ℕ} {k pExp R : ℝ} {T : WithTop ℝ}
    {ut : ℝ → L2Space N} {utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hp : 1 < pExp) (hk : k < 1)
    (hut_ae : ∀ s ∈ timeInterval T, (fun x ↦ utJoint (x, s)) =ᵐ[volume] ut s)
    (hut_supp : ∀ s ∈ timeInterval T, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      scaleFun k s + R < ‖x‖ → ut s x = 0)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : (b : WithTop ℝ) < T)
    (hut_loc : IntegrableOn (fun q ↦ |utJoint q| ^ pExp)
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k b + R) ×ˢ Icc a b))
    {w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun q ↦ |utJoint q| ^ pExp * w q)
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k b + R) ×ˢ Icc a b) ∧
      (∀ᵐ s ∂(volume.restrict (Icc a b)),
        Integrable (fun x ↦ |ut s x| ^ pExp * w (x, s))) ∧
      IntervalIntegrable (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin N),
        |ut s x| ^ pExp * w (x, s)) volume a b ∧
      (∫ s in a..b, ∫ x : EuclideanSpace ℝ (Fin N), |ut s x| ^ pExp * w (x, s)) =
        ∫ s in a..b, ∫ x : EuclideanSpace ℝ (Fin N), |utJoint (x, s)| ^ pExp * w (x, s) := by
  let K : Set (EuclideanSpace ℝ (Fin N)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k b + R)
  have hK_cpct : IsCompact K := isCompact_closedBall _ _
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet
  have hKb_cpct : IsCompact (K ×ˢ Icc a b) := hK_cpct.prod isCompact_Icc
  have hKb_meas : MeasurableSet (K ×ˢ Icc a b) := hK_meas.prod measurableSet_Icc
  have hw_bdd : ∃ M : ℝ, ∀ q ∈ K ×ˢ Icc a b, ‖w q‖ ≤ M := by
    by_cases hne : (K ×ˢ Icc a b).Nonempty
    · obtain ⟨q0, _, hmax⟩ := hKb_cpct.exists_isMaxOn hne hw.norm.continuousOn
      exact ⟨‖w q0‖, fun q hq ↦ hmax hq⟩
    · refine ⟨0, fun q hq ↦ (hne ⟨q, hq⟩).elim⟩
  obtain ⟨M, hM⟩ := hw_bdd
  have hint_prod : IntegrableOn (fun q ↦ |utJoint q| ^ pExp * w q) (K ×ˢ Icc a b) := by
    rw [IntegrableOn]
    have hmul : Integrable (fun q ↦ w q * |utJoint q| ^ pExp)
        (volume.restrict (K ×ˢ Icc a b)) :=
      hut_loc.integrable.bdd_mul hw.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem hKb_meas] with q hq; exact hM q hq)
    exact hmul.congr (by filter_upwards with q; rw [mul_comm])
  have hint_prod' : Integrable (fun q ↦ |utJoint q| ^ pExp * w q)
      ((volume.restrict K).prod (volume.restrict (Icc a b))) := by
    have hprod_eq : ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod
        (volume : Measure ℝ)).restrict (K ×ˢ Icc a b) =
        (volume.restrict K).prod (volume.restrict (Icc a b)) :=
      (Measure.prod_restrict K (Icc a b)).symm
    rw [← hprod_eq, ← Measure.volume_eq_prod]
    exact hint_prod
  have hs_slice_ae : ∀ᵐ s ∂(volume.restrict (Icc a b)),
      Integrable (fun x ↦ |utJoint (x, s)| ^ pExp * w (x, s)) (volume.restrict K) :=
    hint_prod'.prod_left_ae
  have hs_joint_ind (s : ℝ) (hs : s ∈ Icc a b) :
      (fun x ↦ |ut s x| ^ pExp * w (x, s)) =ᵐ[volume]
        K.indicator (fun x ↦ |utJoint (x, s)| ^ pExp * w (x, s)) ∧
      (fun x ↦ |utJoint (x, s)| ^ pExp * w (x, s)) =ᵐ[volume]
        K.indicator (fun x ↦ |utJoint (x, s)| ^ pExp * w (x, s)) := by
    have hsT : s ∈ timeInterval T :=
      mem_timeInterval.mpr ⟨ha.trans hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) hb⟩
    have hsc_le : scaleFun k s ≤ scaleFun k b :=
      (strictMonoOn_scaleFun hk).monotoneOn (zero_lt_one.trans_le (ha.trans hs.1))
        (zero_lt_one.trans_le (ha.trans hab)) hs.2
    have hp0 : pExp ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · filter_upwards [hut_ae s hsT, hut_supp s hsT] with x hxj hxs
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, hxj]
      · have hgt : scaleFun k s + R < ‖x‖ := by
          have hnb : scaleFun k b + R < ‖x‖ := by
            simpa [K, mem_closedBall_zero_iff, not_le] using hxK
          linarith
        rw [indicator_of_notMem hxK, hxs hgt, abs_zero, Real.zero_rpow hp0, zero_mul]
    · filter_upwards [hut_ae s hsT, hut_supp s hsT] with x hxj hxs
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]
      · have hgt : scaleFun k s + R < ‖x‖ := by
          have hnb : scaleFun k b + R < ‖x‖ := by
            simpa [K, mem_closedBall_zero_iff, not_le] using hxK
          linarith
        rw [indicator_of_notMem hxK, hxj, hxs hgt, abs_zero, Real.zero_rpow hp0, zero_mul]
  have hs_full : ∀ᵐ s ∂(volume.restrict (Icc a b)),
      Integrable (fun x ↦ |ut s x| ^ pExp * w (x, s)) := by
    filter_upwards [hs_slice_ae, ae_restrict_mem measurableSet_Icc] with s hsi hs
    exact (((integrable_indicator_iff hK_meas).mpr hsi).congr (hs_joint_ind s hs).1.symm)
  have hint_s_K : Integrable (fun s ↦ ∫ x in K, |utJoint (x, s)| ^ pExp * w (x, s))
      (volume.restrict (Icc a b)) :=
    hint_prod'.integral_prod_right
  have hs_eq_all (s : ℝ) (hs : s ∈ Icc a b) :
      ∫ x : EuclideanSpace ℝ (Fin N), |ut s x| ^ pExp * w (x, s) =
        ∫ x in K, |utJoint (x, s)| ^ pExp * w (x, s) := by
    rw [integral_congr_ae (hs_joint_ind s hs).1, integral_indicator hK_meas]
  have hs_int_eq (s : ℝ) (hs : s ∈ Icc a b) :
      ∫ x : EuclideanSpace ℝ (Fin N), |ut s x| ^ pExp * w (x, s) =
        ∫ x : EuclideanSpace ℝ (Fin N), |utJoint (x, s)| ^ pExp * w (x, s) := by
    rw [integral_congr_ae (hs_joint_ind s hs).1, ← integral_congr_ae (hs_joint_ind s hs).2]
  have hint_ivl : IntervalIntegrable
      (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin N), |ut s x| ^ pExp * w (x, s)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hIcc : IntegrableOn
        (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin N), |ut s x| ^ pExp * w (x, s)) (Icc a b) := by
      refine hint_s_K.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hs_eq_all s hs).symm
    exact hIcc.mono_set Ioc_subset_Icc_self
  have hint_eq : (∫ s in a..b, ∫ x : EuclideanSpace ℝ (Fin N), |ut s x| ^ pExp * w (x, s)) =
      ∫ s in a..b, ∫ x : EuclideanSpace ℝ (Fin N), |utJoint (x, s)| ^ pExp * w (x, s) :=
    intervalIntegral.integral_congr fun s hs ↦ hs_int_eq s (uIcc_of_le hab ▸ hs)
  exact ⟨hint_prod, hs_full, hint_ivl, hint_eq⟩

private lemma weakEq_zero_sol (N : ℕ) (k μ pExp ε : ℝ) (hp0 : pExp ≠ 0) :
    WeakEq N k μ pExp 0 ε ⊤ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hl2_0 : ((0 : L2Space N) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] 0 :=
    MeasureTheory.Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
  have hgrad0 : TauCeti.W1p.gradient (0 : H1Space N) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have hgrad_ae0 :
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.gradient (0 : H1Space N) x = 0 := by
    have htop : (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) = volume := by
      rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    rw [hgrad0]
    exact (MeasureTheory.Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 _).filter_mono
      (ae_mono htop.ge)
  rw [weakEq_iff]
  intro Φ t _
  refine ⟨?_, ?_⟩
  · have h0 : (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ |(0 : ℝ)| ^ pExp * Φ q) = 0 :=
      funext fun q ↦ by simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp0, zero_mul]
    rw [h0]
    exact integrableOn_zero
  · have hi_ut (s : ℝ) :
        ∫ x : EuclideanSpace ℝ (Fin N), (0 : L2Space N) x * Φ (x, s) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hl2_0] with x hx
      rw [hx]
      simp only [Pi.zero_apply, zero_mul]
    have hi_dut (s : ℝ) :
        ∫ x : EuclideanSpace ℝ (Fin N), (0 : L2Space N) x * timeDeriv Φ (x, s) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hl2_0] with x hx
      rw [hx]
      simp only [Pi.zero_apply, zero_mul]
    have hi_damp (s : ℝ) :
        ∫ x : EuclideanSpace ℝ (Fin N), (μ / s) * (0 : L2Space N) x * Φ (x, s) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hl2_0] with x hx
      rw [hx]
      simp only [Pi.zero_apply, mul_zero, zero_mul]
    have hi_grad (s : ℝ) :
        ∫ x : EuclideanSpace ℝ (Fin N),
          ⟪TauCeti.W1p.gradient (0 : H1Space N) x, spatialGrad Φ (x, s)⟫_ℝ = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hgrad_ae0] with x hx
      rw [hx]
      simp only [inner_zero_left]
    have h3 : (∫ s in (1 : ℝ)..t,
        ∫ x : EuclideanSpace ℝ (Fin N), (0 : L2Space N) x * timeDeriv Φ (x, s)) = 0 := by
      simp_rw [hi_dut]
      exact intervalIntegral.integral_zero
    have h4 : (∫ s in (1 : ℝ)..t, s ^ (-2 * k) *
        ∫ x : EuclideanSpace ℝ (Fin N),
          ⟪TauCeti.W1p.gradient (0 : H1Space N) x, spatialGrad Φ (x, s)⟫_ℝ) = 0 := by
      simp_rw [hi_grad, mul_zero]
      exact intervalIntegral.integral_zero
    have h5 : (∫ s in (1 : ℝ)..t,
        ∫ x : EuclideanSpace ℝ (Fin N), (μ / s) * (0 : L2Space N) x * Φ (x, s)) = 0 := by
      simp_rw [hi_damp]
      exact intervalIntegral.integral_zero
    have hrhs : (∫ s in (1 : ℝ)..t,
        ∫ x : EuclideanSpace ℝ (Fin N), |(0 : ℝ)| ^ pExp * Φ (x, s)) = 0 := by
      have h0 : ∀ s x, |(0 : ℝ)| ^ pExp * Φ (x, s) = 0 := fun _ _ ↦ by
        simp only [abs_zero, Real.zero_rpow hp0, zero_mul]
      simp_rw [h0, integral_zero]
      exact intervalIntegral.integral_zero
    rw [hi_ut t, hi_ut 1, h3, h4, h5, hrhs]
    ring

private lemma isEnergySolution_zero_left (N : ℕ) (k μ pExp ε : ℝ) (hp0 : pExp ≠ 0) :
    IsEnergySolution N k μ pExp 0 0 ε ⊤ (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hl2_0 : ((0 : L2Space N) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] 0 :=
    MeasureTheory.Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
  rw [isEnergySolution_iff]
  refine ⟨WithTop.coe_lt_top 1, continuousOn_const, continuousOn_const, ?_, ?_, by rw [smul_zero]⟩
  · intro t _
    have h0 : (fun _ : ℝ ↦ h1ValueToL2 N 0) = fun _ ↦ (0 : L2Space N) :=
      funext fun _ ↦ map_zero (h1ValueToL2 N)
    rw [h0]
    exact hasDerivWithinAt_const t (timeInterval (⊤ : WithTop ℝ)) (0 : L2Space N)
  · refine ⟨fun _ ↦ 0, aestronglyMeasurable_const, fun _ _ ↦ hl2_0.symm, ?_,
      weakEq_zero_sol N k μ pExp ε hp0⟩
    intro K _ a b _ _ _
    have h0 : (fun _ : EuclideanSpace ℝ (Fin N) × ℝ ↦ |(0 : ℝ)| ^ pExp) = 0 :=
      funext fun _ ↦ by simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp0]
    rw [h0]
    exact integrableOn_zero

private lemma hasCompactPropagation_zero_right (N : ℕ) (k R : ℝ) :
    HasCompactPropagation N k R ⊤ (fun _ ↦ 0) := by
  have hval0 : TauCeti.W1p.value (0 : H1Space N) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hval_ae0 :
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.value (0 : H1Space N) x = 0 := by
    have htop : (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) = volume := by
      rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    rw [hval0]
    exact (MeasureTheory.Lp.coeFn_zero ℝ 2 _).filter_mono (ae_mono htop.ge)
  rw [hasCompactPropagation_iff]
  intro t _
  filter_upwards [hval_ae0] with x hx _
  exact hx

/-- The trivial zero configuration `(u, u_t) = (0, 0)` with zero initial data `(f, g) = (0, 0)`
is a global (`T = ⊤`) energy solution satisfying finite-speed compact propagation for every
radius `R : ℝ`, establishing non-vacuity of `IsEnergySolution` and sharpness of the nontrivial
data hypothesis `f ≠ 0 ∨ g ≠ 0`. -/
theorem isEnergySolution_zero (N : ℕ) (k μ pExp ε : ℝ) (hp : 1 < pExp) :
    IsEnergySolution N k μ pExp 0 0 ε ⊤ (fun _ ↦ 0) (fun _ ↦ 0) ∧
      ∀ R : ℝ, HasCompactPropagation N k R ⊤ (fun _ ↦ 0) := by
  have hp0 : pExp ≠ 0 := by linarith
  exact ⟨isEnergySolution_zero_left N k μ pExp ε hp0,
    fun R ↦ hasCompactPropagation_zero_right N k R⟩

end Papers.arxiv_2102_01137

end
