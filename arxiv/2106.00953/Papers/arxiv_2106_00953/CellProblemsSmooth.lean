module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellProblemsKernelSmooth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Space-Time Smoothness of Discrete Cell Problem Solutions (`lem:existenceofcellpro`)

This module proves that the discrete cell problem solution `discreteCell2D v σ N g` (and in
particular `discreteCell1 v σ N`) is jointly $C^\infty$ on `SpaceTimeTorus 2`, completing the
regularity claim of Lemma 4.5 (`lem:existenceofcellpro`) in Section 4.2 (`sec:ProbabilisticProof`)
of `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):

1. **Mean-zero Banach subspace `ZeroMeanC2`**: the closed subspace of spatial mean-zero continuous
   functions on `UnitAddTorus (Fin 2)` together with the continuous projection `projZeroMean` and
   kernel operator builder `zeroMeanKernelOp`.
2. **Smooth inversion of `(I - I_{τ, 1+τ})`**: Doeblin contraction `‖T_τ|_{ZeroMeanC2}‖ ≤ 1 - δ`
   `< 1` yields invertibility via `Units.oneSub` and $C^\infty$ dependence of the inverse via
   `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`.
3. **Joint space-time smoothness**: `contDiff_discreteCell2D_slice`,
   `isSmoothSpaceTime_discreteCell2D`, and `isSmoothSpaceTime_discreteCell1` via the 1-period
   representation `finiteCellSum + l2PairingCLM (K_slice p) (w_slice p.1)`.

## Main declarations

* `Papers.«arxiv-2106.00953».isSmoothSpaceTime_discreteCell2D`,
  `Papers.«arxiv-2106.00953».isSmoothSpaceTime_discreteCell1`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Section 4.2 (`sec:ProbabilisticProof`), smoothness claim of Lemma 4.5 (`lem:existenceofcellpro`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Banach-Space Inversion on `ZeroMeanC2` and Joint $C^\infty$ Regularity -/

section CellSmoothness

private def torusMeanCLM : C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ y : UnitAddTorus (Fin 2), ψ y ∂volume
      map_add' := fun ψ₁ ψ₂ ↦
        integral_add (ψ₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (ψ₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c ψ ↦ integral_const_mul c ψ }
    1
    (fun ψ ↦ by
      rw [one_mul, Real.norm_eq_abs]
      refine abs_integral_le_integral_abs.trans ?_
      have hint : Integrable (fun y ↦ |ψ y|) (volume : Measure (UnitAddTorus (Fin 2))) :=
        ψ.continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint (integrable_const ‖ψ‖) fun y ↦ by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ y
      simpa [measure_univ] using hle)

private abbrev ZeroMeanC2 : Submodule ℝ C(UnitAddTorus (Fin 2), ℝ) :=
  LinearMap.ker (torusMeanCLM : C(UnitAddTorus (Fin 2), ℝ) →ₗ[ℝ] ℝ)

private def projZeroMean : C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] ZeroMeanC2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ⟨ψ - (torusMeanCLM ψ) • (1 : C(UnitAddTorus (Fin 2), ℝ)), by
          rw [LinearMap.mem_ker]
          change torusMeanCLM (ψ - (torusMeanCLM ψ) • (1 : C(UnitAddTorus (Fin 2), ℝ))) = 0
          rw [map_sub, map_smul, smul_eq_mul]
          have h1 : torusMeanCLM (1 : C(UnitAddTorus (Fin 2), ℝ)) = 1 := by
            simp [torusMeanCLM]
          rw [h1, mul_one, sub_self]⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_add, map_add, add_smul]
        abel
      map_smul' := fun c ψ ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, smul_sub,
          RingHom.id_apply, mul_smul] }
    2
    (fun ψ ↦ by
      have hm : |torusMeanCLM ψ| ≤ ‖ψ‖ := by
        have hp : ‖torusMeanCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        calc |torusMeanCLM ψ| = ‖torusMeanCLM ψ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖torusMeanCLM‖ * ‖ψ‖ := torusMeanCLM.le_opNorm ψ
          _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg ψ)
          _ = ‖ψ‖ := one_mul _
      have h1 : ‖(1 : C(UnitAddTorus (Fin 2), ℝ))‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
      change ‖ψ - (torusMeanCLM ψ) • (1 : C(UnitAddTorus (Fin 2), ℝ))‖ ≤ 2 * ‖ψ‖
      calc ‖ψ - (torusMeanCLM ψ) • (1 : C(UnitAddTorus (Fin 2), ℝ))‖
          ≤ ‖ψ‖ + ‖(torusMeanCLM ψ) • (1 : C(UnitAddTorus (Fin 2), ℝ))‖ := norm_sub_le _ _
        _ = ‖ψ‖ + |torusMeanCLM ψ| * ‖(1 : C(UnitAddTorus (Fin 2), ℝ))‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖ψ‖ + ‖ψ‖ * 1 := by gcongr
        _ = 2 * ‖ψ‖ := by ring)

private def zeroMeanKernelOp :
    C(UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2), ℝ) →L[ℝ] (ZeroMeanC2 →L[ℝ] ZeroMeanC2) :=
  LinearMap.mkContinuous
    { toFun := fun K ↦
        (projZeroMean.comp
          (l1ContinuousKernelCLM (volume : Measure (UnitAddTorus (Fin 2)))
            (fun x y ↦ K (x, y)) (IsL1ContinuousKernel.continuous volume K))).comp
          ZeroMeanC2.subtypeL
      map_add' := fun K₁ K₂ ↦ by
        ext ψ x
        change (projZeroMean (l1ContinuousKernelCLM volume (fun a b ↦ (K₁ + K₂) (a, b))
          (IsL1ContinuousKernel.continuous volume (K₁ + K₂)) ψ.1) :
            C(UnitAddTorus (Fin 2), ℝ)) x =
          (projZeroMean (l1ContinuousKernelCLM volume (fun a b ↦ K₁ (a, b))
            (IsL1ContinuousKernel.continuous volume K₁) ψ.1) :
              C(UnitAddTorus (Fin 2), ℝ)) x +
          (projZeroMean (l1ContinuousKernelCLM volume (fun a b ↦ K₂ (a, b))
            (IsL1ContinuousKernel.continuous volume K₂) ψ.1) :
              C(UnitAddTorus (Fin 2), ℝ)) x
        have hadd : l1ContinuousKernelCLM volume (fun a b ↦ (K₁ + K₂) (a, b))
            (IsL1ContinuousKernel.continuous volume (K₁ + K₂)) =
            l1ContinuousKernelCLM volume (fun a b ↦ K₁ (a, b))
              (IsL1ContinuousKernel.continuous volume K₁) +
            l1ContinuousKernelCLM volume (fun a b ↦ K₂ (a, b))
              (IsL1ContinuousKernel.continuous volume K₂) := by
          ext u z
          simp only [l1ContinuousKernelCLM_apply, add_apply,
            ContinuousMap.add_apply, add_mul]
          exact integral_add
            ((IsL1ContinuousKernel.continuous volume K₁).integrable_mul u z)
            ((IsL1ContinuousKernel.continuous volume K₂).integrable_mul u z)
        rw [hadd, add_apply, map_add]
        rfl
      map_smul' := fun c K ↦ by
        ext ψ x
        change (projZeroMean (l1ContinuousKernelCLM volume (fun a b ↦ (c • K) (a, b))
          (IsL1ContinuousKernel.continuous volume (c • K)) ψ.1) :
            C(UnitAddTorus (Fin 2), ℝ)) x =
          c * (projZeroMean (l1ContinuousKernelCLM volume (fun a b ↦ K (a, b))
            (IsL1ContinuousKernel.continuous volume K) ψ.1) :
              C(UnitAddTorus (Fin 2), ℝ)) x
        have hsmul : l1ContinuousKernelCLM volume (fun a b ↦ (c • K) (a, b))
            (IsL1ContinuousKernel.continuous volume (c • K)) =
            c • l1ContinuousKernelCLM volume (fun a b ↦ K (a, b))
              (IsL1ContinuousKernel.continuous volume K) := by
          ext u z
          simp only [l1ContinuousKernelCLM_apply, smul_apply,
            ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
        rw [hsmul, smul_apply, map_smul]
        rfl }
    2
    (fun K ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ by
      have hnorm_l1 : l1ContinuousKernelNorm volume (fun x y ↦ K (x, y)) ≤ ‖K‖ := by
        refine l1ContinuousKernelNorm_le_of_forall (norm_nonneg K) fun x ↦ ?_
        have hint : Integrable (fun y ↦ |K (x, y)|) (volume : Measure (UnitAddTorus (Fin 2))) :=
          (K.continuous.comp
            (continuous_const.prodMk continuous_id)).abs.integrable_of_hasCompactSupport
            (.of_compactSpace _)
        have hle := integral_mono hint (integrable_const ‖K‖) fun y ↦ by
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm K (x, y)
        simpa [measure_univ] using hle
      have h1 : ‖l1ContinuousKernelCLM volume (fun x y ↦ K (x, y))
          (IsL1ContinuousKernel.continuous volume K) ψ.1‖ ≤ ‖K‖ * ‖ψ‖ :=
        (norm_l1ContinuousKernelCLM_apply_le volume _ _ ψ.1).trans
          (mul_le_mul_of_nonneg_right hnorm_l1 (norm_nonneg ψ))
      have h2 := projZeroMean.le_opNorm
        (l1ContinuousKernelCLM volume (fun x y ↦ K (x, y))
          (IsL1ContinuousKernel.continuous volume K) ψ.1)
      have hp : ‖projZeroMean‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by positivity) _
      calc ‖projZeroMean (l1ContinuousKernelCLM volume (fun x y ↦ K (x, y))
            (IsL1ContinuousKernel.continuous volume K) ψ.1)‖
          ≤ ‖projZeroMean‖ * ‖l1ContinuousKernelCLM volume (fun x y ↦ K (x, y))
              (IsL1ContinuousKernel.continuous volume K) ψ.1‖ := h2
        _ ≤ 2 * (‖K‖ * ‖ψ‖) := mul_le_mul hp h1 (norm_nonneg _) (by positivity)
        _ = 2 * ‖K‖ * ‖ψ‖ := by ring)

private def l2PairingCLM :
    C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun f₁ ↦
        { toFun := fun f₂ ↦ ∫ y : UnitAddTorus (Fin 2), f₁ y * f₂ y ∂volume
          map_add' := fun g₁ g₂ ↦ by
            simp only [ContinuousMap.add_apply, mul_add]
            exact integral_add
              ((f₁.continuous.mul g₁.continuous).integrable_of_hasCompactSupport
                (.of_compactSpace _))
              ((f₁.continuous.mul g₂.continuous).integrable_of_hasCompactSupport
                (.of_compactSpace _))
          map_smul' := fun c g ↦ by
            have h1 : (fun y : UnitAddTorus (Fin 2) ↦ f₁ y * (c • g) y) =
                fun y ↦ c * (f₁ y * g y) := funext fun y ↦ by
              simp only [ContinuousMap.smul_apply, smul_eq_mul]
              ring
            change ∫ y : UnitAddTorus (Fin 2), f₁ y * (c • g) y ∂volume =
              c • ∫ y : UnitAddTorus (Fin 2), f₁ y * g y ∂volume
            rw [h1, integral_const_mul, smul_eq_mul] }
      map_add' := fun f₁ f₂ ↦ by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.add_apply, add_mul]
        exact integral_add
          ((f₁.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((f₂.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f₁ ↦ by
        ext g
        change ∫ y : UnitAddTorus (Fin 2), (c • f₁) y * g y ∂volume =
          c * ∫ y : UnitAddTorus (Fin 2), f₁ y * g y ∂volume
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] }
    1
    (fun f₁ f₂ ↦ by
      rw [one_mul, Real.norm_eq_abs]
      refine abs_integral_le_integral_abs.trans ?_
      have hint : Integrable (fun y ↦ |f₁ y * f₂ y|) (volume : Measure (UnitAddTorus (Fin 2))) :=
        (f₁.continuous.mul f₂.continuous).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hle := integral_mono hint (integrable_const (‖f₁‖ * ‖f₂‖)) fun y ↦ by
        rw [abs_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm f₁ y)
          (ContinuousMap.norm_coe_le_norm f₂ y) (abs_nonneg _) (norm_nonneg f₁)
      simpa [measure_univ] using hle)

private theorem contDiff_discreteCell2D_slice (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) {g : SpaceTimeTorus 2 → ℝ} (hg : IsSmoothSpaceTime 2 g)
    (hgmean : IsMeanZeroSpace 2 g) :
    ∃ hcont : ∀ τ : ℝ, Continuous (fun x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x)),
      ContDiff ℝ ∞ fun τ : ℝ ↦
        (⟨fun x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x), hcont τ⟩ :
          C(UnitAddTorus (Fin 2), ℝ)) := by
  obtain ⟨M, hM, hgb⟩ := hg.exists_abs_le
  have hcell_cont : ∀ τ : ℝ,
      Continuous (fun x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x)) := fun τ ↦
    (continuous_discreteCell2D v hσ hN hg.continuous hgmean).comp
      (continuous_const.prodMk continuous_id)
  refine ⟨hcell_cont, ?_⟩
  let K₁ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK₁ : IsCompact K₁ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let q₁ : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun u i ↦ (u i : UnitAddCircle)
  have hq₁ : Topology.IsQuotientMap q₁ := TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap
  have hK₁_surj : ∀ a : UnitAddTorus (Fin 2), ∃ u ∈ K₁, q₁ u = a := fun a ↦ by
    refine ⟨fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (a i) : ℝ), fun i _ ↦ ?_, ?_⟩
    · have h2 : (AddCircle.equivIco (1 : ℝ) 0 (a i) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (a i)).2
      exact ⟨h2.1, h2.2.le⟩
    · ext i
      exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := a i)
  let q₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) :=
    fun u ↦ (q₁ u.1, q₁ u.2)
  have hq₂ : Topology.IsQuotientMap q₂ :=
    (TauCeti.UnitAddTorus.isOpenQuotientMap_coe.prodMap
      TauCeti.UnitAddTorus.isOpenQuotientMap_coe).isQuotientMap
  let K₂ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := K₁ ×ˢ K₁
  have hK₂ : IsCompact K₂ := hK₁.prod hK₁
  have hK₂_surj : ∀ a : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2), ∃ u ∈ K₂, q₂ u = a :=
    fun ⟨a₁, a₂⟩ ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := hK₁_surj a₁
      obtain ⟨u₂, hu₂, rfl⟩ := hK₁_surj a₂
      exact ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, rfl⟩
  obtain ⟨hKc, hK_cd⟩ := contDiff_continuousMap_of_lift hq₂ hK₂ hK₂_surj
    (H := ℝ) (F := fun τ p ↦ periodKernelDensity2D v σ N (τ : UnitAddCircle) p.1 p.2)
    (contDiff_periodKernelDensity2D_lift v hσ hN)
  obtain ⟨hGc, hG_cd⟩ := contDiff_continuousMap_of_lift hq₁ hK₁ hK₁_surj
    (H := ℝ) (F := fun τ x ↦ finiteCellSum v σ N g ((τ : UnitAddCircle), x))
    (by simpa only [spaceTimeLift_apply] using
      isSmoothSpaceTime_iff.mp (isSmoothSpaceTime_finiteCellSum v hσ hN hg))
  let K_map : ℝ → C(UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2), ℝ) :=
    fun τ ↦ ⟨fun p ↦ periodKernelDensity2D v σ N (τ : UnitAddCircle) p.1 p.2, hKc τ⟩
  let G_map : ℝ → C(UnitAddTorus (Fin 2), ℝ) :=
    fun τ ↦ ⟨fun x ↦ finiteCellSum v σ N g ((τ : UnitAddCircle), x), hGc τ⟩
  let T_op : ℝ → (ZeroMeanC2 →L[ℝ] ZeroMeanC2) := fun τ ↦ zeroMeanKernelOp (K_map τ)
  let A_op : ℝ → (ZeroMeanC2 →L[ℝ] ZeroMeanC2) := fun τ ↦
    ContinuousLinearMap.id ℝ ZeroMeanC2 - T_op τ
  have hT_cd : ContDiff ℝ ∞ T_op := zeroMeanKernelOp.contDiff.comp hK_cd
  have hA_cd : ContDiff ℝ ∞ A_op := contDiff_const.sub hT_cd
  have hT_apply : ∀ (τ : ℝ) (ψ : ZeroMeanC2) (x : UnitAddTorus (Fin 2)),
      ((T_op τ ψ : ZeroMeanC2) : C(UnitAddTorus (Fin 2), ℝ)) x =
        periodOp2DCLM v σ hN (τ : UnitAddCircle) ψ.1 x := fun τ ψ x ↦ by
    have hl1_eq : ∀ z : UnitAddTorus (Fin 2),
        l1ContinuousKernelCLM volume (fun a b ↦ K_map τ (a, b))
          (IsL1ContinuousKernel.continuous volume (K_map τ)) ψ.1 z =
          periodOp2D v σ N (τ : UnitAddCircle) ψ.1 z := fun z ↦ by
      rw [l1ContinuousKernelCLM_apply, periodOp2D_apply,
        periodKernel2D_eq_withDensity v hσ hN (τ : UnitAddCircle) z]
      have hd_meas : Measurable (fun y : UnitAddTorus (Fin 2) ↦
          ENNReal.ofReal (periodKernelDensity2D v σ N (τ : UnitAddCircle) z y)) :=
        ((continuous_periodKernelDensity2D v σ hN).comp
          (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul hd_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [K_map, ContinuousMap.coe_mk]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (periodKernelDensity2D_nonneg _ _ _ _ _ _)]
    have hmean_per : torusMeanCLM (l1ContinuousKernelCLM volume
        (fun a b ↦ K_map τ (a, b)) (IsL1ContinuousKernel.continuous volume (K_map τ)) ψ.1) = 0 := by
      change ∫ z : UnitAddTorus (Fin 2),
        l1ContinuousKernelCLM volume (fun a b ↦ K_map τ (a, b))
          (IsL1ContinuousKernel.continuous volume (K_map τ)) ψ.1 z ∂volume = 0
      simp_rw [hl1_eq, periodOp2D_apply]
      have hcomp : (periodKernel2D v σ N (τ : UnitAddCircle) ∘ₖ Kernel.const Unit volume) () =
          volume := by
        rw [Kernel.comp_const, Kernel.const_apply,
          (periodKernel2D_invariant_volume v σ N (τ : UnitAddCircle)).def]
      have hint_ψ : Integrable (fun y : UnitAddTorus (Fin 2) ↦ ψ.1 y)
          ((periodKernel2D v σ N (τ : UnitAddCircle) ∘ₖ Kernel.const Unit volume) ()) := by
        rw [hcomp]
        exact ψ.1.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have heq := (Kernel.integral_comp hint_ψ).symm
      simp only [Kernel.const_apply] at heq
      rw [heq, hcomp]
      exact LinearMap.mem_ker.mp ψ.2
    have hproj : projZeroMean (l1ContinuousKernelCLM volume (fun a b ↦ K_map τ (a, b))
        (IsL1ContinuousKernel.continuous volume (K_map τ)) ψ.1) =
        ⟨l1ContinuousKernelCLM volume (fun a b ↦ K_map τ (a, b))
          (IsL1ContinuousKernel.continuous volume (K_map τ)) ψ.1,
          LinearMap.mem_ker.mpr hmean_per⟩ := by
      apply Subtype.ext
      change l1ContinuousKernelCLM volume _ _ ψ.1 -
          (torusMeanCLM _) • (1 : C(UnitAddTorus (Fin 2), ℝ)) =
        l1ContinuousKernelCLM volume _ _ ψ.1
      rw [hmean_per, zero_smul, sub_zero]
    change (projZeroMean (l1ContinuousKernelCLM volume (fun a b ↦ K_map τ (a, b))
      (IsL1ContinuousKernel.continuous volume (K_map τ)) ψ.1) :
        C(UnitAddTorus (Fin 2), ℝ)) x =
      periodOp2DCLM v σ hN (τ : UnitAddCircle) ψ.1 x
    rw [hproj]
    dsimp only
    rw [hl1_eq, periodOp2DCLM_apply v hσ hN (τ : UnitAddCircle) ψ.1 x]
  obtain ⟨hδ_pos, hδ_lt, _⟩ := periodKernel2D_isDoeblinMinorized v hσ hN 0
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  have hT_norm_lt : ∀ τ : ℝ, ‖T_op τ‖ < 1 := fun τ ↦ by
    have hnorm_le : ‖T_op τ‖ ≤ 1 - δ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr hδ_lt.le) fun ψ ↦ ?_
      refine (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hδ_lt.le)
        (norm_nonneg ψ))).mpr fun x ↦ ?_
      change |((T_op τ ψ : ZeroMeanC2) : C(UnitAddTorus (Fin 2), ℝ)) x| ≤ (1 - δ) * ‖ψ‖
      rw [hT_apply, periodOp2DCLM_apply v hσ hN (τ : UnitAddCircle) ψ.1 x, periodOp2D_apply,
        periodKernel2D_eq_withDensity v hσ hN (τ : UnitAddCircle) x]
      have hd_meas : Measurable (fun y : UnitAddTorus (Fin 2) ↦
          ENNReal.ofReal (periodKernelDensity2D v σ N (τ : UnitAddCircle) x y)) :=
        ((continuous_periodKernelDensity2D v σ hN).comp
          (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul hd_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have heq_dens : (fun y : UnitAddTorus (Fin 2) ↦
          (ENNReal.ofReal (periodKernelDensity2D v σ N (τ : UnitAddCircle) x y)).toReal • ψ.1 y) =
          fun y ↦ periodKernelDensity2D v σ N (τ : UnitAddCircle) x y * ψ.1 y := funext fun y ↦ by
        rw [smul_eq_mul, ENNReal.toReal_ofReal (periodKernelDensity2D_nonneg _ _ _ _ _ _)]
      rw [heq_dens]
      have hK_cont : Continuous (fun y : UnitAddTorus (Fin 2) ↦
          periodKernelDensity2D v σ N (τ : UnitAddCircle) x y) :=
        (continuous_periodKernelDensity2D v σ hN).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hint_Kψ : Integrable (fun y : UnitAddTorus (Fin 2) ↦
          periodKernelDensity2D v σ N (τ : UnitAddCircle) x y * ψ.1 y) volume :=
        (hK_cont.mul ψ.1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hint_δψ : Integrable (fun y : UnitAddTorus (Fin 2) ↦ δ * ψ.1 y) volume :=
        (continuous_const.mul ψ.1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hmean_ψ : ∫ y : UnitAddTorus (Fin 2), δ * ψ.1 y ∂volume = 0 := by
        rw [integral_const_mul]
        have h0 : ∫ y : UnitAddTorus (Fin 2), ψ.1 y ∂volume = 0 := LinearMap.mem_ker.mp ψ.2
        rw [h0, mul_zero]
      have hsub_int : ∫ y : UnitAddTorus (Fin 2),
          periodKernelDensity2D v σ N (τ : UnitAddCircle) x y * ψ.1 y ∂volume =
          ∫ y : UnitAddTorus (Fin 2),
            (periodKernelDensity2D v σ N (τ : UnitAddCircle) x y - δ) * ψ.1 y ∂volume := by
        have h1 : (fun y : UnitAddTorus (Fin 2) ↦
            (periodKernelDensity2D v σ N (τ : UnitAddCircle) x y - δ) * ψ.1 y) =
            fun y ↦ periodKernelDensity2D v σ N (τ : UnitAddCircle) x y * ψ.1 y - δ * ψ.1 y :=
          funext fun y ↦ sub_mul _ _ _
        rw [h1, integral_sub hint_Kψ hint_δψ, hmean_ψ, sub_zero]
      rw [hsub_int]
      have hsub_nn : ∀ y : UnitAddTorus (Fin 2),
          0 ≤ periodKernelDensity2D v σ N (τ : UnitAddCircle) x y - δ := fun y ↦
        sub_nonneg.mpr (periodKernelDensity2D_ge v hσ hN (τ : UnitAddCircle) x y)
      have hint_abs : Integrable (fun y : UnitAddTorus (Fin 2) ↦
          |(periodKernelDensity2D v σ N (τ : UnitAddCircle) x y - δ) * ψ.1 y|) volume :=
        ((hK_cont.sub continuous_const).mul ψ.1.continuous).abs.integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hint_rhs : Integrable (fun y : UnitAddTorus (Fin 2) ↦
          (periodKernelDensity2D v σ N (τ : UnitAddCircle) x y - δ) * ‖ψ‖) volume :=
        ((hK_cont.sub continuous_const).mul continuous_const).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hint_K1 : Integrable (fun y : UnitAddTorus (Fin 2) ↦
          periodKernelDensity2D v σ N (τ : UnitAddCircle) x y) volume :=
        hK_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hK_int1 : ∫ y : UnitAddTorus (Fin 2),
          periodKernelDensity2D v σ N (τ : UnitAddCircle) x y ∂volume = 1 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
        have hdt : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
        have h1 := integral_multiStepKernelDensity2D_succ v hσ hdt (τ : UnitAddCircle) m x
        simpa only [periodKernelDensity2D_def, hm] using h1
      calc |∫ y : UnitAddTorus (Fin 2),
            (periodKernelDensity2D v σ N (τ : UnitAddCircle) x y - δ) * ψ.1 y ∂volume|
          ≤ ∫ y : UnitAddTorus (Fin 2),
              |(periodKernelDensity2D v σ N (τ : UnitAddCircle) x y - δ) * ψ.1 y| ∂volume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y : UnitAddTorus (Fin 2),
              (periodKernelDensity2D v σ N (τ : UnitAddCircle) x y - δ) * ‖ψ‖ ∂volume := by
            refine integral_mono hint_abs hint_rhs fun y ↦ ?_
            rw [abs_mul, abs_of_nonneg (hsub_nn y)]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm ψ.1 y) (hsub_nn y)
        _ = (∫ y : UnitAddTorus (Fin 2),
              (periodKernelDensity2D v σ N (τ : UnitAddCircle) x y - δ) ∂volume) * ‖ψ‖ :=
            integral_mul_const _ _
        _ = (1 - δ) * ‖ψ‖ := by
            rw [integral_sub hint_K1 (integrable_const δ), hK_int1, integral_const,
              Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    linarith
  have hA_inv : ∀ τ : ℝ, (A_op τ).IsInvertible := fun τ ↦ by
    let u : (ZeroMeanC2 →L[ℝ] ZeroMeanC2)ˣ := Units.oneSub (T_op τ) (hT_norm_lt τ)
    have h1 : A_op τ ∘L ((u⁻¹ : (ZeroMeanC2 →L[ℝ] ZeroMeanC2)ˣ) :
        ZeroMeanC2 →L[ℝ] ZeroMeanC2) = ContinuousLinearMap.id ℝ ZeroMeanC2 := by
      change (u : ZeroMeanC2 →L[ℝ] ZeroMeanC2) *
        ((u⁻¹ : (ZeroMeanC2 →L[ℝ] ZeroMeanC2)ˣ) : ZeroMeanC2 →L[ℝ] ZeroMeanC2) = 1
      simp
    have h2 : ((u⁻¹ : (ZeroMeanC2 →L[ℝ] ZeroMeanC2)ˣ) :
        ZeroMeanC2 →L[ℝ] ZeroMeanC2) ∘L A_op τ = ContinuousLinearMap.id ℝ ZeroMeanC2 := by
      change ((u⁻¹ : (ZeroMeanC2 →L[ℝ] ZeroMeanC2)ˣ) : ZeroMeanC2 →L[ℝ] ZeroMeanC2) *
        (u : ZeroMeanC2 →L[ℝ] ZeroMeanC2) = 1
      simp
    exact ContinuousLinearMap.IsInvertible.of_inverse h1 h2
  have hinv_cd : ContDiff ℝ ∞ (fun τ : ℝ ↦ ContinuousLinearMap.inverse (A_op τ)) := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    exact ((hA_inv τ).contDiffAt_map_inverse (n := ∞)).comp τ (hA_cd.contDiffAt)
  let G₀ : ℝ → ZeroMeanC2 := fun τ ↦ projZeroMean (G_map τ)
  have hG₀_cd : ContDiff ℝ ∞ G₀ := projZeroMean.contDiff.comp hG_cd
  let w₀ : ℝ → ZeroMeanC2 := fun τ ↦ (ContinuousLinearMap.inverse (A_op τ)) (G₀ τ)
  have hw₀_cd : ContDiff ℝ ∞ w₀ := hinv_cd.clm_apply hG₀_cd
  have hw₀_eq : ∀ τ : ℝ, (w₀ τ : C(UnitAddTorus (Fin 2), ℝ)) =
      ⟨fun x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x), hcell_cont τ⟩ := fun τ ↦ by
    have hcell_mean : (⟨fun x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x),
        hcell_cont τ⟩ : C(UnitAddTorus (Fin 2), ℝ)) ∈ ZeroMeanC2 := by
      rw [LinearMap.mem_ker]
      exact isMeanZeroSpace_iff.mp (discreteCell2D_meanZero v hσ hN hM hg.measurable hgb hgmean)
        (τ : UnitAddCircle)
    let wc : ZeroMeanC2 :=
      ⟨⟨fun x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x), hcell_cont τ⟩, hcell_mean⟩
    have hG_mean : torusMeanCLM (G_map τ) = 0 :=
      isMeanZeroSpace_iff.mp (finiteCellSum_meanZero v σ N hg.measurable hgb hgmean)
        (τ : UnitAddCircle)
    have hG_eq : G₀ τ = ⟨G_map τ, LinearMap.mem_ker.mpr hG_mean⟩ := by
      apply Subtype.ext
      change G_map τ - (torusMeanCLM (G_map τ)) • (1 : C(UnitAddTorus (Fin 2), ℝ)) = G_map τ
      rw [hG_mean, zero_smul, sub_zero]
    have hAw : A_op τ wc = G₀ τ := by
      apply Subtype.ext
      ext x
      have heq := discreteCell2D_eq_finiteSum_add_periodOp2D v hσ hN hM hg.measurable hgb hgmean
        (τ : UnitAddCircle) x
      change wc.1 x - ((T_op τ wc : ZeroMeanC2) : C(UnitAddTorus (Fin 2), ℝ)) x = (G₀ τ).1 x
      rw [hT_apply, periodOp2DCLM_apply v hσ hN (τ : UnitAddCircle) wc.1 x, hG_eq]
      change discreteCell2D v σ N g ((τ : UnitAddCircle), x) -
          periodOp2D v σ N (τ : UnitAddCircle)
            (fun y ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), y)) x =
        finiteCellSum v σ N g ((τ : UnitAddCircle), x)
      rw [heq, finiteCellSum_apply]
      ring
    have hw_eq : w₀ τ = wc := (hA_inv τ).inverse_apply_eq.mpr hAw.symm
    exact congrArg Subtype.val hw_eq
  have hw_sub : ContDiff ℝ ∞ fun τ : ℝ ↦ (w₀ τ : C(UnitAddTorus (Fin 2), ℝ)) :=
    ZeroMeanC2.subtypeL.contDiff.comp hw₀_cd
  simpa only [hw₀_eq] using hw_sub

/-- **Joint $C^\infty$ smoothness (`lem:existenceofcellpro`)**: `discreteCell2D v σ N g` is smooth
on `SpaceTimeTorus 2` whenever `g` is smooth with spatial zero mean, `σ ≠ 0`, and `0 < N`. -/
theorem isSmoothSpaceTime_discreteCell2D (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) {g : SpaceTimeTorus 2 → ℝ} (hg : IsSmoothSpaceTime 2 g)
    (hgmean : IsMeanZeroSpace 2 g) :
    IsSmoothSpaceTime 2 (discreteCell2D v σ N g) := by
  obtain ⟨M, hM, hgb⟩ := hg.exists_abs_le
  obtain ⟨hw_cont, hw_cd⟩ := contDiff_discreteCell2D_slice v hσ hN hg hgmean
  let w_slice : ℝ → C(UnitAddTorus (Fin 2), ℝ) := fun τ ↦
    ⟨fun x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x), hw_cont τ⟩
  let K₁ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK₁ : IsCompact K₁ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let q₁ : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun u i ↦ (u i : UnitAddCircle)
  have hq₁ : Topology.IsQuotientMap q₁ := TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap
  have hK₁_surj : ∀ a : UnitAddTorus (Fin 2), ∃ u ∈ K₁, q₁ u = a := fun a ↦ by
    refine ⟨fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (a i) : ℝ), fun i _ ↦ ?_, ?_⟩
    · have h2 : (AddCircle.equivIco (1 : ℝ) 0 (a i) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (a i)).2
      exact ⟨h2.1, h2.2.le⟩
    · ext i
      exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := a i)
  have hK_lift : ContDiff ℝ ∞ fun q : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦
      periodKernelDensity2D v σ N (q.1.1 : UnitAddCircle)
        (fun i ↦ (q.1.2 i : UnitAddCircle)) (q₁ q.2) :=
    (contDiff_periodKernelDensity2D_lift v hσ hN).comp
      ((contDiff_fst.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ × (Fin 2 → ℝ)) (F := Fin 2 → ℝ))).prodMk
        ((contDiff_snd.comp
          (contDiff_fst (𝕜 := ℝ) (E := ℝ × (Fin 2 → ℝ)) (F := Fin 2 → ℝ))).prodMk contDiff_snd))
  obtain ⟨hKc, hK_cd⟩ := contDiff_continuousMap_of_lift hq₁ hK₁ hK₁_surj
    (H := ℝ × (Fin 2 → ℝ))
    (F := fun p y ↦ periodKernelDensity2D v σ N (p.1 : UnitAddCircle)
      (fun i ↦ (p.2 i : UnitAddCircle)) y)
    hK_lift
  let K_slice : ℝ × (Fin 2 → ℝ) → C(UnitAddTorus (Fin 2), ℝ) := fun p ↦
    ⟨fun y ↦ periodKernelDensity2D v σ N (p.1 : UnitAddCircle)
      (fun i ↦ (p.2 i : UnitAddCircle)) y, hKc p⟩
  have hper_cd : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) ↦
      l2PairingCLM (K_slice p) (w_slice p.1) :=
    (l2PairingCLM.contDiff.comp hK_cd).clm_apply (hw_cd.comp contDiff_fst)
  have hfin_cd := isSmoothSpaceTime_iff.mp (isSmoothSpaceTime_finiteCellSum v hσ hN hg)
  have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦ discreteCell2D v σ N g (spaceTimeLift p.1 p.2)) =
      fun p : ℝ × (Fin 2 → ℝ) ↦
        finiteCellSum v σ N g (spaceTimeLift p.1 p.2) +
          l2PairingCLM (K_slice p) (w_slice p.1) := funext fun p ↦ by
    rw [spaceTimeLift_apply]
    have h1 := discreteCell2D_eq_finiteSum_add_periodOp2D v hσ hN hM hg.measurable hgb hgmean
      (p.1 : UnitAddCircle) (fun i ↦ (p.2 i : UnitAddCircle))
    rw [h1, finiteCellSum_apply]
    congr 1
    rw [periodOp2D_apply, periodKernel2D_eq_withDensity v hσ hN (p.1 : UnitAddCircle) _]
    have hd_meas : Measurable (fun y : UnitAddTorus (Fin 2) ↦
        ENNReal.ofReal (periodKernelDensity2D v σ N (p.1 : UnitAddCircle)
          (fun i ↦ (p.2 i : UnitAddCircle)) y)) :=
      ((continuous_periodKernelDensity2D v σ hN).comp
        (continuous_const.prodMk
          (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    change ∫ y : UnitAddTorus (Fin 2),
        (ENNReal.ofReal (periodKernelDensity2D v σ N (p.1 : UnitAddCircle)
          (fun i ↦ (p.2 i : UnitAddCircle)) y)).toReal •
            discreteCell2D v σ N g ((p.1 : UnitAddCircle), y) ∂volume =
      ∫ y : UnitAddTorus (Fin 2), K_slice p y * w_slice p.1 y ∂volume
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [K_slice, w_slice, ContinuousMap.coe_mk]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (periodKernelDensity2D_nonneg _ _ _ _ _ _)]
  rw [isSmoothSpaceTime_iff, heq]
  exact hfin_cd.add hper_cd

/-- Joint $C^\infty$ smoothness of `discreteCell1 v σ N` on `SpaceTimeTorus 2`. -/
theorem isSmoothSpaceTime_discreteCell1 (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    IsSmoothSpaceTime 2 (discreteCell1 v σ N) := by
  rw [discreteCell1_def]
  exact isSmoothSpaceTime_discreteCell2D v hσ hN (v.smooth 0) (v.meanZero 0)

end CellSmoothness

end Papers.arxiv_2106_00953
