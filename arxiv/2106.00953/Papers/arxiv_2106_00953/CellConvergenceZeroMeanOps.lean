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

public import Papers.arxiv_2106_00953.CellConvergenceMartingale

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Spatial Mean-Zero Banach Operators for `periodOp2D`

Constructs the continuous mean-zero subspace `ZeroMeanC2` on `C(UnitAddTorus (Fin 2), ℝ)`,
the bounded projection `projZeroMean`, the smooth kernel evaluation family `periodKernelCLM`,
and the smooth period operator family `periodZeroMeanOp` with its uniform-in-`(N, τ)` Doeblin
contraction bound `‖periodZeroMeanOp v hσ hN τ‖ ≤ 1 - δ`, supporting Section 4.3
(`sec:ConvergenceDiscreteProblem`, Theorem 4.6 `thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».torusMeanCLM`, `Papers.«arxiv-2106.00953».ZeroMeanC2`,
  `Papers.«arxiv-2106.00953».projZeroMean`, `Papers.«arxiv-2106.00953».norm_projZeroMean_le`
* `Papers.«arxiv-2106.00953».periodKernelCLM`, `Papers.«arxiv-2106.00953».contDiff_periodKernelCLM`
* `Papers.«arxiv-2106.00953».periodZeroMeanOp`,
  `Papers.«arxiv-2106.00953».contDiff_periodZeroMeanOp`,
  `Papers.«arxiv-2106.00953».norm_periodZeroMeanOp_le_uniform`

## Source correspondence

* Banach operator framework for `(I - I_{τ,1+τ})⁻¹` in Section 4.3 (`thm:disc-to-cont`) of
  `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section PeriodCLMs

/-- Continuous linear functional computing the spatial mean on `C(UnitAddTorus (Fin 2), ℝ)`. -/
def torusMeanCLM : C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] ℝ :=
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

@[simp] theorem torusMeanCLM_apply (ψ : C(UnitAddTorus (Fin 2), ℝ)) :
    torusMeanCLM ψ = ∫ y : UnitAddTorus (Fin 2), ψ y ∂volume := by
  rfl

/-- Closed subspace of continuous spatial mean-zero functions on `UnitAddTorus (Fin 2)`. -/
abbrev ZeroMeanC2 : Submodule ℝ C(UnitAddTorus (Fin 2), ℝ) :=
  LinearMap.ker (torusMeanCLM : C(UnitAddTorus (Fin 2), ℝ) →ₗ[ℝ] ℝ)

/-- Continuous linear projection `ψ ↦ ψ - 𝔼[ψ]` onto `ZeroMeanC2` with operator norm `≤ 2`. -/
def projZeroMean : C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] ZeroMeanC2 :=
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

theorem norm_projZeroMean_le : ‖projZeroMean‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Pointwise evaluation of `projZeroMean`. -/
@[simp] theorem projZeroMean_apply (ψ : C(UnitAddTorus (Fin 2), ℝ)) :
    (projZeroMean ψ : C(UnitAddTorus (Fin 2), ℝ)) =
      ψ - (torusMeanCLM ψ) • (1 : C(UnitAddTorus (Fin 2), ℝ)) := by
  rfl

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
      calc ‖projZeroMean (l1ContinuousKernelCLM volume (fun x y ↦ K (x, y))
            (IsL1ContinuousKernel.continuous volume K) ψ.1)‖
          ≤ ‖projZeroMean‖ * ‖l1ContinuousKernelCLM volume (fun x y ↦ K (x, y))
              (IsL1ContinuousKernel.continuous volume K) ψ.1‖ := h2
        _ ≤ 2 * (‖K‖ * ‖ψ‖) := mul_le_mul norm_projZeroMean_le h1 (norm_nonneg _) (by positivity)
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

/-- Continuous linear evaluation functional `q ↦ (ψ ↦ periodOp2D v σ N (q.1) ψ (q.2))` as a
smooth map `STVec → C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] ℝ`. -/
def periodKernelCLM (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    STVec → C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] ℝ :=
  fun q ↦
    let Kq : C(UnitAddTorus (Fin 2), ℝ) :=
      ⟨fun y ↦ periodKernelDensity2D v σ N (q.1 : UnitAddCircle)
        (fun i ↦ (q.2 i : UnitAddCircle)) y,
        (continuous_periodKernelDensity2D v σ hN).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
    l2PairingCLM Kq

theorem periodKernelCLM_apply (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    (q : STVec) (ψ : C(UnitAddTorus (Fin 2), ℝ)) :
    periodKernelCLM v σ hN q ψ =
      periodOp2D v σ N (q.1 : UnitAddCircle) ψ (fun i ↦ (q.2 i : UnitAddCircle)) := by
  dsimp only [periodKernelCLM, l2PairingCLM]
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [periodOp2D_apply, periodKernel2D_eq_withDensity v hσ hN (q.1 : UnitAddCircle) _]
  have hd_meas : Measurable (fun y : UnitAddTorus (Fin 2) ↦
      ENNReal.ofReal (periodKernelDensity2D v σ N (q.1 : UnitAddCircle)
        (fun i ↦ (q.2 i : UnitAddCircle)) y)) :=
    ((continuous_periodKernelDensity2D v σ hN).comp
      (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change periodKernelDensity2D v σ N (q.1 : UnitAddCircle)
      (fun i ↦ (q.2 i : UnitAddCircle)) y * ψ y =
    (ENNReal.ofReal (periodKernelDensity2D v σ N (q.1 : UnitAddCircle)
      (fun i ↦ (q.2 i : UnitAddCircle)) y)).toReal • ψ y
  rw [smul_eq_mul, ENNReal.toReal_ofReal (periodKernelDensity2D_nonneg _ _ _ _ _ _)]

theorem contDiff_periodKernelCLM (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    ContDiff ℝ ∞ (periodKernelCLM v σ hN) := by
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
  have hK_lift : ContDiff ℝ ∞ fun q : STVec × (Fin 2 → ℝ) ↦
      periodKernelDensity2D v σ N (q.1.1 : UnitAddCircle)
        (fun i ↦ (q.1.2 i : UnitAddCircle)) (q₁ q.2) :=
    (contDiff_periodKernelDensity2D_lift v hσ hN).comp
      ((contDiff_fst.comp (contDiff_fst (𝕜 := ℝ) (E := STVec) (F := Fin 2 → ℝ))).prodMk
        ((contDiff_snd.comp
          (contDiff_fst (𝕜 := ℝ) (E := STVec) (F := Fin 2 → ℝ))).prodMk contDiff_snd))
  obtain ⟨hKc, hK_cd⟩ := contDiff_continuousMap_of_lift hq₁ hK₁ hK₁_surj
    (H := STVec)
    (F := fun q y ↦ periodKernelDensity2D v σ N (q.1 : UnitAddCircle)
      (fun i ↦ (q.2 i : UnitAddCircle)) y)
    hK_lift
  have heq : periodKernelCLM v σ hN = fun q ↦
      l2PairingCLM ⟨fun y ↦ periodKernelDensity2D v σ N (q.1 : UnitAddCircle)
        (fun i ↦ (q.2 i : UnitAddCircle)) y, hKc q⟩ := by
    ext q ψ
    rfl
  rw [heq]
  exact l2PairingCLM.contDiff.comp hK_cd

/-- One-period operator `T_τ : ZeroMeanC2 →L[ℝ] ZeroMeanC2` restricting `periodOp2D v σ N τ`
to spatial mean-zero continuous functions. -/
def periodZeroMeanOp (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N)
    (τ : ℝ) : ZeroMeanC2 →L[ℝ] ZeroMeanC2 :=
  let Kτ : C(UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2), ℝ) :=
    ⟨fun p ↦ periodKernelDensity2D v σ N (τ : UnitAddCircle) p.1 p.2,
      (continuous_periodKernelDensity2D v σ hN).comp (continuous_const.prodMk continuous_id)⟩
  zeroMeanKernelOp Kτ

theorem periodZeroMeanOp_apply (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    (τ : ℝ) (ψ : ZeroMeanC2) (x : UnitAddTorus (Fin 2)) :
    ((periodZeroMeanOp v σ hN τ ψ : ZeroMeanC2) : C(UnitAddTorus (Fin 2), ℝ)) x =
      periodOp2D v σ N (τ : UnitAddCircle) ψ.1 x := by
  let Kτ : C(UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2), ℝ) :=
    ⟨fun p ↦ periodKernelDensity2D v σ N (τ : UnitAddCircle) p.1 p.2,
      (continuous_periodKernelDensity2D v σ hN).comp (continuous_const.prodMk continuous_id)⟩
  have hl1_eq : ∀ z : UnitAddTorus (Fin 2),
      l1ContinuousKernelCLM volume (fun a b ↦ Kτ (a, b))
        (IsL1ContinuousKernel.continuous volume Kτ) ψ.1 z =
        periodOp2D v σ N (τ : UnitAddCircle) ψ.1 z := fun z ↦ by
    rw [l1ContinuousKernelCLM_apply, periodOp2D_apply,
      periodKernel2D_eq_withDensity v hσ hN (τ : UnitAddCircle) z]
    have hd_meas : Measurable (fun y : UnitAddTorus (Fin 2) ↦
        ENNReal.ofReal (periodKernelDensity2D v σ N (τ : UnitAddCircle) z y)) :=
      ((continuous_periodKernelDensity2D v σ hN).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change periodKernelDensity2D v σ N (τ : UnitAddCircle) z y * ψ.1 y =
      (ENNReal.ofReal (periodKernelDensity2D v σ N (τ : UnitAddCircle) z y)).toReal • ψ.1 y
    rw [smul_eq_mul, ENNReal.toReal_ofReal (periodKernelDensity2D_nonneg _ _ _ _ _ _)]
  have hmean_per : torusMeanCLM (l1ContinuousKernelCLM volume
      (fun a b ↦ Kτ (a, b)) (IsL1ContinuousKernel.continuous volume Kτ) ψ.1) = 0 := by
    change ∫ z : UnitAddTorus (Fin 2),
      l1ContinuousKernelCLM volume (fun a b ↦ Kτ (a, b))
        (IsL1ContinuousKernel.continuous volume Kτ) ψ.1 z ∂volume = 0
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
  have hproj : projZeroMean (l1ContinuousKernelCLM volume (fun a b ↦ Kτ (a, b))
      (IsL1ContinuousKernel.continuous volume Kτ) ψ.1) =
      ⟨l1ContinuousKernelCLM volume (fun a b ↦ Kτ (a, b))
        (IsL1ContinuousKernel.continuous volume Kτ) ψ.1,
        LinearMap.mem_ker.mpr hmean_per⟩ := by
    apply Subtype.ext
    change l1ContinuousKernelCLM volume _ _ ψ.1 -
        (torusMeanCLM _) • (1 : C(UnitAddTorus (Fin 2), ℝ)) =
      l1ContinuousKernelCLM volume _ _ ψ.1
    rw [hmean_per, zero_smul, sub_zero]
  change (projZeroMean (l1ContinuousKernelCLM volume (fun a b ↦ Kτ (a, b))
    (IsL1ContinuousKernel.continuous volume Kτ) ψ.1) :
      C(UnitAddTorus (Fin 2), ℝ)) x = _
  rw [hproj]
  exact hl1_eq x

theorem contDiff_periodZeroMeanOp (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    ContDiff ℝ ∞ (periodZeroMeanOp v σ hN) := by
  let K₁ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK₁ : IsCompact K₁ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let q₁ : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun u i ↦ (u i : UnitAddCircle)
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
    (H := ℝ) (F := fun (τ : ℝ) p ↦ periodKernelDensity2D v σ N (τ : UnitAddCircle) p.1 p.2)
    (contDiff_periodKernelDensity2D_lift v hσ hN)
  have heq : periodZeroMeanOp v σ hN = fun τ : ℝ ↦
      zeroMeanKernelOp ⟨fun p ↦ periodKernelDensity2D v σ N (τ : UnitAddCircle) p.1 p.2, hKc τ⟩ :=
    funext fun _ ↦ rfl
  rw [heq]
  exact zeroMeanKernelOp.contDiff.comp hK_cd

/-- Uniform-in-`(N, τ)` contraction bound `‖periodZeroMeanOp v σ hN τ‖ ≤ 1 - δ`. -/
theorem norm_periodZeroMeanOp_le_uniform (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {N : ℕ} (hN : 0 < N), ∀ τ : ℝ,
      ‖periodZeroMeanOp v σ hN τ‖ ≤ 1 - δ := by
  obtain ⟨M0, hM0_nn, hM0_b⟩ := (v.smooth 0).exists_abs_le
  obtain ⟨M1, hM1_nn, hM1_b⟩ := (v.smooth 1).exists_abs_le
  let M₀ : Fin 2 → ℝ := ![M0, M1]
  have hM₀_nn : ∀ c, 0 ≤ M₀ c := fun c ↦ by fin_cases c <;> [exact hM0_nn; exact hM1_nn]
  have hM₀_b : ∀ c p, |v.val c p| ≤ M₀ c := fun c p ↦ by
    fin_cases c <;> [exact hM0_b p; exact hM1_b p]
  obtain ⟨hδ_pos, hδ_lt, _⟩ :=
    periodKernel2D_isDoeblinMinorized_uniform v hσ hM₀_nn hM₀_b Nat.one_pos 0
  set δ : ℝ := (2 * π * σ ^ 2)⁻¹ *
    Real.exp (-(1 + (M₀ 0 + M₀ 1) * (1 + 2 * |σ|) + (M₀ 0 ^ 2 + M₀ 1 ^ 2) / 2) / σ ^ 2)
  refine ⟨δ, hδ_pos, hδ_lt, fun {N} hN τ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr hδ_lt.le) fun ψ ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hδ_lt.le)
    (norm_nonneg ψ))).mpr fun x ↦ ?_
  change |((periodZeroMeanOp v σ hN τ ψ : ZeroMeanC2) : C(UnitAddTorus (Fin 2), ℝ)) x| ≤
    (1 - δ) * ‖ψ‖
  rw [periodZeroMeanOp_apply v hσ, periodOp2D_apply,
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
    sub_nonneg.mpr (periodKernelDensity2D_ge_uniform v hσ hM₀_nn hM₀_b hN (τ : UnitAddCircle) x y)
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

end PeriodCLMs

end Papers.arxiv_2106_00953
