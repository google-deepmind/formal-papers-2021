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

public import Papers.arxiv_2106_00953.DoeblinAndKernel
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Transition Kernel Densities and Haar Invariance for the 2D Splitting Scheme

This module develops the 1-step, multi-step, and 1-period transition kernel densities and Haar
`volume` invariance on `UnitAddTorus (Fin 2)` for the 2D splitting scheme `(16)`:

1. **1-step kernel density**: `stepKernelDensity2D` (with the exact drift from `(16)`),
   joint continuity in `(τ, x, y)`, uniform positive lower bound `stepKernelDensity2D_ge`, and
   Radon–Nikodym representation `stepKernel2D_eq_withDensity`.
2. **Haar `volume` invariance**: `torusStepDet2D_measurePreserving` (symplectic Euler preserves
   Haar `volume`), `stepKernel2D_invariant_volume`, `multiStepKernel2D_invariant_volume`, and
   `periodKernel2D_invariant_volume`.
3. **Multi-step & 1-period kernel densities**: Chapman–Kolmogorov convolution densities
   `multiStepKernelDensity2D` and `periodKernelDensity2D`, joint continuity on
   `UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2)`, exact Radon–Nikodym
   representations `multiStepKernel2D_succ_eq_withDensity` and `periodKernel2D_eq_withDensity`,
   and uniform-in-`τ` positive lower bounds (`periodKernelDensity2D_ge`) strictly below `1`
   (`periodKernelDensity2D_lower_lt_one`).

## Main declarations

* `Papers.«arxiv-2106.00953».stepKernelDensity2D`,
  `Papers.«arxiv-2106.00953».continuous_stepKernelDensity2D`,
  `Papers.«arxiv-2106.00953».stepKernelDensity2D_ge`,
  `Papers.«arxiv-2106.00953».stepKernel2D_eq_withDensity`
* `Papers.«arxiv-2106.00953».torusStepDet2D_measurePreserving`,
  `Papers.«arxiv-2106.00953».stepKernel2D_invariant_volume`,
  `Papers.«arxiv-2106.00953».multiStepKernel2D_invariant_volume`,
  `Papers.«arxiv-2106.00953».periodKernel2D_invariant_volume`
* `Papers.«arxiv-2106.00953».multiStepKernelDensity2D`,
  `Papers.«arxiv-2106.00953».periodKernelDensity2D`,
  `Papers.«arxiv-2106.00953».continuous_periodKernelDensity2D`,
  `Papers.«arxiv-2106.00953».periodKernel2D_eq_withDensity`,
  `Papers.«arxiv-2106.00953».periodKernelDensity2D_ge`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Eqns. `(25)`–`(27)` (`eqn:rnkernel`, `eqn:tnkernel`, `eqn:defineKtauktau`).
* Proof of Lemma 4.2 (`lem:kernel`) and uniform-in-`τ` lower bound in Theorem 4.3 (`thm:main-per`).

## Formalization notes

* Eqns. `(25)`/`(26)` (`eqn:rnkernel`, `eqn:tnkernel`) contain a typo in the argument of $v_2$,
  writing $x_1^{n+1} - x_1^n - v_1 \Delta t$ instead of $x_1^n + v_1 \Delta t$; we formalize the
  exact transition density of scheme `(16)` using $x_1^n + v_1 \Delta t$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. 2D 1-Step Kernel Density and Haar `volume` Invariance -/

section StepKernelDensity

/-- Explicit 1-step transition density on `UnitAddTorus (Fin 2)` for scheme `(16)` with variance
`σ ^ 2 * dt` per coordinate. -/
def stepKernelDensity2D (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle)
    (x y : UnitAddTorus (Fin 2)) : ℝ :=
  periodicGaussian1D (σ ^ 2 * dt) (y 0 - torusStepDet2D v dt τ x 0) *
    periodicGaussian1D (σ ^ 2 * dt) (y 1 - torusStepDet2D v dt τ x 1)

/-- Definitional unfolding of `stepKernelDensity2D`. -/
theorem stepKernelDensity2D_def (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) :
    stepKernelDensity2D v σ dt τ = fun x y ↦
      periodicGaussian1D (σ ^ 2 * dt) (y 0 - torusStepDet2D v dt τ x 0) *
        periodicGaussian1D (σ ^ 2 * dt) (y 1 - torusStepDet2D v dt τ x 1) :=
  by rfl

/-- Nonnegativity of `stepKernelDensity2D`. -/
@[simp] theorem stepKernelDensity2D_nonneg (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle)
    (x y : UnitAddTorus (Fin 2)) : 0 ≤ stepKernelDensity2D v σ dt τ x y := by
  rw [stepKernelDensity2D_def v]
  exact mul_nonneg (periodicGaussian1D_nonneg _ _) (periodicGaussian1D_nonneg _ _)

/-- Explicit uniform positive lower bound on `stepKernelDensity2D` when `σ ≠ 0` and `0 < dt`. -/
theorem stepKernelDensity2D_ge (v : VelocityField 2) {σ dt : ℝ} (hσ : σ ≠ 0) (hdt : 0 < dt)
    (τ : UnitAddCircle) (x y : UnitAddTorus (Fin 2)) :
    (2 * π * (σ ^ 2 * dt))⁻¹ * Real.exp (- 1 / (σ ^ 2 * dt)) ≤
      stepKernelDensity2D v σ dt τ x y := by
  have hv : 0 < σ ^ 2 * dt := mul_pos (sq_pos_of_ne_zero hσ) hdt
  have h0 := periodicGaussian1D_ge hv (y 0 - torusStepDet2D v dt τ x 0)
  have h1 := periodicGaussian1D_ge hv (y 1 - torusStepDet2D v dt τ x 1)
  have hmul := mul_le_mul h0 h1 (by positivity) (periodicGaussian1D_nonneg _ _)
  have hsq : (√(2 * π * (σ ^ 2 * dt)))⁻¹ * (√(2 * π * (σ ^ 2 * dt)))⁻¹ =
      (2 * π * (σ ^ 2 * dt))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hexp : Real.exp (-1 / (2 * (σ ^ 2 * dt))) * Real.exp (-1 / (2 * (σ ^ 2 * dt))) =
      Real.exp (-1 / (σ ^ 2 * dt)) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hprod :
      (2 * π * (σ ^ 2 * dt))⁻¹ * Real.exp (-1 / (σ ^ 2 * dt)) =
        ((√(2 * π * (σ ^ 2 * dt)))⁻¹ * Real.exp (-1 / (2 * (σ ^ 2 * dt)))) *
          ((√(2 * π * (σ ^ 2 * dt)))⁻¹ * Real.exp (-1 / (2 * (σ ^ 2 * dt)))) := by
    rw [← hsq, ← hexp]; ring
  exact hprod.symm ▸ hmul

/-- Joint continuity of `stepKernelDensity2D` in `(τ, x, y)`. -/
@[fun_prop] theorem continuous_stepKernelDensity2D (v : VelocityField 2) (σ dt : ℝ) :
    Continuous (fun q : UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
      stepKernelDensity2D v σ dt q.1 q.2.1 q.2.2) := by
  have hdet :
      Continuous (fun q : UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
        torusStepDet2D v dt q.1 q.2.1) :=
    (continuous_torusStepDet2D v dt).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hc : Continuous (periodicGaussian1D (σ ^ 2 * dt)) :=
    continuous_periodicGaussian1D (σ ^ 2 * dt)
  have h0 :
      Continuous (fun q : UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
        periodicGaussian1D (σ ^ 2 * dt) (q.2.2 0 - torusStepDet2D v dt q.1 q.2.1 0)) :=
    hc.comp (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).sub
      ((continuous_apply 0).comp hdet))
  have h1 :
      Continuous (fun q : UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
        periodicGaussian1D (σ ^ 2 * dt) (q.2.2 1 - torusStepDet2D v dt q.1 q.2.1 1)) :=
    hc.comp (((continuous_apply 1).comp (continuous_snd.comp continuous_snd)).sub
      ((continuous_apply 1).comp hdet))
  exact h0.mul h1

/-- Exact Radon–Nikodym density representation of `stepKernel2D` with respect to Haar `volume` on
`UnitAddTorus (Fin 2)`. -/
theorem stepKernel2D_eq_withDensity (v : VelocityField 2) {σ dt : ℝ} (hσ : σ ≠ 0) (hdt : 0 < dt)
    (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    stepKernel2D v σ dt τ x =
      (volume : Measure (UnitAddTorus (Fin 2))).withDensity
        (fun y ↦ ENNReal.ofReal (stepKernelDensity2D v σ dt τ x y)) := by
  have hv : 0 < σ ^ 2 * dt := mul_pos (sq_pos_of_ne_zero hσ) hdt
  have hs : (σ * Real.sqrt dt) ^ 2 = σ ^ 2 * dt := by
    rw [mul_pow, Real.sq_sqrt hdt.le]
  let f : Fin 2 → ℝ → UnitAddCircle := fun i ξ ↦
    torusStepDet2D v dt τ x i + ((σ * Real.sqrt dt * ξ : ℝ) : UnitAddCircle)
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦ by fun_prop
  have hpi : stepKernel2D v σ dt τ x =
      Measure.pi fun i : Fin 2 ↦ (gaussianReal 0 1).map (f i) := by
    rw [stepKernel2D_apply, stdGaussian2D_def]
    have hfun : (fun ξ : Fin 2 → ℝ ↦
        torusStepDet2D v dt τ x + fun i ↦ ((σ * Real.sqrt dt * ξ i : ℝ) : UnitAddCircle)) =
        fun ξ i ↦ f i (ξ i) := funext fun ξ ↦ funext fun i ↦ rfl
    rw [hfun]
    have _ : ∀ i, SigmaFinite ((gaussianReal 0 1).map (f i)) := fun i ↦ inferInstance
    exact Measure.pi_map_pi fun i ↦ (hf_meas i).aemeasurable
  have h1d : ∀ i : Fin 2, (gaussianReal 0 1).map (f i) =
      (volume : Measure UnitAddCircle).withDensity
        (fun yi ↦ ENNReal.ofReal
          (periodicGaussian1D (σ ^ 2 * dt) (yi - torusStepDet2D v dt τ x i))) :=
    fun i ↦ gaussianReal_map_add_mul_coe hv (torusStepDet2D v dt τ x i) hs
  let d₀ : UnitAddCircle → ℝ≥0∞ := fun y₀ ↦
    ENNReal.ofReal (periodicGaussian1D (σ ^ 2 * dt) (y₀ - torusStepDet2D v dt τ x 0))
  let d₁ : UnitAddCircle → ℝ≥0∞ := fun y₁ ↦
    ENNReal.ofReal (periodicGaussian1D (σ ^ 2 * dt) (y₁ - torusStepDet2D v dt τ x 1))
  have hd₀_meas : Measurable d₀ :=
    ((continuous_periodicGaussian1D _).comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hd₁_meas : Measurable d₁ :=
    ((continuous_periodicGaussian1D _).comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
    MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
  let μ : Fin 2 → Measure UnitAddCircle
    | 0 => (volume : Measure UnitAddCircle).withDensity d₀
    | 1 => (volume : Measure UnitAddCircle).withDensity d₁
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    fin_cases i
    · dsimp only [μ]; rw [← h1d 0]; infer_instance
    · dsimp only [μ]; rw [← h1d 1]; infer_instance
  have hμ_sf : ∀ i, SigmaFinite (μ i) := fun i ↦ have := hμ_prob i; inferInstance
  have hpi_eq : (fun i : Fin 2 ↦
      (volume : Measure UnitAddCircle).withDensity
        (fun yi ↦ ENNReal.ofReal (periodicGaussian1D (σ ^ 2 * dt)
          (yi - torusStepDet2D v dt τ x i)))) = μ := by
    ext i; fin_cases i <;> rfl
  have hmp_prod : (Measure.pi μ) =
      (((volume : Measure UnitAddCircle).withDensity d₀).prod
        ((volume : Measure UnitAddCircle).withDensity d₁)).map e.symm :=
    (measurePreserving_piFinTwo μ).symm.map_eq.symm
  rw [hpi]
  simp_rw [h1d]
  rw [hpi_eq, hmp_prod, prod_withDensity hd₀_meas hd₁_meas, e.symm.map_withDensity,
    ← Measure.volume_eq_prod,
    (MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle).symm.map_eq]
  refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [e, stepKernelDensity2D, d₀, d₁]
  exact (ENNReal.ofReal_mul (periodicGaussian1D_nonneg _ _)).symm

/-- Deterministic symplectic Euler step `torusStepDet2D` preserves Haar `volume` on
`UnitAddTorus (Fin 2)`. -/
theorem torusStepDet2D_measurePreserving (v : VelocityField 2) (dt : ℝ) (τ : UnitAddCircle) :
    MeasurePreserving (torusStepDet2D v dt τ)
      (volume : Measure (UnitAddTorus (Fin 2))) volume := by
  let τ' : UnitAddCircle := τ + ((dt / 2 : ℝ) : UnitAddCircle)
  let g₁ : UnitAddCircle → UnitAddCircle := fun x₁ ↦
    ((dt * v.val 0 (τ', ![0, x₁]) : ℝ) : UnitAddCircle)
  let g₂ : UnitAddCircle → UnitAddCircle := fun x₀ ↦
    ((dt * v.val 1 (τ', ![x₀, 0]) : ℝ) : UnitAddCircle)
  have hg₁_eq : ∀ x : UnitAddTorus (Fin 2),
      ((dt * v.val 0 (τ', x) : ℝ) : UnitAddCircle) = g₁ (x 1) := fun x ↦ by
    congr 1; congr 1
    exact v.indepCoord 0 τ' x ![0, x 1] fun j hj ↦ by fin_cases j <;> simp_all
  have hg₂_eq : ∀ z : UnitAddTorus (Fin 2),
      ((dt * v.val 1 (τ', z) : ℝ) : UnitAddCircle) = g₂ (z 0) := fun z ↦ by
    congr 1; congr 1
    exact v.indepCoord 1 τ' z ![z 0, 0] fun j hj ↦ by fin_cases j <;> simp_all
  let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
    MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
  let S₁ : UnitAddCircle × UnitAddCircle → UnitAddCircle × UnitAddCircle :=
    fun p ↦ (p.1 + g₁ p.2, p.2)
  let S₂ : UnitAddCircle × UnitAddCircle → UnitAddCircle × UnitAddCircle :=
    fun p ↦ (p.1, p.2 + g₂ p.1)
  have hS₁_meas : Measurable S₁ := by
    have hg₁ : Continuous g₁ := (AddCircle.continuous_mk' 1).comp (continuous_const.mul
      ((v.smooth 0).continuous.comp (continuous_const.prodMk (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_const; exact continuous_id]))))
    exact (continuous_fst.add (hg₁.comp continuous_snd)).prodMk continuous_snd |>.measurable
  have hS₂_meas : Measurable S₂ := by
    have hg₂ : Continuous g₂ := (AddCircle.continuous_mk' 1).comp (continuous_const.mul
      ((v.smooth 1).continuous.comp (continuous_const.prodMk (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_id; exact continuous_const]))))
    exact continuous_fst.prodMk (continuous_snd.add (hg₂.comp continuous_fst)) |>.measurable
  have hS₁_mp : MeasurePreserving S₁
      ((volume : Measure UnitAddCircle).prod volume) (volume.prod volume) := by
    refine ⟨hS₁_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hS₁_meas hA, Measure.prod_apply_symm (hS₁_meas hA),
      Measure.prod_apply_symm hA]
    refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hpre : (fun x ↦ (x, y)) ⁻¹' (S₁ ⁻¹' A) =
        (fun x ↦ x + g₁ y) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' A) := rfl
    change volume ((fun x ↦ (x, y)) ⁻¹' (S₁ ⁻¹' A)) = volume ((fun x ↦ (x, y)) ⁻¹' A)
    rw [hpre, measure_preimage_add_right]
  have hS₂_mp : MeasurePreserving S₂
      ((volume : Measure UnitAddCircle).prod volume) (volume.prod volume) := by
    refine ⟨hS₂_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hS₂_meas hA, Measure.prod_apply (hS₂_meas hA), Measure.prod_apply hA]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hpre : (fun y ↦ (x, y)) ⁻¹' (S₂ ⁻¹' A) =
        (fun y ↦ y + g₂ x) ⁻¹' ((fun y ↦ (x, y)) ⁻¹' A) := rfl
    change volume ((fun y ↦ (x, y)) ⁻¹' (S₂ ⁻¹' A)) = volume ((fun y ↦ (x, y)) ⁻¹' A)
    rw [hpre, measure_preimage_add_right]
  have hmp_e : MeasurePreserving e (volume : Measure (UnitAddTorus (Fin 2)))
      ((volume : Measure UnitAddCircle).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
  have hdecomp : torusStepDet2D v dt τ = e.symm ∘ S₂ ∘ S₁ ∘ e := by
    ext x i
    dsimp only [Function.comp_apply, e, S₁, S₂, MeasurableEquiv.piFinTwo_apply,
      MeasurableEquiv.piFinTwo_symm_apply]
    fin_cases i
    · change torusStepDet2D v dt τ x 0 = x 0 + g₁ (x 1)
      rw [torusStepDet2D_zero]
      exact congrArg (x 0 + ·) (hg₁_eq x)
    · change torusStepDet2D v dt τ x 1 = x 1 + g₂ (x 0 + g₁ (x 1))
      rw [torusStepDet2D_one, hg₂_eq]
      congr 1; congr 1
      change torusStepDet2D v dt τ x 0 = x 0 + g₁ (x 1)
      rw [torusStepDet2D_zero]
      exact congrArg (x 0 + ·) (hg₁_eq x)
  rw [hdecomp]
  exact ((hmp_e.symm.comp hS₂_mp).comp hS₁_mp).comp hmp_e

/-- Haar `volume` on `UnitAddTorus (Fin 2)` is invariant under `stepKernel2D`. -/
theorem stepKernel2D_invariant_volume (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) :
    (stepKernel2D v σ dt τ).Invariant (volume : Measure (UnitAddTorus (Fin 2))) := by
  ext E hE
  rw [Measure.bind_apply hE (stepKernel2D v σ dt τ).aemeasurable]
  let noise : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun ξ i ↦
    ((σ * Real.sqrt dt * ξ i : ℝ) : UnitAddCircle)
  have hnoise_meas : Measurable noise :=
    measurable_pi_iff.mpr fun i ↦ (AddCircle.measurable_mk').comp
      (measurable_const.mul (measurable_pi_apply i))
  have hmap : ∀ x : UnitAddTorus (Fin 2), stepKernel2D v σ dt τ x E =
      ∫⁻ ξ : Fin 2 → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusStepDet2D v dt τ x + noise ξ)
        ∂stdGaussian2D := fun x ↦ by
    have hm : Measurable (fun ξ : Fin 2 → ℝ ↦ torusStepDet2D v dt τ x + noise ξ) :=
      measurable_const.add hnoise_meas
    rw [stepKernel2D_apply, Measure.map_apply hm hE, ← lintegral_indicator_one (hE.preimage hm)]
    rfl
  simp_rw [hmap]
  have hjoint : Measurable (fun q : UnitAddTorus (Fin 2) × (Fin 2 → ℝ) ↦
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusStepDet2D v dt τ q.1 + noise q.2)) :=
    (Measurable.indicator measurable_const hE).comp
      (((measurable_torusStepDet2D v dt).comp (measurable_const.prodMk measurable_fst)).add
        (hnoise_meas.comp measurable_snd))
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have hinner : ∀ ξ : Fin 2 → ℝ,
      (∫⁻ x : UnitAddTorus (Fin 2),
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusStepDet2D v dt τ x + noise ξ) ∂volume) =
      volume E := fun ξ ↦ by
    have hmp_shift : MeasurePreserving (fun y : UnitAddTorus (Fin 2) ↦ y + noise ξ)
        (volume : Measure (UnitAddTorus (Fin 2))) volume :=
      measurePreserving_add_right volume (noise ξ)
    have hmp_full : MeasurePreserving (fun x : UnitAddTorus (Fin 2) ↦
        torusStepDet2D v dt τ x + noise ξ) (volume : Measure (UnitAddTorus (Fin 2))) volume :=
      hmp_shift.comp (torusStepDet2D_measurePreserving v dt τ)
    have hind : (fun x : UnitAddTorus (Fin 2) ↦
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusStepDet2D v dt τ x + noise ξ)) =
        ((fun x ↦ torusStepDet2D v dt τ x + noise ξ) ⁻¹' E).indicator (fun _ ↦ 1) := by
      ext x; by_cases hx : torusStepDet2D v dt τ x + noise ξ ∈ E <;> simp [hx]
    rw [hind, lintegral_indicator (hE.preimage hmp_full.measurable), setLIntegral_one,
      hmp_full.measure_preimage hE.nullMeasurableSet]
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-- Haar `volume` on `UnitAddTorus (Fin 2)` is invariant under `multiStepKernel2D`. -/
theorem multiStepKernel2D_invariant_volume (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle)
    (k : ℕ) :
    (multiStepKernel2D v σ dt τ k).Invariant (volume : Measure (UnitAddTorus (Fin 2))) := by
  induction k with
  | zero =>
    rw [multiStepKernel2D_zero]
    ext E hE
    rw [Measure.bind_apply hE Kernel.id.aemeasurable]
    simp [Kernel.id_apply, Measure.dirac_apply' _ hE, lintegral_indicator hE]
  | succ k ih =>
    rw [multiStepKernel2D_succ]
    exact (stepKernel2D_invariant_volume v σ dt _).comp ih

/-- Haar `volume` on `UnitAddTorus (Fin 2)` is invariant under `periodKernel2D`. -/
theorem periodKernel2D_invariant_volume (v : VelocityField 2) (σ : ℝ) (N : ℕ) (τ : UnitAddCircle) :
    (periodKernel2D v σ N τ).Invariant (volume : Measure (UnitAddTorus (Fin 2))) := by
  rw [periodKernel2D_def]
  exact multiStepKernel2D_invariant_volume v σ (1 / (N : ℝ)) τ N

end StepKernelDensity

/-! ### 2. Multi-Step and 1-Period Kernel Densities (`lem:kernel`, `thm:main-per`) -/

section MultiStepAndPeriodDensity

/-- Chapman–Kolmogorov transition density on `UnitAddTorus (Fin 2)` after `k` steps (`k ≥ 1`,
returning `0` at `k = 0`) starting at time `τ` with time step `dt`. -/
def multiStepKernelDensity2D (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) :
    ℕ → UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2) → ℝ
  | 0 => fun _ _ ↦ 0
  | 1 => stepKernelDensity2D v σ dt τ
  | k + 2 => fun x z ↦
      ∫ y : UnitAddTorus (Fin 2),
        multiStepKernelDensity2D v σ dt τ (k + 1) x y *
          stepKernelDensity2D v σ dt (τ + (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle)) y z

/-- Unfolding of `multiStepKernelDensity2D` at step `1`. -/
@[simp] theorem multiStepKernelDensity2D_one (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) :
    multiStepKernelDensity2D v σ dt τ 1 = stepKernelDensity2D v σ dt τ := by rfl

/-- Chapman–Kolmogorov recursion of `multiStepKernelDensity2D` for `k + 2` steps. -/
theorem multiStepKernelDensity2D_succ_succ (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle)
    (k : ℕ) (x z : UnitAddTorus (Fin 2)) :
    multiStepKernelDensity2D v σ dt τ (k + 2) x z =
      ∫ y : UnitAddTorus (Fin 2),
        multiStepKernelDensity2D v σ dt τ (k + 1) x y *
          stepKernelDensity2D v σ dt (τ + (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle)) y z :=
  by rfl

/-- Nonnegativity of `multiStepKernelDensity2D`. -/
@[simp] theorem multiStepKernelDensity2D_nonneg (v : VelocityField 2) (σ dt : ℝ)
    (τ : UnitAddCircle) (k : ℕ) (x y : UnitAddTorus (Fin 2)) :
    0 ≤ multiStepKernelDensity2D v σ dt τ k x y := by
  induction k generalizing x y with
  | zero => exact le_rfl
  | succ k ih =>
    cases k with
    | zero => exact stepKernelDensity2D_nonneg v σ dt τ x y
    | succ k =>
      rw [multiStepKernelDensity2D_succ_succ]
      exact integral_nonneg fun z ↦ mul_nonneg (ih x z) (stepKernelDensity2D_nonneg v σ dt _ z y)

/-- Joint continuity of `multiStepKernelDensity2D` in `(τ, x, y)` for `k + 1` steps (`k ≥ 0`). -/
theorem continuous_multiStepKernelDensity2D_succ (v : VelocityField 2) (σ dt : ℝ) (k : ℕ) :
    Continuous (fun q : UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
      multiStepKernelDensity2D v σ dt q.1 (k + 1) q.2.1 q.2.2) := by
  induction k with
  | zero => simpa only [zero_add, multiStepKernelDensity2D_one] using
      continuous_stepKernelDensity2D v σ dt
  | succ k ih =>
    simp_rw [multiStepKernelDensity2D_succ_succ]
    let F : (UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2)) →
        UnitAddTorus (Fin 2) → ℝ := fun q y ↦
      multiStepKernelDensity2D v σ dt q.1 (k + 1) q.2.1 y *
        stepKernelDensity2D v σ dt (q.1 + (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle)) y q.2.2
    have hF_cont : Continuous F.uncurry := by
      have hleft :
          Continuous (fun p : (UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2)) ×
              UnitAddTorus (Fin 2) ↦
            multiStepKernelDensity2D v σ dt p.1.1 (k + 1) p.1.2.1 p.2) :=
        ih.comp (continuous_fst.comp continuous_fst |>.prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
      have hright :
          Continuous (fun p : (UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2)) ×
              UnitAddTorus (Fin 2) ↦
            stepKernelDensity2D v σ dt
              (p.1.1 + (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle)) p.2 p.1.2.2) :=
        (continuous_stepKernelDensity2D v σ dt).comp
          ((((continuous_fst.comp continuous_fst).add continuous_const).prodMk
            (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
      exact hleft.mul hright
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
    refine continuous_of_dominated (F := F) (bound := fun _ ↦ M)
      (fun q ↦
        (hF_cont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable)
      (fun q ↦ Eventually.of_forall fun y ↦ hM (q, y) (mem_univ _))
      (integrable_const M)
      (Eventually.of_forall fun y ↦
        hF_cont.comp (continuous_id.prodMk continuous_const))

/-- Radon–Nikodym representation of `multiStepKernel2D` for `k + 1` steps (`k ≥ 0`). -/
theorem multiStepKernel2D_succ_eq_withDensity (v : VelocityField 2) {σ dt : ℝ} (hσ : σ ≠ 0)
    (hdt : 0 < dt) (τ : UnitAddCircle) (k : ℕ) (x : UnitAddTorus (Fin 2)) :
    multiStepKernel2D v σ dt τ (k + 1) x =
      (volume : Measure (UnitAddTorus (Fin 2))).withDensity
        (fun z ↦ ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x z)) := by
  induction k generalizing x with
  | zero =>
    rw [zero_add, multiStepKernel2D_succ, multiStepKernel2D_zero, Kernel.comp_id,
      Nat.cast_zero, zero_mul, AddCircle.coe_zero, add_zero, multiStepKernelDensity2D_one]
    exact stepKernel2D_eq_withDensity v hσ hdt τ x
  | succ k ih =>
    ext E hE
    rw [multiStepKernel2D_succ, Kernel.comp_apply' _ _ _ hE, withDensity_apply _ hE]
    set τk : UnitAddCircle := τ + (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle)
    have h1 : ∀ y : UnitAddTorus (Fin 2), stepKernel2D v σ dt τk y E =
        ∫⁻ z in E, ENNReal.ofReal (stepKernelDensity2D v σ dt τk y z) ∂volume := fun y ↦ by
      rw [stepKernel2D_eq_withDensity v hσ hdt τk y, withDensity_apply _ hE]
    simp_rw [h1]
    rw [ih x]
    have hcont1 : Continuous (fun q : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
        stepKernelDensity2D v σ dt τk q.1 q.2) :=
      (continuous_stepKernelDensity2D v σ dt).comp (continuous_const.prodMk continuous_id)
    have hmeas1 : Measurable (fun q : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
        ENNReal.ofReal (stepKernelDensity2D v σ dt τk q.1 q.2)) :=
      hcont1.measurable.ennreal_ofReal
    have hmeas_g : Measurable (fun y : UnitAddTorus (Fin 2) ↦
        ∫⁻ z in E, ENNReal.ofReal (stepKernelDensity2D v σ dt τk y z) ∂volume) := by
      have hjoint : Measurable (fun q : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
          E.indicator (fun z ↦ ENNReal.ofReal (stepKernelDensity2D v σ dt τk q.1 z)) q.2) := by
        have heq : (fun q : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
            E.indicator (fun z ↦ ENNReal.ofReal (stepKernelDensity2D v σ dt τk q.1 z)) q.2) =
            (Prod.snd ⁻¹' E).indicator
              (fun q ↦ ENNReal.ofReal (stepKernelDensity2D v σ dt τk q.1 q.2)) := by
          ext q; by_cases hq : q.2 ∈ E <;> simp [hq]
        rw [heq]
        exact Measurable.indicator hmeas1 (hE.preimage measurable_snd)
      simp_rw [← lintegral_indicator hE]
      exact hjoint.lintegral_prod_right'
    have hmeas_f : Measurable (fun y : UnitAddTorus (Fin 2) ↦
        ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x y)) :=
      ((continuous_multiStepKernelDensity2D_succ v σ dt k).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul volume hmeas_f hmeas_g]
    have hmul_int : (∫⁻ y : UnitAddTorus (Fin 2),
        (ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x y) *
          ∫⁻ z in E, ENNReal.ofReal (stepKernelDensity2D v σ dt τk y z) ∂volume) ∂volume) =
        ∫⁻ y : UnitAddTorus (Fin 2), ∫⁻ z : UnitAddTorus (Fin 2),
          E.indicator (fun z ↦
            ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x y *
              stepKernelDensity2D v σ dt τk y z)) z ∂volume ∂volume := by
      refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have hmeas_ind : Measurable (fun z : UnitAddTorus (Fin 2) ↦
          E.indicator (fun z ↦ ENNReal.ofReal (stepKernelDensity2D v σ dt τk y z)) z) :=
        Measurable.indicator
          (hmeas1.comp (measurable_const.prodMk measurable_id)) hE
      have hind_eq : (fun z : UnitAddTorus (Fin 2) ↦
          ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x y) *
            E.indicator (fun z ↦ ENNReal.ofReal (stepKernelDensity2D v σ dt τk y z)) z) =
          fun z ↦ E.indicator (fun z ↦
            ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x y *
              stepKernelDensity2D v σ dt τk y z)) z := by
        ext z
        by_cases hz : z ∈ E
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
            ENNReal.ofReal_mul (multiStepKernelDensity2D_nonneg _ _ _ _ _ _ _)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
      dsimp only
      rw [← lintegral_indicator hE, ← lintegral_const_mul _ hmeas_ind]
      simp_rw [hind_eq]
    have hjoint_swap : AEMeasurable (fun q : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
        E.indicator (fun z ↦ ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x q.1 *
          stepKernelDensity2D v σ dt τk q.1 z)) q.2) (volume.prod volume) := by
      have hm_prod : Measurable (fun q : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
          ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x q.1 *
            stepKernelDensity2D v σ dt τk q.1 q.2)) :=
        (((continuous_multiStepKernelDensity2D_succ v σ dt k).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_fst))).mul
          hcont1).measurable.ennreal_ofReal
      have heq : (fun q : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
          E.indicator (fun z ↦ ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x q.1 *
            stepKernelDensity2D v σ dt τk q.1 z)) q.2) =
          (Prod.snd ⁻¹' E).indicator
            (fun q ↦ ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x q.1 *
              stepKernelDensity2D v σ dt τk q.1 q.2)) := by
        ext q; by_cases hq : q.2 ∈ E <;> simp [hq]
      rw [heq]
      exact (Measurable.indicator hm_prod (hE.preimage measurable_snd)).aemeasurable
    dsimp only [Pi.mul_apply]
    rw [hmul_int, lintegral_lintegral_swap hjoint_swap]
    have hinner : ∀ z : UnitAddTorus (Fin 2),
        (∫⁻ y : UnitAddTorus (Fin 2), E.indicator (fun z' ↦
          ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x y *
            stepKernelDensity2D v σ dt τk y z')) z ∂volume) =
        E.indicator (fun z' ↦
          ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 2) x z')) z := fun z ↦ by
      by_cases hz : z ∈ E
      · simp only [Set.indicator_of_mem hz]
        have hcont_y : Continuous (fun y : UnitAddTorus (Fin 2) ↦
            multiStepKernelDensity2D v σ dt τ (k + 1) x y *
              stepKernelDensity2D v σ dt τk y z) :=
          ((continuous_multiStepKernelDensity2D_succ v σ dt k).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
            (hcont1.comp (continuous_id.prodMk continuous_const))
        have hint_y : Integrable (fun y : UnitAddTorus (Fin 2) ↦
            multiStepKernelDensity2D v σ dt τ (k + 1) x y *
              stepKernelDensity2D v σ dt τk y z) volume :=
          hcont_y.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hnn_y : ∀ y, 0 ≤ multiStepKernelDensity2D v σ dt τ (k + 1) x y *
            stepKernelDensity2D v σ dt τk y z := fun y ↦
          mul_nonneg (multiStepKernelDensity2D_nonneg _ _ _ _ _ _ _)
            (stepKernelDensity2D_nonneg _ _ _ _ _ _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ hnn_y),
          multiStepKernelDensity2D_succ_succ]
      · simp [hz]
    simp_rw [hinner]
    exact lintegral_indicator hE _

/-- Total integral of `multiStepKernelDensity2D` for `k + 1` steps is `1`. -/
theorem integral_multiStepKernelDensity2D_succ (v : VelocityField 2) {σ dt : ℝ} (hσ : σ ≠ 0)
    (hdt : 0 < dt) (τ : UnitAddCircle) (k : ℕ) (x : UnitAddTorus (Fin 2)) :
    ∫ y : UnitAddTorus (Fin 2), multiStepKernelDensity2D v σ dt τ (k + 1) x y = 1 := by
  have huniv : multiStepKernel2D v σ dt τ (k + 1) x Set.univ = 1 :=
    (inferInstance : IsProbabilityMeasure (multiStepKernel2D v σ dt τ (k + 1) x)).measure_univ
  have hcont : Continuous (fun y : UnitAddTorus (Fin 2) ↦
      multiStepKernelDensity2D v σ dt τ (k + 1) x y) :=
    (continuous_multiStepKernelDensity2D_succ v σ dt k).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hint : Integrable (fun y : UnitAddTorus (Fin 2) ↦
      multiStepKernelDensity2D v σ dt τ (k + 1) x y) volume :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlin :
      ∫⁻ y : UnitAddTorus (Fin 2),
          ENNReal.ofReal (multiStepKernelDensity2D v σ dt τ (k + 1) x y) ∂volume =
        ENNReal.ofReal (∫ y : UnitAddTorus (Fin 2),
          multiStepKernelDensity2D v σ dt τ (k + 1) x y) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ multiStepKernelDensity2D_nonneg _ _ _ _ _ _ _)).symm
  rw [multiStepKernel2D_succ_eq_withDensity v hσ hdt τ k x, withDensity_apply' _ Set.univ,
    setLIntegral_univ, hlin] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

/-- Uniform-in-`(τ, k)` positive lower bound on `multiStepKernelDensity2D` for `k + 1` steps. -/
theorem multiStepKernelDensity2D_succ_ge (v : VelocityField 2) {σ dt : ℝ} (hσ : σ ≠ 0)
    (hdt : 0 < dt) (τ : UnitAddCircle) (k : ℕ) (x z : UnitAddTorus (Fin 2)) :
    (2 * π * (σ ^ 2 * dt))⁻¹ * Real.exp (- 1 / (σ ^ 2 * dt)) ≤
      multiStepKernelDensity2D v σ dt τ (k + 1) x z := by
  let δ : ℝ := (2 * π * (σ ^ 2 * dt))⁻¹ * Real.exp (- 1 / (σ ^ 2 * dt))
  cases k with
  | zero => exact stepKernelDensity2D_ge v hσ hdt τ x z
  | succ k =>
    rw [multiStepKernelDensity2D_succ_succ]
    let τk : UnitAddCircle := τ + (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle)
    have hcont_k : Continuous (fun y : UnitAddTorus (Fin 2) ↦
        multiStepKernelDensity2D v σ dt τ (k + 1) x y) :=
      (continuous_multiStepKernelDensity2D_succ v σ dt k).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hint_left : Integrable (fun y : UnitAddTorus (Fin 2) ↦
        multiStepKernelDensity2D v σ dt τ (k + 1) x y * δ) volume :=
      (hcont_k.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const δ
    have hcont_r : Continuous (fun y : UnitAddTorus (Fin 2) ↦
        multiStepKernelDensity2D v σ dt τ (k + 1) x y *
          stepKernelDensity2D v σ dt τk y z) :=
      hcont_k.mul ((continuous_stepKernelDensity2D v σ dt).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have hint_right : Integrable (fun y : UnitAddTorus (Fin 2) ↦
        multiStepKernelDensity2D v σ dt τ (k + 1) x y *
          stepKernelDensity2D v σ dt τk y z) volume :=
      hcont_r.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hmono :
        ∫ y : UnitAddTorus (Fin 2), multiStepKernelDensity2D v σ dt τ (k + 1) x y * δ ≤
          ∫ y : UnitAddTorus (Fin 2),
            multiStepKernelDensity2D v σ dt τ (k + 1) x y *
              stepKernelDensity2D v σ dt τk y z :=
      integral_mono hint_left hint_right fun y ↦
        mul_le_mul_of_nonneg_left (stepKernelDensity2D_ge v hσ hdt τk y z)
          (multiStepKernelDensity2D_nonneg _ _ _ _ _ _ _)
    calc δ = 1 * δ := (one_mul δ).symm
      _ = (∫ y : UnitAddTorus (Fin 2), multiStepKernelDensity2D v σ dt τ (k + 1) x y) * δ := by
          rw [integral_multiStepKernelDensity2D_succ v hσ hdt τ k x]
      _ = ∫ y : UnitAddTorus (Fin 2), multiStepKernelDensity2D v σ dt τ (k + 1) x y * δ :=
          (integral_mul_const δ _).symm
      _ ≤ ∫ y : UnitAddTorus (Fin 2),
            multiStepKernelDensity2D v σ dt τ (k + 1) x y *
              stepKernelDensity2D v σ dt τk y z := hmono

/-- One-period transition kernel density $\tilde{\mathbf{K}}_{\tau, \tau+1}(x, y)$ on
`UnitAddTorus (Fin 2)` for $\Delta t = 1/N$. -/
def periodKernelDensity2D (v : VelocityField 2) (σ : ℝ) (N : ℕ) (τ : UnitAddCircle)
    (x y : UnitAddTorus (Fin 2)) : ℝ :=
  multiStepKernelDensity2D v σ (1 / (N : ℝ)) τ N x y

/-- Definitional unfolding of `periodKernelDensity2D`. -/
theorem periodKernelDensity2D_def (v : VelocityField 2) (σ : ℝ) (N : ℕ) (τ : UnitAddCircle) :
    periodKernelDensity2D v σ N τ = multiStepKernelDensity2D v σ (1 / (N : ℝ)) τ N := by rfl

/-- Nonnegativity of `periodKernelDensity2D`. -/
@[simp] theorem periodKernelDensity2D_nonneg (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    (τ : UnitAddCircle) (x y : UnitAddTorus (Fin 2)) :
    0 ≤ periodKernelDensity2D v σ N τ x y :=
  multiStepKernelDensity2D_nonneg v σ (1 / (N : ℝ)) τ N x y

/-- Joint continuity of `periodKernelDensity2D` in `(τ, x, y)` for `0 < N`. -/
theorem continuous_periodKernelDensity2D (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    Continuous (fun q : UnitAddCircle × UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
      periodKernelDensity2D v σ N q.1 q.2.1 q.2.2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simpa only [periodKernelDensity2D, Nat.succ_eq_add_one] using
    continuous_multiStepKernelDensity2D_succ v σ (1 / ((m + 1 : ℕ) : ℝ)) m

/-- Exact Radon–Nikodym density representation of `periodKernel2D` with respect to Haar `volume`
for `σ ≠ 0` and `0 < N`. -/
theorem periodKernel2D_eq_withDensity (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ}
    (hN : 0 < N) (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    periodKernel2D v σ N τ x =
      (volume : Measure (UnitAddTorus (Fin 2))).withDensity
        (fun y ↦ ENNReal.ofReal (periodKernelDensity2D v σ N τ x y)) := by
  rw [periodKernel2D_def, periodKernelDensity2D_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hdt : (0 : ℝ) < 1 / ((m.succ : ℕ) : ℝ) := by
    rw [Nat.cast_succ]
    positivity
  exact multiStepKernel2D_succ_eq_withDensity v hσ hdt τ m x

/-- Uniform-in-`τ` strictly positive lower bound on `periodKernelDensity2D` for `σ ≠ 0` and
`0 < N`. -/
theorem periodKernelDensity2D_ge (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    (τ : UnitAddCircle) (x y : UnitAddTorus (Fin 2)) :
    (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (- (N : ℝ) / σ ^ 2) ≤
      periodKernelDensity2D v σ N τ x y := by
  rw [periodKernelDensity2D_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hN0 : ((m.succ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hdt : (0 : ℝ) < 1 / ((m.succ : ℕ) : ℝ) := div_pos one_pos (by positivity)
  have hge := multiStepKernelDensity2D_succ_ge v hσ hdt τ m x y
  have h2 : -1 / (σ ^ 2 * (1 / ((m.succ : ℕ) : ℝ))) = -((m.succ : ℕ) : ℝ) / σ ^ 2 := by
    field_simp [hσ, hN0]
  have h1 : σ ^ 2 * (1 / ((m.succ : ℕ) : ℝ)) = σ ^ 2 / ((m.succ : ℕ) : ℝ) := by ring
  rw [h2, h1] at hge
  exact hge

/-- For any positive variance parameter `u > 0`, `(2 * π * u)⁻¹ * Real.exp (-1 / u) < 1`, ensuring
Doeblin's condition `δ * volume(U₀) < 1` holds automatically without smallness assumptions on
`Δt`. -/
theorem periodKernelDensity2D_lower_lt_one {u : ℝ} (hu : 0 < u) :
    (2 * π * u)⁻¹ * Real.exp (-1 / u) < 1 := by
  have hexp_gt : u⁻¹ < Real.exp u⁻¹ := by
    have h := Real.add_one_le_exp u⁻¹
    linarith
  have hexp_neg_lt : Real.exp (-1 / u) < u := by
    have heq : -1 / u = -(u⁻¹) := by ring
    rw [heq, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hu]
    exact hexp_gt
  have hmul : (2 * π * u)⁻¹ * Real.exp (-1 / u) < (2 * π * u)⁻¹ * u :=
    mul_lt_mul_of_pos_left hexp_neg_lt (inv_pos.mpr (by positivity))
  have hpi : (2 * π * u)⁻¹ * u = (2 * π)⁻¹ := by
    field_simp [hu.ne']
  have hpi1 : (2 * π)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    nlinarith [Real.two_le_pi]
  exact hmul.trans (hpi.symm ▸ hpi1)

end MultiStepAndPeriodDensity

end Papers.arxiv_2106_00953
