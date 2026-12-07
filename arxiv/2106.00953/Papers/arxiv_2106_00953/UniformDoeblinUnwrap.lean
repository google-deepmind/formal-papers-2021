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

public import Papers.arxiv_2106_00953.UniformDoeblinBridge

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Torus-Unwrapped Lifted Transition Density for `periodKernelDensity2D`

Unwraps the periodic multi-step transition kernel density `periodKernelDensity2D v σ (m + 1)` on
`UnitAddTorus (Fin 2)` to an `(m + 1)`-step Gaussian bridge path integral over `Fin m → Fin 2 → ℝ`
in $\mathbb{R}^2$, bounding `periodKernelDensity2D` below by retaining the `k = 0` sheet of the
periodic Gaussian sum at every step.

## Main declarations

* `Papers.«arxiv-2106.00953».liftStepKernelDensity2D`,
  `Papers.«arxiv-2106.00953».liftStepKernelDensity2D_def`,
  `Papers.«arxiv-2106.00953».liftStepKernelDensity2D_nonneg`,
  `Papers.«arxiv-2106.00953».measurable_liftStepKernelDensity2D`
* `Papers.«arxiv-2106.00953».liftStepKernelDensity2D_le_stepKernelDensity2D`
* `Papers.«arxiv-2106.00953».periodKernelDensity2D_ge_lift`

## Source correspondence

Supporting discrete probabilistic machinery for Section 4.3 (`thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section LiftedUnwrap

/-- Lifted 1-step Gaussian transition density on $\mathbb{R}^2$ associated with `liftStepDet2D`
and coordinate variance `σ ^ 2 * dt`. -/
def liftStepKernelDensity2D (v : VelocityField 2) (σ dt τ : ℝ) (x y : Fin 2 → ℝ) : ℝ :=
  let var : ℝ≥0 := (σ ^ 2 * dt).toNNReal
  let d := liftStepDet2D v dt τ x
  gaussianPDFReal 0 var (y 0 - d 0) * gaussianPDFReal 0 var (y 1 - d 1)

theorem liftStepKernelDensity2D_def (v : VelocityField 2) (σ dt τ : ℝ) (x y : Fin 2 → ℝ) :
    liftStepKernelDensity2D v σ dt τ x y =
      gaussianPDFReal 0 (σ ^ 2 * dt).toNNReal (y 0 - liftStepDet2D v dt τ x 0) *
        gaussianPDFReal 0 (σ ^ 2 * dt).toNNReal (y 1 - liftStepDet2D v dt τ x 1) :=
  by rfl

@[simp] theorem liftStepKernelDensity2D_nonneg (v : VelocityField 2) (σ dt τ : ℝ)
    (x y : Fin 2 → ℝ) : 0 ≤ liftStepKernelDensity2D v σ dt τ x y := by
  rw [liftStepKernelDensity2D_def v]
  exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

@[fun_prop] theorem measurable_liftStepKernelDensity2D (v : VelocityField 2) (σ dt τ : ℝ) :
    Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      liftStepKernelDensity2D v σ dt τ q.1 q.2) := by
  have hx0 : Continuous (fun x : Fin 2 → ℝ ↦ liftStepDet2D v dt τ x 0) := by
    simp_rw [liftStepDet2D_zero]
    exact (continuous_apply 0).add (continuous_const.mul ((v.smooth 0).continuous.comp
      (continuous_spaceTimeLift.comp (continuous_const.prodMk continuous_id))))
  have hmid : Continuous (fun x : Fin 2 → ℝ ↦ ![liftStepDet2D v dt τ x 0, x 1]) := by
    rw [continuous_pi_iff]
    intro j
    fin_cases j
    · dsimp; exact hx0
    · dsimp; exact continuous_apply 1
  have hx1 : Continuous (fun x : Fin 2 → ℝ ↦ liftStepDet2D v dt τ x 1) := by
    simp_rw [liftStepDet2D_one, ← liftStepDet2D_zero]
    exact (continuous_apply 1).add (continuous_const.mul ((v.smooth 1).continuous.comp
      (continuous_spaceTimeLift.comp (continuous_const.prodMk hmid))))
  have hc_x : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ liftStepDet2D v dt τ q.1) :=
    (continuous_pi fun i ↦ by fin_cases i <;> [exact hx0; exact hx1]).comp continuous_fst
  simp_rw [liftStepKernelDensity2D_def]
  have hm0 : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      gaussianPDFReal 0 (σ ^ 2 * dt).toNNReal (q.2 0 - liftStepDet2D v dt τ q.1 0)) := by
    have hm_sub : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        q.2 0 - liftStepDet2D v dt τ q.1 0) :=
      (((continuous_apply 0).comp continuous_snd).sub ((continuous_apply 0).comp hc_x)).measurable
    exact (measurable_gaussianPDFReal 0 (σ ^ 2 * dt).toNNReal).comp hm_sub
  have hm1 : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      gaussianPDFReal 0 (σ ^ 2 * dt).toNNReal (q.2 1 - liftStepDet2D v dt τ q.1 1)) := by
    have hm_sub : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        q.2 1 - liftStepDet2D v dt τ q.1 1) :=
      (((continuous_apply 1).comp continuous_snd).sub ((continuous_apply 1).comp hc_x)).measurable
    exact (measurable_gaussianPDFReal 0 (σ ^ 2 * dt).toNNReal).comp hm_sub
  exact hm0.mul hm1

/-- Pointwise comparison `liftStepKernelDensity2D ≤ stepKernelDensity2D`: the `k = 0` term of the
periodic Gaussian sum is a lower bound for the full wrapped density. -/
theorem liftStepKernelDensity2D_le_stepKernelDensity2D (v : VelocityField 2) {σ dt : ℝ}
    (hσ : σ ≠ 0) (hdt : 0 < dt) (τ : ℝ) (x y : Fin 2 → ℝ) :
    liftStepKernelDensity2D v σ dt τ x y ≤
      stepKernelDensity2D v σ dt (τ : UnitAddCircle)
        (fun c ↦ (x c : UnitAddCircle)) (fun c ↦ (y c : UnitAddCircle)) := by
  have hv : 0 < σ ^ 2 * dt := mul_pos (sq_pos_of_ne_zero hσ) hdt
  have hvar : (σ ^ 2 * dt).toNNReal = ⟨σ ^ 2 * dt, hv.le⟩ := Real.toNNReal_of_nonneg hv.le
  rw [liftStepKernelDensity2D_def, stepKernelDensity2D_def, hvar]
  have hle : ∀ c : Fin 2,
      gaussianPDFReal 0 ⟨σ ^ 2 * dt, hv.le⟩ (y c - liftStepDet2D v dt τ x c) ≤
        periodicGaussian1D (σ ^ 2 * dt)
          ((y c : UnitAddCircle) - torusStepDet2D v dt (τ : UnitAddCircle)
            (fun i ↦ (x i : UnitAddCircle)) c) := fun c ↦ by
    rw [torusStepDet2D_coe, ← QuotientAddGroup.mk_sub, periodicGaussian1D_coe hv]
    have h0 : gaussianPDFReal 0 ⟨σ ^ 2 * dt, hv.le⟩ (y c - liftStepDet2D v dt τ x c) =
        gaussianPDFReal 0 ⟨σ ^ 2 * dt, hv.le⟩ (y c - liftStepDet2D v dt τ x c + ((0 : ℤ) : ℝ)) := by
      simp
    rw [h0]
    exact (summable_gaussianPDFReal_int_shift hv _).le_tsum 0 fun k _ ↦
      gaussianPDFReal_nonneg _ _ _
  exact mul_le_mul (hle 0) (hle 1) (gaussianPDFReal_nonneg _ _ _) (periodicGaussian1D_nonneg _ _)

private theorem lintegral_stdGaussian2D_affine_eq (a : Fin 2 → ℝ) {s : ℝ} (hs : s ≠ 0)
    {Ψ : (Fin 2 → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    (∫⁻ ξ : Fin 2 → ℝ, Ψ (fun c ↦ a c + s * ξ c) ∂stdGaussian2D) =
      ∫⁻ y : Fin 2 → ℝ, Ψ y *
        (ENNReal.ofReal (gaussianPDFReal 0 ⟨s ^ 2, sq_nonneg s⟩ (y 0 - a 0)) *
         ENNReal.ofReal (gaussianPDFReal 0 ⟨s ^ 2, sq_nonneg s⟩ (y 1 - a 1))) ∂volume := by
  set v₀ : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have h0' : (v₀ : ℝ) = 0 := congrArg ((↑) : ℝ≥0 → ℝ) h0
    exact hs (sq_eq_zero_iff.mp h0')
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ c ↦ a c + s * ξ c
  have hf_meas : Measurable f := by
    refine measurable_pi_iff.mpr fun c ↦ ?_
    exact measurable_const.add (measurable_const.mul (measurable_pi_apply c))
  let g : Fin 2 → ℝ → ℝ := fun c r ↦ a c + s * r
  have hmap_pi : stdGaussian2D.map f = Measure.pi fun c : Fin 2 ↦ (gaussianReal 0 1).map (g c) := by
    rw [stdGaussian2D_def]
    have _ : ∀ c, SigmaFinite ((gaussianReal 0 1).map (g c)) := fun _ ↦ inferInstance
    exact Measure.pi_map_pi fun c ↦
      (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
  have hg_law : ∀ c : Fin 2, (gaussianReal 0 1).map (g c) =
      (volume : Measure ℝ).withDensity
        (fun r ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - a c))) := fun c ↦ by
    have hlin : (gaussianReal 0 1).map (g c) = gaussianReal (a c) v₀ := by
      have hg_comp : g c = (fun x ↦ a c + x) ∘ (fun r ↦ s * r) := rfl
      rw [hg_comp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
      rfl
    rw [hlin, gaussianReal_of_var_ne_zero (a c) hv₀]
    refine withDensity_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp [gaussianPDF_def, gaussianPDFReal]
  let d₀ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - a 0))
  let d₁ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - a 1))
  have hd₀_meas : Measurable d₀ :=
    (measurable_gaussianPDFReal 0 v₀).comp (measurable_id.sub measurable_const) |>.ennreal_ofReal
  have hd₁_meas : Measurable d₁ :=
    (measurable_gaussianPDFReal 0 v₀).comp (measurable_id.sub measurable_const) |>.ennreal_ofReal
  let μ : Fin 2 → Measure ℝ
    | 0 => (volume : Measure ℝ).withDensity d₀
    | 1 => (volume : Measure ℝ).withDensity d₁
  have hμ_prob : ∀ c, IsProbabilityMeasure (μ c) := fun c ↦ by
    fin_cases c
    · dsimp only [μ]; rw [← hg_law 0]; infer_instance
    · dsimp only [μ]; rw [← hg_law 1]; infer_instance
  have _ : ∀ c, SigmaFinite (μ c) := fun c ↦ have := hμ_prob c; inferInstance
  have hpi_eq : (fun c : Fin 2 ↦ (volume : Measure ℝ).withDensity
      (fun r ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - a c)))) = μ := by
    ext c; fin_cases c <;> rfl
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hmp_prod : (Measure.pi μ) =
      (((volume : Measure ℝ).withDensity d₀).prod
        ((volume : Measure ℝ).withDensity d₁)).map e.symm :=
    (measurePreserving_piFinTwo μ).symm.map_eq.symm
  have hmap_vol : stdGaussian2D.map f =
      (volume : Measure (Fin 2 → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ (y 0 - a 0)) *
          ENNReal.ofReal (gaussianPDFReal 0 v₀ (y 1 - a 1))) := by
    rw [hmap_pi]
    simp_rw [hg_law]
    rw [hpi_eq, hmp_prod, prod_withDensity hd₀_meas hd₁_meas, e.symm.map_withDensity,
      ← Measure.volume_eq_prod, (volume_preserving_finTwoArrow ℝ).symm.map_eq]
    rfl
  have hd_meas : Measurable (fun y : Fin 2 → ℝ ↦
      ENNReal.ofReal (gaussianPDFReal 0 v₀ (y 0 - a 0)) *
        ENNReal.ofReal (gaussianPDFReal 0 v₀ (y 1 - a 1))) :=
    (hd₀_meas.comp (measurable_pi_apply 0)).mul (hd₁_meas.comp (measurable_pi_apply 1))
  rw [← lintegral_map hΨ hf_meas, hmap_vol,
    lintegral_withDensity_eq_lintegral_mul volume hd_meas hΨ]
  refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [v₀, Pi.mul_apply]
  ring

private theorem lintegral_stepKernel2D_eq_lift (v : VelocityField 2) {σ dt : ℝ} (hσ : σ ≠ 0)
    (hdt : 0 < dt) (τ : ℝ) (x : Fin 2 → ℝ) {Φ : UnitAddTorus (Fin 2) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    (∫⁻ y : UnitAddTorus (Fin 2), Φ y ∂stepKernel2D v σ dt (τ : UnitAddCircle)
        (fun c ↦ (x c : UnitAddCircle))) =
      ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (liftStepKernelDensity2D v σ dt τ x y) *
        Φ (fun c ↦ (y c : UnitAddCircle)) ∂volume := by
  have hs : σ * Real.sqrt dt ≠ 0 := mul_ne_zero hσ (Real.sqrt_pos.mpr hdt).ne'
  have hmap : ∀ ξ : Fin 2 → ℝ,
      torusStepDet2D v dt (τ : UnitAddCircle) (fun c ↦ (x c : UnitAddCircle)) +
        (fun c ↦ ((σ * Real.sqrt dt * ξ c : ℝ) : UnitAddCircle)) =
      fun c ↦ ((liftStepDet2D v dt τ x c + σ * Real.sqrt dt * ξ c : ℝ) : UnitAddCircle) :=
    fun ξ ↦ by
      ext c
      rw [Pi.add_apply, torusStepDet2D_coe, QuotientAddGroup.mk_add]
  have hcoe_meas : Measurable (fun y : Fin 2 → ℝ ↦ (fun c ↦ (y c : UnitAddCircle))) :=
    measurable_pi_iff.mpr fun c ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply c)
  have hΨ_meas : Measurable (fun y : Fin 2 → ℝ ↦ Φ (fun c ↦ (y c : UnitAddCircle))) :=
    hΦ.comp hcoe_meas
  rw [stepKernel2D_apply, lintegral_map hΦ (by fun_prop)]
  simp_rw [hmap]
  rw [lintegral_stdGaussian2D_affine_eq (liftStepDet2D v dt τ x) hs hΨ_meas]
  have hv : 0 < σ ^ 2 * dt := mul_pos (sq_pos_of_ne_zero hσ) hdt
  have hvar : (σ ^ 2 * dt).toNNReal = ⟨σ ^ 2 * dt, hv.le⟩ := Real.toNNReal_of_nonneg hv.le
  have hsq : (σ * Real.sqrt dt) ^ 2 = σ ^ 2 * dt := by rw [mul_pow, Real.sq_sqrt hdt.le]
  have hnn : (⟨(σ * Real.sqrt dt) ^ 2, sq_nonneg _⟩ : ℝ≥0) = (σ ^ 2 * dt).toNNReal := by
    rw [hvar]; exact NNReal.coe_injective hsq
  refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [liftStepKernelDensity2D_def, hnn,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  ring

private def liftPrevPt {m : ℕ} (x₀ : Fin 2 → ℝ) (ξ : Fin m → Fin 2 → ℝ) (j : Fin m) : Fin 2 → ℝ :=
  if h : j.1 = 0 then x₀ else ξ ⟨j.1 - 1, by omega⟩

private def liftLastPt : {m : ℕ} → (Fin 2 → ℝ) → (Fin m → Fin 2 → ℝ) → (Fin 2 → ℝ)
  | 0, x₀, _ => x₀
  | n + 1, _, ξ => ξ ⟨n, Nat.lt_succ_self n⟩

@[fun_prop] private theorem measurable_liftPrevPt {m : ℕ} (x₀ : Fin 2 → ℝ) (j : Fin m) :
    Measurable (fun ξ : Fin m → Fin 2 → ℝ ↦ liftPrevPt x₀ ξ j) := by
  dsimp only [liftPrevPt]
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _

@[fun_prop] private theorem measurable_liftLastPt :
    ∀ {m : ℕ} (x₀ : Fin 2 → ℝ), Measurable (fun ξ : Fin m → Fin 2 → ℝ ↦ liftLastPt x₀ ξ)
  | 0, _ => measurable_const
  | _ + 1, _ => measurable_pi_apply _

private theorem lintegral_multiStepKernel2D_eq_lift (v : VelocityField 2) {σ dt : ℝ} (hσ : σ ≠ 0)
    (hdt : 0 < dt) (τ₀ : ℝ) (x₀ : Fin 2 → ℝ) :
    ∀ (m : ℕ) {Φ : UnitAddTorus (Fin 2) → ℝ≥0∞}, Measurable Φ →
    (∫⁻ z : UnitAddTorus (Fin 2), Φ z ∂multiStepKernel2D v σ dt (τ₀ : UnitAddCircle) m
        (fun c ↦ (x₀ c : UnitAddCircle))) =
      ∫⁻ ξ : Fin m → Fin 2 → ℝ,
        (∏ j : Fin m, ENNReal.ofReal
          (liftStepKernelDensity2D v σ dt (τ₀ + (j.1 : ℝ) * dt)
            (liftPrevPt x₀ ξ j) (ξ j))) *
          Φ (fun c ↦ (liftLastPt x₀ ξ c : UnitAddCircle)) ∂volume
  | 0, Φ, hΦ => by
    rw [multiStepKernel2D_zero, Kernel.id_apply, lintegral_dirac' _ hΦ]
    have huniq : (volume : Measure (Fin 0 → Fin 2 → ℝ)) Set.univ = 1 := by
      rw [Measure.volume_pi_eq_dirac isEmptyElim, measure_univ]
    simp [liftLastPt, huniq]
  | m + 1, Φ, hΦ => by
    rw [multiStepKernel2D_succ, Kernel.lintegral_comp _ _ _ hΦ]
    have hτ : (τ₀ : UnitAddCircle) + ((m : ℝ) * dt : UnitAddCircle) =
        ((τ₀ + (m : ℝ) * dt : ℝ) : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_add]
    have hinner_m : Measurable (fun w : UnitAddTorus (Fin 2) ↦
        ∫⁻ z : UnitAddTorus (Fin 2), Φ z ∂stepKernel2D v σ dt
          ((τ₀ : UnitAddCircle) + ((m : ℝ) * dt : UnitAddCircle)) w) :=
      hΦ.lintegral_kernel
    rw [lintegral_multiStepKernel2D_eq_lift v hσ hdt τ₀ x₀ m hinner_m]
    have hstep_unwrap : ∀ ξ : Fin m → Fin 2 → ℝ,
        (∫⁻ z : UnitAddTorus (Fin 2), Φ z ∂stepKernel2D v σ dt
            ((τ₀ : UnitAddCircle) + ((m : ℝ) * dt : UnitAddCircle))
            (fun c ↦ (liftLastPt x₀ ξ c : UnitAddCircle))) =
          ∫⁻ y : Fin 2 → ℝ,
            ENNReal.ofReal (liftStepKernelDensity2D v σ dt (τ₀ + (m : ℝ) * dt)
              (liftLastPt x₀ ξ) y) *
              Φ (fun c ↦ (y c : UnitAddCircle)) ∂volume := fun ξ ↦ by
      rw [hτ]
      exact lintegral_stepKernel2D_eq_lift v hσ hdt (τ₀ + (m : ℝ) * dt) (liftLastPt x₀ ξ) hΦ
    simp_rw [hstep_unwrap]
    have hpull : ∀ ξ : Fin m → Fin 2 → ℝ,
        (∏ j : Fin m, ENNReal.ofReal
          (liftStepKernelDensity2D v σ dt (τ₀ + (j.1 : ℝ) * dt) (liftPrevPt x₀ ξ j) (ξ j))) *
          (∫⁻ y : Fin 2 → ℝ,
            ENNReal.ofReal (liftStepKernelDensity2D v σ dt (τ₀ + (m : ℝ) * dt)
              (liftLastPt x₀ ξ) y) * Φ (fun c ↦ (y c : UnitAddCircle)) ∂volume) =
        ∫⁻ y : Fin 2 → ℝ,
          ((∏ j : Fin m, ENNReal.ofReal
            (liftStepKernelDensity2D v σ dt (τ₀ + (j.1 : ℝ) * dt) (liftPrevPt x₀ ξ j) (ξ j))) *
            ENNReal.ofReal (liftStepKernelDensity2D v σ dt (τ₀ + (m : ℝ) * dt)
              (liftLastPt x₀ ξ) y)) * Φ (fun c ↦ (y c : UnitAddCircle)) ∂volume := fun ξ ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      ring
    simp_rw [hpull]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin 2 → ℝ) (Fin.last m)).symm
    have hmp : MeasurePreserving e
        ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin m → Fin 2 → ℝ)))
        (volume : Measure (Fin (m + 1) → Fin 2 → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin 2 → ℝ) (Fin.last m)).symm
    have he_cast : ∀ (y : Fin 2 → ℝ) (ξ : Fin m → Fin 2 → ℝ) (j : Fin m),
        e (y, ξ) j.castSucc = ξ j := fun y ξ j ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have he_last : ∀ (y : Fin 2 → ℝ) (ξ : Fin m → Fin 2 → ℝ),
        e (y, ξ) (Fin.last m) = y := fun y ξ ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hprev_cast : ∀ (y : Fin 2 → ℝ) (ξ : Fin m → Fin 2 → ℝ) (j : Fin m),
        liftPrevPt x₀ (e (y, ξ)) j.castSucc = liftPrevPt x₀ ξ j := fun y ξ j ↦ by
      dsimp only [liftPrevPt]
      by_cases hj : j.1 = 0
      · simp [hj]
      · have hj' : j.castSucc.1 ≠ 0 := hj
        simp only [hj, hj', ↓reduceDIte]
        have hlt : j.1 - 1 < m := by omega
        have hidx : (⟨j.castSucc.1 - 1, by omega⟩ : Fin (m + 1)) =
            (⟨j.1 - 1, hlt⟩ : Fin m).castSucc := by
          ext; simp
        rw [hidx, he_cast]
    have hprev_last : ∀ (y : Fin 2 → ℝ) (ξ : Fin m → Fin 2 → ℝ),
        liftPrevPt x₀ (e (y, ξ)) (Fin.last m) = liftLastPt x₀ ξ := fun y ξ ↦ by
      cases m with
      | zero => simp [liftPrevPt, liftLastPt]
      | succ n =>
        dsimp only [liftPrevPt]
        simp only [Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        have hidx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 2)) =
            (⟨n, by omega⟩ : Fin (n + 1)).castSucc := by
          ext; simp
        rw [hidx, he_cast]
        rfl
    have hlast_eq : ∀ (y : Fin 2 → ℝ) (ξ : Fin m → Fin 2 → ℝ),
        liftLastPt x₀ (e (y, ξ)) = y := fun y ξ ↦ by
      dsimp only [liftLastPt]
      exact he_last y ξ
    let body : (Fin (m + 1) → Fin 2 → ℝ) → ℝ≥0∞ := fun ξ' ↦
      (∏ j : Fin (m + 1), ENNReal.ofReal
        (liftStepKernelDensity2D v σ dt (τ₀ + (j.1 : ℝ) * dt)
          (liftPrevPt x₀ ξ' j) (ξ' j))) *
        Φ (fun c ↦ (liftLastPt x₀ ξ' c : UnitAddCircle))
    have hbody_meas : Measurable body := by
      have hcoe : Measurable (fun w : Fin 2 → ℝ ↦ (fun c ↦ (w c : UnitAddCircle))) :=
        measurable_pi_iff.mpr fun c ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply c)
      refine (Finset.measurable_prod _ fun j _ ↦ ?_).mul
        (hΦ.comp (hcoe.comp (measurable_liftLastPt x₀)))
      exact ((measurable_liftStepKernelDensity2D v σ dt (τ₀ + (j.1 : ℝ) * dt)).comp
        ((measurable_liftPrevPt x₀ j).prodMk (measurable_pi_apply j))).ennreal_ofReal
    have hm_body : Measurable (fun q : (Fin 2 → ℝ) × (Fin m → Fin 2 → ℝ) ↦ body (e q)) :=
      hbody_meas.comp e.measurable
    have hm_swap : Measurable (fun p : (Fin m → Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        body (e (p.2, p.1))) :=
      hm_body.comp measurable_swap
    have hmatch : ∀ (ξ : Fin m → Fin 2 → ℝ) (y : Fin 2 → ℝ),
        ((∏ j : Fin m, ENNReal.ofReal
          (liftStepKernelDensity2D v σ dt (τ₀ + (j.1 : ℝ) * dt) (liftPrevPt x₀ ξ j) (ξ j))) *
          ENNReal.ofReal (liftStepKernelDensity2D v σ dt (τ₀ + (m : ℝ) * dt)
            (liftLastPt x₀ ξ) y)) * Φ (fun c ↦ (y c : UnitAddCircle)) = body (e (y, ξ)) := by
      intro ξ y
      dsimp only [body]
      rw [Fin.prod_univ_castSucc, hlast_eq]
      have hprod_cast : (∏ j : Fin m, ENNReal.ofReal
          (liftStepKernelDensity2D v σ dt (τ₀ + (j.castSucc.1 : ℝ) * dt)
            (liftPrevPt x₀ (e (y, ξ)) j.castSucc) (e (y, ξ) j.castSucc))) =
          ∏ j : Fin m, ENNReal.ofReal
            (liftStepKernelDensity2D v σ dt (τ₀ + (j.1 : ℝ) * dt) (liftPrevPt x₀ ξ j) (ξ j)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Fin.val_castSucc, hprev_cast, he_cast]
      rw [hprod_cast, Fin.val_last, hprev_last, he_last]
    calc (∫⁻ ξ : Fin m → Fin 2 → ℝ, ∫⁻ y : Fin 2 → ℝ,
            ((∏ j : Fin m, ENNReal.ofReal
              (liftStepKernelDensity2D v σ dt (τ₀ + (j.1 : ℝ) * dt) (liftPrevPt x₀ ξ j) (ξ j))) *
              ENNReal.ofReal (liftStepKernelDensity2D v σ dt (τ₀ + (m : ℝ) * dt)
                (liftLastPt x₀ ξ) y)) * Φ (fun c ↦ (y c : UnitAddCircle)) ∂volume ∂volume)
        = ∫⁻ ξ : Fin m → Fin 2 → ℝ, ∫⁻ y : Fin 2 → ℝ, body (e (y, ξ)) ∂volume ∂volume := by
          refine lintegral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          exact lintegral_congr_ae (Eventually.of_forall fun y ↦ hmatch ξ y)
      _ = ∫⁻ y : Fin 2 → ℝ, ∫⁻ ξ : Fin m → Fin 2 → ℝ, body (e (y, ξ)) ∂volume ∂volume :=
          lintegral_lintegral_swap hm_swap.aemeasurable
      _ = ∫⁻ q : (Fin 2 → ℝ) × (Fin m → Fin 2 → ℝ), body (e q) ∂(volume.prod volume) :=
          (lintegral_prod _ hm_body.aemeasurable).symm
      _ = ∫⁻ ξ' : Fin (m + 1) → Fin 2 → ℝ, body ξ' ∂volume :=
          hmp.lintegral_comp_emb e.measurableEmbedding (f := body)

/-- **One-period lifted lower bound**: `periodKernelDensity2D v σ (m + 1) (τ₀ : UnitAddCircle)`
is bounded below by the `(m + 1)`-step $\mathbb{R}^2$ bridge integral of `liftStepKernelDensity2D`.
-/
theorem periodKernelDensity2D_ge_lift (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) (m : ℕ)
    (τ₀ : ℝ) (x₀ y₀ : Fin 2 → ℝ) :
    ∫⁻ ξ : Fin m → Fin 2 → ℝ,
        ∏ k : Fin (m + 1), ENNReal.ofReal
          (liftStepKernelDensity2D v σ (1 / ((m + 1 : ℕ) : ℝ))
            (τ₀ + (k.1 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)))
            (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j ↦ ξ j c) k.1)
            (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j ↦ ξ j c) (k.1 + 1))) ∂volume ≤
      ENNReal.ofReal (periodKernelDensity2D v σ (m + 1) (τ₀ : UnitAddCircle)
        (fun c ↦ (x₀ c : UnitAddCircle)) (fun c ↦ (y₀ c : UnitAddCircle))) := by
  let dt : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hdt : 0 < dt := by dsimp [dt]; positivity
  let Φ : UnitAddTorus (Fin 2) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (stepKernelDensity2D v σ dt
      ((τ₀ : UnitAddCircle) + ((m : ℝ) * dt : UnitAddCircle)) z
      (fun c ↦ (y₀ c : UnitAddCircle)))
  have hΦ : Measurable Φ :=
    ((continuous_stepKernelDensity2D v σ dt).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).measurable.ennreal_ofReal
  have hlhs_eq :
      (∫⁻ z : UnitAddTorus (Fin 2), Φ z ∂multiStepKernel2D v σ dt (τ₀ : UnitAddCircle) m
          (fun c ↦ (x₀ c : UnitAddCircle))) =
        ENNReal.ofReal (periodKernelDensity2D v σ (m + 1) (τ₀ : UnitAddCircle)
          (fun c ↦ (x₀ c : UnitAddCircle)) (fun c ↦ (y₀ c : UnitAddCircle))) := by
    cases m with
    | zero =>
      rw [multiStepKernel2D_zero, Kernel.id_apply, lintegral_dirac' _ hΦ]
      simp [Φ, periodKernelDensity2D_def, dt]
    | succ n =>
      rw [multiStepKernel2D_succ_eq_withDensity v hσ hdt _ n _]
      have hdens_m : Measurable (fun z : UnitAddTorus (Fin 2) ↦
          ENNReal.ofReal (multiStepKernelDensity2D v σ dt (τ₀ : UnitAddCircle) (n + 1)
            (fun c ↦ (x₀ c : UnitAddCircle)) z)) :=
        ((continuous_multiStepKernelDensity2D_succ v σ dt n).comp
          (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul
        (volume : Measure (UnitAddTorus (Fin 2))) hdens_m hΦ]
      have hcont_z : Continuous (fun z : UnitAddTorus (Fin 2) ↦
          multiStepKernelDensity2D v σ dt (τ₀ : UnitAddCircle) (n + 1)
            (fun c ↦ (x₀ c : UnitAddCircle)) z *
            stepKernelDensity2D v σ dt
              ((τ₀ : UnitAddCircle) + (((n + 1 : ℕ) : ℝ) * dt : UnitAddCircle)) z
              (fun c ↦ (y₀ c : UnitAddCircle))) :=
        ((continuous_multiStepKernelDensity2D_succ v σ dt n).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
          ((continuous_stepKernelDensity2D v σ dt).comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      have hint_z : Integrable (fun z : UnitAddTorus (Fin 2) ↦
          multiStepKernelDensity2D v σ dt (τ₀ : UnitAddCircle) (n + 1)
            (fun c ↦ (x₀ c : UnitAddCircle)) z *
            stepKernelDensity2D v σ dt
              ((τ₀ : UnitAddCircle) + (((n + 1 : ℕ) : ℝ) * dt : UnitAddCircle)) z
              (fun c ↦ (y₀ c : UnitAddCircle)))
          (volume : Measure (UnitAddTorus (Fin 2))) :=
        hcont_z.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hnn_z : ∀ z, 0 ≤ multiStepKernelDensity2D v σ dt (τ₀ : UnitAddCircle) (n + 1)
          (fun c ↦ (x₀ c : UnitAddCircle)) z *
          stepKernelDensity2D v σ dt
            ((τ₀ : UnitAddCircle) + (((n + 1 : ℕ) : ℝ) * dt : UnitAddCircle)) z
            (fun c ↦ (y₀ c : UnitAddCircle)) := fun z ↦
        mul_nonneg (multiStepKernelDensity2D_nonneg _ _ _ _ _ _ _)
          (stepKernelDensity2D_nonneg _ _ _ _ _ _)
      have heq_mul : (fun z : UnitAddTorus (Fin 2) ↦
          ENNReal.ofReal (multiStepKernelDensity2D v σ dt (τ₀ : UnitAddCircle) (n + 1)
            (fun c ↦ (x₀ c : UnitAddCircle)) z) * Φ z) =
          fun z ↦ ENNReal.ofReal (multiStepKernelDensity2D v σ dt (τ₀ : UnitAddCircle) (n + 1)
            (fun c ↦ (x₀ c : UnitAddCircle)) z *
            stepKernelDensity2D v σ dt
              ((τ₀ : UnitAddCircle) + (((n + 1 : ℕ) : ℝ) * dt : UnitAddCircle)) z
              (fun c ↦ (y₀ c : UnitAddCircle))) := by
        ext z
        dsimp only [Φ]
        rw [ENNReal.ofReal_mul (multiStepKernelDensity2D_nonneg _ _ _ _ _ _ _)]
      simp_rw [Pi.mul_apply]
      rw [heq_mul, ← ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ hnn_z),
        ← multiStepKernelDensity2D_succ_succ, periodKernelDensity2D_def]
  rw [← hlhs_eq, lintegral_multiStepKernel2D_eq_lift v hσ hdt τ₀ x₀ m hΦ]
  refine lintegral_mono fun ξ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  have hcast_eq : (∏ j : Fin m, ENNReal.ofReal
      (liftStepKernelDensity2D v σ dt (τ₀ + (j.castSucc.1 : ℝ) * dt)
        (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j' ↦ ξ j' c) j.castSucc.1)
        (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j' ↦ ξ j' c) (j.castSucc.1 + 1)))) =
      ∏ j : Fin m, ENNReal.ofReal
        (liftStepKernelDensity2D v σ dt (τ₀ + (j.1 : ℝ) * dt) (liftPrevPt x₀ ξ j) (ξ j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hprev : (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j' ↦ ξ j' c) j.1) =
        liftPrevPt x₀ ξ j := by
      ext c
      dsimp only [liftPrevPt]
      by_cases hj : j.1 = 0
      · simp [hj, rawPath1D_zero]
      · have hm_lt : j.1 - 1 < m := by omega
        have hsucc : (⟨j.1 - 1, hm_lt⟩ : Fin m).1 + 1 = j.1 := by dsimp; omega
        simp only [hj, ↓reduceDIte]
        conv_lhs => rw [← hsucc]
        exact rawPath1D_succ _ _ _ ⟨j.1 - 1, hm_lt⟩
    have hnext : (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j' ↦ ξ j' c) (j.1 + 1)) = ξ j := by
      ext c; exact rawPath1D_succ _ _ _ j
    rw [Fin.val_castSucc, hprev, hnext]
  have hlast_le : ENNReal.ofReal
      (liftStepKernelDensity2D v σ dt (τ₀ + ((Fin.last m).1 : ℝ) * dt)
        (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j' ↦ ξ j' c) (Fin.last m).1)
        (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j' ↦ ξ j' c) ((Fin.last m).1 + 1))) ≤
      Φ (fun c ↦ (liftLastPt x₀ ξ c : UnitAddCircle)) := by
    have hτ : (τ₀ : UnitAddCircle) + ((m : ℝ) * dt : UnitAddCircle) =
        ((τ₀ + (m : ℝ) * dt : ℝ) : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_add]
    have hprev_last :
        (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j' ↦ ξ j' c) m) = liftLastPt x₀ ξ := by
      cases m with
      | zero => ext c; simp [rawPath1D_zero, liftLastPt]
      | succ n =>
        ext c
        have heq : rawPath1D (n + 1) (x₀ c) (y₀ c) (fun j' ↦ ξ j' c)
            ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 + 1) =
            ξ ⟨n, Nat.lt_succ_self n⟩ c := rawPath1D_succ _ _ _ _
        exact heq
    have hnext_last :
        (fun c ↦ rawPath1D m (x₀ c) (y₀ c) (fun j' ↦ ξ j' c) (m + 1)) = y₀ := by
      ext c; exact rawPath1D_last _ _ _ _
    rw [Fin.val_last, hprev_last, hnext_last]
    dsimp only [Φ]
    rw [hτ]
    exact ENNReal.ofReal_le_ofReal (liftStepKernelDensity2D_le_stepKernelDensity2D v hσ hdt _ _ _)
  rw [hcast_eq]
  exact mul_le_mul_of_nonneg_left hlast_le zero_le

end LiftedUnwrap

end Papers.arxiv_2106_00953
