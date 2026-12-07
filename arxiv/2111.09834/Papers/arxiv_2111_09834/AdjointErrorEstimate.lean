module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Don Estep, Trevor
   Giannini, Zachary Stevens, Simon Tavener, "Error estimation for the time to a threshold value
   in evolutionary partial differential equations", arXiv:2111.09834v3,
   https://arxiv.org/abs/2111.09834, DOI: https://doi.org/10.1007/s10543-023-00947-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09834.ErrorRepresentation
public import Papers.arxiv_2111_09834.SpaceTimeGalerkin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Adjoint Linear-Functional Representations and Computable QoI Error Estimates

Formalization of Sections 3.2 and 3.3 (`\S 3.2`–`\S 3.3`) of Chaudhry, Estep, Giannini, Stevens,
and Tavener, *"Error estimation for the time to a threshold value in evolutionary partial
differential equations"* (`PDE_NSQOI_BIT.tex`).

## Main declarations

* **Secant linearization and adjoint PDEs (`\S 3.2`, `thm:standard_error_rep`, `eq:adj_weak`,
  `eq:strong_adj`, `eq:L_adj_decomp`)**: `secantPointwiseOp`, `secantPointwiseOp_of_state_indep`,
  `secantPointwiseOp_apply_sub`, `norm_secantPointwiseOp_sub_jacobian_le`,
  `norm_secantPointwiseOp_adjoint_sub_le`, `secantAdjointLp`, `secantAdjointLp_of_state_indep`,
  `spatialInner_secantAdjointLp_sub`, `HasWeakAdjointForm`, `hasWeakAdjointForm_iff_setIntegral`,
  `HasStrongAdjointForm`, `hasWeakAdjointForm_of_hasStrongAdjointForm`,
  `standard_error_rep_of_weak_adjoint`, `standard_error_rep`, `standard_error_rep_linear`,
  `standard_error_rep_of_weak_adjoint_spaceTimeTrialSpace`,
  `standard_error_rep_spaceTimeTrialSpace`.
* **Computable estimate and three adjoints (`\S 3.3`, `eq:error_estimate_computable`, Remark 2)**:
  `adjointFunctionalRep`, `computableAdjointResidual`,
  `adjointFunctionalRep_eq_computableAdjointResidual_of_init_eq`, `firstAdjointInit`,
  `secondAdjointInit`, `thirdAdjointInit`, `computableErrorDenom`, `computableQoIEstimate`,
  `adjointEstimate_first`, `adjointEstimate_second`, `adjointEstimate_third`,
  `adjointEstimate_third_of_state_indep`, `computableErrorDenom_eq_errorRepDenom`,
  `computableQoIEstimate_eq_qoiError`, `qoiError_sub_computableQoIEstimate`,
  `exists_event_index_mismatch_witness`, `qoiError_and_standard_error_rep_nonlinear_witness`.

## Source correspondence

`PDE_NSQOI_BIT.tex`: Section 3.2, Section 3.3
(Eq. (30), First/Second/Third adjoint problems, Remark 2).

## Formalization Notes

**Missing time derivative in Eq. (29)**: Remark 1 writes `-(\phi(\cdot, t),
v(\cdot))` instead of `-(\phi_t(\cdot, t), v(\cdot))` and restricts tests to `H_0^1(\Omega)`
rather than `W`; `HasWeakAdjointForm` restores `φ_t` and tests over `v : W` so
`hasWeakAdjointForm_of_hasStrongAdjointForm` holds (compiling counterexample in `Errata.lean` and
`README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal InnerProductSpace LinearPMap Topology

private theorem dite_toLp_coeFn {α H : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup H] {g : α → H} (h : MemLp g 2 ν) :
    ((by classical exact if hm : MemLp g 2 ν then hm.toLp g else 0 : Lp H 2 ν) : α → H) =ᵐ[ν]
      g := by
  classical
  split_ifs
  exact h.coeFn_toLp

private theorem dite_toLp_of_zero {α H : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup H] {g : α → H} (hg : g = 0) :
    (by classical exact if hm : MemLp g 2 ν then hm.toLp g else 0 : Lp H 2 ν) = 0 :=
  Lp.ext ((dite_toLp_coeFn (by rw [hg]; exact MemLp.zero)).trans
    (by rw [hg]; exact (Lp.coeFn_zero H 2 ν).symm))

private theorem intervalIntegral_id_zero_one : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ (1 / 2) * r ^ 2) s s :=
    fun s _ ↦ by
      convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
  norm_num

private theorem hasDerivWithinAt_comp_clm {W H : Type*} [SeminormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup H] [NormedSpace ℝ H] (ι : W →L[ℝ] H) {f : ℝ → W}
    {f' : W} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ ι (f r)) (ι f') s t := by
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  rw [Asymptotics.isLittleOTVS_iff_isLittleO]
  exact ((ι.isBigO_comp (fun p : ℝ × ℝ ↦ f p.1 - f p.2 - (p.1 - p.2) • f') _).trans_isLittleO
    (Asymptotics.isLittleOTVS_iff_isLittleO.mp hf.isLittleOTVS)).congr_left
    fun p ↦ by simp [ι.map_sub, ι.map_smul]

private theorem intervalIntegrable_inner_continuousOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g₁ g₂ : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hg₁ : ContinuousOn g₁ (Set.Icc a b)) (hg₂ : IntervalIntegrable g₂ volume a b) :
    IntervalIntegrable (fun t ↦ ⟪g₁ t, g₂ t⟫_ℝ) volume a b := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  have hg₁_m : AEStronglyMeasurable g₁ (volume.restrict (Set.Ioc a b)) :=
    (hg₁.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hg₂_int : IntegrableOn g₂ (Set.Ioc a b) volume := hg₂.1
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪g₁ t, g₂ t⟫_ℝ) (volume.restrict (Set.Ioc a b)) :=
    hg₁_m.inner hg₂_int.aestronglyMeasurable
  refine (hg₂_int.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (g₁ t) (g₂ t)).trans
    (mul_le_mul_of_nonneg_right (hC t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg (g₂ t)))

/-! ### 1. Secant Operator and Linearization Bounds -/

section SecantOp

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise secant linearization `A_{u, U} = ∫₀¹ D_u f(s u_x + (1 - s) U_x, x, t) ds`. -/
def secantPointwiseOp (f : F → E → ℝ → F) (u_x U_x : F) (x : E) (t : ℝ) : F →L[ℝ] F :=
  ∫ s in (0 : ℝ)..1, reactionJacobian f (s • u_x + (1 - s) • U_x) x t

theorem secantPointwiseOp_def (f : F → E → ℝ → F) (u_x U_x : F) (x : E) (t : ℝ) :
    secantPointwiseOp f u_x U_x x t =
      ∫ s in (0 : ℝ)..1, reactionJacobian f (s • u_x + (1 - s) • U_x) x t := by rfl

@[simp]
theorem secantPointwiseOp_of_state_indep (g : E → ℝ → F) (u_x U_x : F) (x : E) (t : ℝ) :
    secantPointwiseOp (fun _ ↦ g) u_x U_x x t = 0 := by simp [secantPointwiseOp_def]

section CompleteF

variable [CompleteSpace F]

/-- Fundamental secant identity `A_{u,U}(u_x - U_x) = f(u_x, x, t) - f(U_x, x, t)`. -/
theorem secantPointwiseOp_apply_sub {f : F → E → ℝ → F} {u_x U_x : F} {x : E} {t : ℝ}
    (hc : ContDiff ℝ 1 (fun z ↦ f z x t)) :
    secantPointwiseOp f u_x U_x x t (u_x - U_x) = f u_x x t - f U_x x t := by
  let γ : ℝ → F := fun s ↦ s • u_x + (1 - s) • U_x
  have hφ_cont : Continuous (fun s ↦ reactionJacobian f (γ s) x t) := by
    simp only [reactionJacobian_def]
    exact (hc.continuous_fderiv one_ne_zero).comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))
  have happly : secantPointwiseOp f u_x U_x x t (u_x - U_x) =
      ∫ s in (0 : ℝ)..1, reactionJacobian f (γ s) x t (u_x - U_x) := by
    rw [secantPointwiseOp_def]
    exact ((ContinuousLinearMap.apply ℝ F (u_x - U_x)).intervalIntegral_comp_comm
      (hφ_cont.intervalIntegrable 0 1)).symm
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ f (γ r) x t) (reactionJacobian f (γ s) x t (u_x - U_x)) s :=
    fun s _ ↦ by
      have hγ_d : HasDerivAt γ (u_x - U_x) s := (((hasDerivAt_id s).smul_const u_x).fun_add
        (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).smul_const U_x)).congr_deriv
        (by module)
      change HasDerivAt (fun r ↦ f (γ r) x t) ((reactionJacobian f (γ s) x t) (u_x - U_x)) s
      simp only [reactionJacobian_def]
      exact (hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hγ_d
  rw [happly, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hφ_cont.clm_apply continuous_const).intervalIntegrable 0 1)]
  simp [γ]

/-- Linearization bound `‖A_{u,U} - D_u f(U_x, x, t)‖ ≤ (1 / 2) * K * ‖u_x - U_x‖`. -/
theorem norm_secantPointwiseOp_sub_jacobian_le {f : F → E → ℝ → F} {u_x U_x : F} {x : E}
    {t : ℝ} {K : NNReal} (hlip : LipschitzWith K (fun z ↦ reactionJacobian f z x t)) :
    ‖secantPointwiseOp f u_x U_x x t - reactionJacobian f U_x x t‖ ≤
      (1 / 2) * (K : ℝ) * ‖u_x - U_x‖ := by
  let γ : ℝ → F := fun s ↦ s • u_x + (1 - s) • U_x
  have hφ_int : IntervalIntegrable (fun s ↦ reactionJacobian f (γ s) x t) volume 0 1 :=
    (hlip.continuous.comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))).intervalIntegrable 0 1
  have hsub_eq : secantPointwiseOp f u_x U_x x t - reactionJacobian f U_x x t =
      ∫ s in (0 : ℝ)..1, (reactionJacobian f (γ s) x t - reactionJacobian f U_x x t) := by
    rw [secantPointwiseOp_def]
    change (∫ s in (0 : ℝ)..1, reactionJacobian f (γ s) x t) - _ = _
    conv_lhs =>
      rhs
      rw [show reactionJacobian f U_x x t = ∫ _ in (0 : ℝ)..1, reactionJacobian f U_x x t by simp]
    exact (intervalIntegral.integral_sub hφ_int intervalIntegrable_const).symm
  rw [hsub_eq]
  calc ‖∫ s in (0 : ℝ)..1, (reactionJacobian f (γ s) x t - reactionJacobian f U_x x t)‖
      ≤ ∫ s in (0 : ℝ)..1, ‖reactionJacobian f (γ s) x t - reactionJacobian f U_x x t‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, (K : ℝ) * ‖u_x - U_x‖ * s :=
        intervalIntegral.integral_mono_on zero_le_one ((hφ_int.sub intervalIntegrable_const).norm)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun s hs ↦ by
            have h1 := hlip.dist_le_mul (γ s) U_x
            have hγ : γ s - U_x = s • (u_x - U_x) := by simp only [γ]; module
            rw [dist_eq_norm, dist_eq_norm, hγ, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hs.1] at h1
            linarith
    _ = (1 / 2) * (K : ℝ) * ‖u_x - U_x‖ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_id_zero_one]
      ring

end CompleteF

end SecantOp

section SecantAdjoint

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Adjoint linearization bound `‖A_{u,U}^* - D_u f(U_x, x, t)^*‖ ≤ (1 / 2) * K * ‖u_x - U_x‖`.
-/
theorem norm_secantPointwiseOp_adjoint_sub_le {f : F → E → ℝ → F} {u_x U_x : F} {x : E}
    {t : ℝ} {K : NNReal} (hlip : LipschitzWith K (fun z ↦ reactionJacobian f z x t)) :
    ‖(secantPointwiseOp f u_x U_x x t).adjoint - (reactionJacobian f U_x x t).adjoint‖ ≤
      (1 / 2) * (K : ℝ) * ‖u_x - U_x‖ := by
  rw [← map_sub ContinuousLinearMap.adjoint, LinearIsometryEquiv.norm_map]
  exact norm_secantPointwiseOp_sub_jacobian_le hlip

end SecantAdjoint

/-! ### 2. Adjoint PDEs and Linear-Functional Error Representation (`thm:standard_error_rep`) -/

section StandardErrorRep

variable {E F G W : Type*} [MeasurableSpace E] [TopologicalSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pointwise adjoint secant action `x ↦ (A_{u, U})^* (φ_lp x)` in `Lp F 2 (μ.restrict Ω)`. -/
def secantAdjointLp (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (u_val U_val : W) (φ_lp : Lp F 2 (μ.restrict Ω)) (t : ℝ) :
    Lp F 2 (μ.restrict Ω) := by
  classical
  exact (if h : MemLp (fun x ↦ (secantPointwiseOp f (ι u_val x) (ι U_val x) x t).adjoint
    (φ_lp x)) 2 (μ.restrict Ω) then h.toLp _ else 0)

theorem secantAdjointLp_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (u_val U_val : W) (φ_lp : Lp F 2 (μ.restrict Ω)) (t : ℝ) :
    secantAdjointLp μ Ω ι f u_val U_val φ_lp t = (by
      classical exact (if h : MemLp (fun x ↦ (secantPointwiseOp f (ι u_val x) (ι U_val x) x
        t).adjoint (φ_lp x)) 2 (μ.restrict Ω) then h.toLp _ else 0)) := by rfl

/-- Almost-everywhere representative of `secantAdjointLp` under `MemLp`. -/
theorem coeFn_secantAdjointLp (μ : Measure E) (Ω : Opens E) {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {f : F → E → ℝ → F} {u_val U_val : W} {φ_lp : Lp F 2 (μ.restrict Ω)} {t : ℝ}
    (h : MemLp (fun x ↦ (secantPointwiseOp f (ι u_val x) (ι U_val x) x t).adjoint (φ_lp x)) 2
      (μ.restrict Ω)) : secantAdjointLp μ Ω ι f u_val U_val φ_lp t =ᵐ[μ.restrict Ω]
      fun x ↦ (secantPointwiseOp f (ι u_val x) (ι U_val x) x t).adjoint (φ_lp x) := by
  rw [secantAdjointLp_def]
  exact dite_toLp_coeFn h

@[simp]
theorem secantAdjointLp_of_state_indep (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (g : E → ℝ → F) (u_val U_val : W)
    (φ_lp : Lp F 2 (μ.restrict Ω)) (t : ℝ) :
    secantAdjointLp μ Ω ι (fun _ ↦ g) u_val U_val φ_lp t = 0 := by
  rw [secantAdjointLp_def]
  exact dite_toLp_of_zero (by ext x; simp)

/-- Adjoint secant pairing `(A_{u, U}^* φ, ι(u - U)) = (φ, f(u) - f(U))`. -/
theorem spatialInner_secantAdjointLp_sub (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {f : F → E → ℝ → F} {u_val U_val : W}
    {φ_lp : Lp F 2 (μ.restrict Ω)} {t : ℝ}
    (hsec : MemLp (fun x ↦ (secantPointwiseOp f (ι u_val x) (ι U_val x) x t).adjoint (φ_lp x)) 2
      (μ.restrict Ω))
    (hu : MemLp (fun x ↦ f (ι u_val x) x t) 2 (μ.restrict Ω))
    (hU : MemLp (fun x ↦ f (ι U_val x) x t) 2 (μ.restrict Ω))
    (hC1 : ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t)) :
    spatialInner μ Ω (secantAdjointLp μ Ω ι f u_val U_val φ_lp t) (ι (u_val - U_val)) =
      spatialInner μ Ω φ_lp (reactionLp μ Ω ι f u_val t - reactionLp μ Ω ι f U_val t) := by
  rw [spatialInner_eq_setIntegral, spatialInner_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_secantAdjointLp μ Ω hsec, coeFn_reactionLp μ Ω hu,
    coeFn_reactionLp μ Ω hU, hC1, Lp.coeFn_sub (ι u_val) (ι U_val),
    Lp.coeFn_sub (reactionLp μ Ω ι f u_val t) (reactionLp μ Ω ι f U_val t)]
    with x hxsec hxu hxU hxC1 hxsub hxrsub
  rw [hxsec, ContinuousLinearMap.adjoint_inner_left,
    show ι (u_val - U_val) x = ι u_val x - ι U_val x by simpa [map_sub] using hxsub,
    secantPointwiseOp_apply_sub hxC1, hxrsub, Pi.sub_apply, hxu, hxU]

/-- Repaired weak adjoint PDE (Section 3.2, Remark 1, Eq. (29) with `φ_t` restored). -/
def HasWeakAdjointForm (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (tHat : ℝ) (u U φ φ_t : ℝ → W)
    (ψ : Lp F 2 (μ.restrict Ω)) : Prop :=
  ContinuousOn φ (Set.Icc 0 tHat) ∧
    (∀ t ∈ Set.Ioo 0 tHat, HasDerivWithinAt φ (φ_t t) (Set.Ioo 0 tHat) t) ∧ ι (φ tHat) = ψ ∧
    ∀ t ∈ Set.Ioo 0 tHat, ∀ v : W,
      -spatialInner μ Ω (ι (φ_t t)) (ι v) + spatialInner μ Ω (L₂ (φ t)) (L₁ v) =
        spatialInner μ Ω (secantAdjointLp μ Ω ι f (u t) (U t) (ι (φ t)) t) (ι v)

theorem hasWeakAdjointForm_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (tHat : ℝ) (u U φ φ_t : ℝ → W)
    (ψ : Lp F 2 (μ.restrict Ω)) : HasWeakAdjointForm μ Ω ι L₁ L₂ f tHat u U φ φ_t ψ =
      (ContinuousOn φ (Set.Icc 0 tHat) ∧ (∀ t ∈ Set.Ioo 0 tHat, HasDerivWithinAt φ (φ_t t)
        (Set.Ioo 0 tHat) t) ∧ ι (φ tHat) = ψ ∧ ∀ t ∈ Set.Ioo 0 tHat, ∀ v : W,
          -spatialInner μ Ω (ι (φ_t t)) (ι v) + spatialInner μ Ω (L₂ (φ t)) (L₁ v) =
            spatialInner μ Ω (secantAdjointLp μ Ω ι f (u t) (U t) (ι (φ t)) t) (ι v)) := by rfl

/-- Strong adjoint PDE: `-ι(φ_t t) + L_adj(φ t) = A_{u,U}^* (ι(φ t))`. -/
def HasStrongAdjointForm (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L_adj : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (tHat : ℝ)
    (u U φ φ_t : ℝ → W) (ψ : Lp F 2 (μ.restrict Ω)) : Prop :=
  ContinuousOn φ (Set.Icc 0 tHat) ∧
    (∀ t ∈ Set.Ico 0 tHat, HasDerivWithinAt φ (φ_t t) (Set.Ico 0 tHat) t) ∧
    ι (φ tHat) = ψ ∧
    ∀ t ∈ Set.Ico 0 tHat, ∃ hφ : φ t ∈ L_adj.domain,
      -ι (φ_t t) + L_adj ⟨φ t, hφ⟩ = secantAdjointLp μ Ω ι f (u t) (U t) (ι (φ t)) t

theorem hasStrongAdjointForm_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L_adj : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (tHat : ℝ)
    (u U φ φ_t : ℝ → W) (ψ : Lp F 2 (μ.restrict Ω)) :
    HasStrongAdjointForm μ Ω ι L_adj f tHat u U φ φ_t ψ = (ContinuousOn φ (Set.Icc 0 tHat) ∧
      (∀ t ∈ Set.Ico 0 tHat, HasDerivWithinAt φ (φ_t t) (Set.Ico 0 tHat) t) ∧
      ι (φ tHat) = ψ ∧ ∀ t ∈ Set.Ico 0 tHat, ∃ hφ : φ t ∈ L_adj.domain,
        -ι (φ_t t) + L_adj ⟨φ t, hφ⟩ = secantAdjointLp μ Ω ι f (u t) (U t) (ι (φ t)) t) := by rfl

section

variable (μ : Measure E) (Ω : Opens E)
variable {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
variable {f : F → E → ℝ → F}

/-- Equivalence between `HasWeakAdjointForm` and the set-integral form under `MemLp`. -/
theorem hasWeakAdjointForm_iff_setIntegral {tHat : ℝ} {u U φ φ_t : ℝ → W}
    {ψ : Lp F 2 (μ.restrict Ω)}
    (hsec : ∀ t ∈ Set.Ioo 0 tHat,
      MemLp (fun x ↦ (secantPointwiseOp f (ι (u t) x) (ι (U t) x) x t).adjoint (ι (φ t) x)) 2
        (μ.restrict Ω)) :
    HasWeakAdjointForm μ Ω ι L₁ L₂ f tHat u U φ φ_t ψ ↔
      ContinuousOn φ (Set.Icc 0 tHat) ∧
        (∀ t ∈ Set.Ioo 0 tHat, HasDerivWithinAt φ (φ_t t) (Set.Ioo 0 tHat) t) ∧
        ι (φ tHat) = ψ ∧ ∀ t ∈ Set.Ioo 0 tHat, ∀ v : W,
          -spatialInner μ Ω (ι (φ_t t)) (ι v) + spatialInner μ Ω (L₂ (φ t)) (L₁ v) =
            ∫ x in (Ω : Set E),
              ⟪ι (φ t) x, secantPointwiseOp f (ι (u t) x) (ι (U t) x) x t (ι v x)⟫_ℝ ∂μ := by
  have heq : ∀ t ∈ Set.Ioo 0 tHat, ∀ v : W,
      spatialInner μ Ω (secantAdjointLp μ Ω ι f (u t) (U t) (ι (φ t)) t) (ι v) =
        ∫ x in (Ω : Set E),
          ⟪ι (φ t) x, secantPointwiseOp f (ι (u t) x) (ι (U t) x) x t (ι v x)⟫_ℝ ∂μ :=
    fun t ht v ↦ by
      rw [spatialInner_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_secantAdjointLp μ Ω (hsec t ht)] with x hx
      rw [hx, ContinuousLinearMap.adjoint_inner_left]
  rw [hasWeakAdjointForm_def]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, fun t ht v ↦ ?_⟩
  · rw [← heq t ht v]
    exact h4 t ht v
  · rw [heq t ht v]
    exact h4 t ht v

/-- Strong-to-weak implication for the adjoint PDE. -/
theorem hasWeakAdjointForm_of_hasStrongAdjointForm
    {L₁_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    {L_adj : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)} {tHat : ℝ} {u U φ φ_t : ℝ → W}
    {ψ : Lp F 2 (μ.restrict Ω)} (hadj₁ : HasFormalAdjoint μ Ω ι L₁ L₁_adj)
    (hsplit_adj : HasOperatorSplit μ Ω L₂ L₁_adj L_adj)
    (hs : HasStrongAdjointForm μ Ω ι L_adj f tHat u U φ φ_t ψ) :
    HasWeakAdjointForm μ Ω ι L₁ L₂ f tHat u U φ φ_t ψ := by
  refine ⟨hs.1, fun t ht ↦ HasFDerivWithinAt.mono (hs.2.1 t (Ioo_subset_Ico_self ht))
    Ioo_subset_Ico_self, hs.2.2.1, fun t ht v ↦ ?_⟩
  obtain ⟨hφ, heq⟩ := hs.2.2.2 t (Ioo_subset_Ico_self ht)
  rw [← heq, spatialInner_add_left, show -ι (φ_t t) = (-1 : ℝ) • ι (φ_t t) by simp,
    spatialInner_smul_left, ← hsplit_adj.inner_eq hadj₁ ⟨φ t, hφ⟩ v]
  ring

/-- Standard adjoint linear-functional error representation
from `HasWeakAdjointForm`, allowing piecewise-smooth `U` with right derivative `U_t_lp`. -/
theorem standard_error_rep_of_weak_adjoint {T tHat : ℝ} {u u_t U φ φ_t : ℝ → W}
    {U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)} {ψ : Lp F 2 (μ.restrict Ω)} (htHat : tHat ∈ Set.Ioc 0 T)
    (hu_cont : ContinuousOn (fun t ↦ ι (u t)) (Set.Icc 0 tHat))
    (hu_weak : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hU_cont : ContinuousOn U (Set.Icc 0 tHat))
    (hU_deriv : ∀ t ∈ Set.Ioo 0 tHat, HasDerivWithinAt (fun s ↦ ι (U s)) (U_t_lp t) (Set.Ioi t) t)
    (hφ_adj : HasWeakAdjointForm μ Ω ι L₁ L₂ f tHat u U φ φ_t ψ)
    (hu_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ f (ι (u t) x) x t) 2 (μ.restrict Ω))
    (hU_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ f (ι (U t) x) x t) 2 (μ.restrict Ω))
    (hsec_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ (secantPointwiseOp f (ι (u t) x)
      (ι (U t) x) x t).adjoint (ι (φ t) x)) 2 (μ.restrict Ω))
    (hC1 : ∀ t ∈ Set.Ioo 0 tHat, ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t))
    (hint : IntervalIntegrable (fun t ↦ spatialInner μ Ω (ι (φ t))
      (reactionLp μ Ω ι f (U t) t - U_t_lp t)) volume 0 tHat) :
    spatialInner μ Ω ψ (ι (u tHat - U tHat)) = spatialInner μ Ω (ι (φ 0)) (ι (u 0 - U 0)) +
      (∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t - U_t_lp t)) -
      ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t)) := by
  let g : ℝ → ℝ := fun t ↦ spatialInner μ Ω (ι (φ t)) (ι (u t) - ι (U t))
  let g' : ℝ → ℝ := fun t ↦ spatialInner μ Ω (ι (φ t)) (ι (u_t t) - U_t_lp t) +
    spatialInner μ Ω (ι (φ_t t)) (ι (u t) - ι (U t))
  let rhs₁ : ℝ → ℝ := fun t ↦ spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t - U_t_lp t)
  let rhs₂ : ℝ → ℝ := fun t ↦ spatialInner μ Ω (L₂ (φ t)) (L₁ (U t))
  have hg_cont : ContinuousOn g (Set.Icc 0 tHat) := by
    dsimp only [g]
    simp only [spatialInner_def]
    exact (ι.continuous.comp_continuousOn hφ_adj.1).inner
      (hu_cont.sub (ι.continuous.comp_continuousOn hU_cont))
  have hg_deriv : ∀ t ∈ Set.Ioo 0 tHat, HasDerivWithinAt g (g' t) (Set.Ioi t) t := fun t ht ↦ by
    have hφd := (hasDerivWithinAt_comp_clm ι (hφ_adj.2.1 t ht)).hasDerivAt (isOpen_Ioo.mem_nhds ht)
    have hu_w' : HasDerivWithinAt u (u_t t) (Set.Ioo 0 tHat) t :=
      HasFDerivWithinAt.mono (hu_weak.hasDerivWithinAt ⟨ht.1, ht.2.le.trans htHat.2⟩)
        fun _ hs ↦ ⟨hs.1, hs.2.le.trans htHat.2⟩
    have hud := (hasDerivWithinAt_comp_clm ι hu_w').hasDerivAt (isOpen_Ioo.mem_nhds ht)
    dsimp only [g, g']
    simp only [spatialInner_def]
    exact hφd.hasDerivWithinAt.inner ℝ (hud.hasDerivWithinAt.sub (hU_deriv t ht))
  have heq_Ioo : ∀ t ∈ Set.Ioo 0 tHat, g' t = rhs₁ t - rhs₂ t := fun t ht ↦ by
    have h_u := hu_weak.inner_eq ⟨ht.1, ht.2.le.trans htHat.2⟩ (φ t)
    have h_φ := hφ_adj.2.2.2 t ht (u t - U t)
    rw [spatialInner_secantAdjointLp_sub μ Ω (hsec_mem t ht) (hu_mem t ht)
      (hU_mem t ht) (hC1 t ht), spatialInner_sub_right, L₁.map_sub,
      spatialInner_comm μ Ω (L₂ (φ t)), spatialInner_sub_left, spatialInner_comm μ Ω (L₁ (u t)),
      spatialInner_comm μ Ω (L₁ (U t))] at h_φ
    dsimp only [g', rhs₁, rhs₂]
    rw [← ι.map_sub (u t) (U t), spatialInner_sub_right, spatialInner_sub_right]
    linarith [spatialInner_comm μ Ω (ι (u_t t)) (ι (φ t)),
      spatialInner_comm μ Ω (L₁ (u t)) (L₂ (φ t)),
      spatialInner_comm μ Ω (reactionLp μ Ω ι f (u t) t) (ι (φ t))]
  have hint₂ : IntervalIntegrable rhs₂ volume 0 tHat := by
    dsimp only [rhs₂]
    simp only [spatialInner_def]
    exact ((L₂.continuous.comp_continuousOn hφ_adj.1).inner
      (L₁.continuous.comp_continuousOn hU_cont)).intervalIntegrable_of_Icc htHat.1.le
  have h_ae : g' =ᵐ[volume.restrict (Set.uIoc 0 tHat)] fun t ↦ rhs₁ t - rhs₂ t := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le htHat.1.le]
    have hne : ({tHat} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton tHat
    filter_upwards [hne] with t htne htIoc
    exact heq_Ioo t ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htne⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htHat.1.le
    hg_cont hg_deriv ((hint.sub hint₂).congr_ae h_ae.symm)
  have hint_congr : ∫ t in (0 : ℝ)..tHat, g' t =
      (∫ t in (0 : ℝ)..tHat, rhs₁ t) - ∫ t in (0 : ℝ)..tHat, rhs₂ t := by
    rw [← intervalIntegral.integral_sub hint hint₂]
    exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp h_ae)
  have hg_end : g tHat = spatialInner μ Ω ψ (ι (u tHat - U tHat)) := by
    simp only [g, hφ_adj.2.2.1, ι.map_sub]
  have hg_zero : g 0 = spatialInner μ Ω (ι (φ 0)) (ι (u 0 - U 0)) := by simp only [g, ι.map_sub]
  calc spatialInner μ Ω ψ (ι (u tHat - U tHat)) = g tHat := hg_end.symm
    _ = g 0 + (g tHat - g 0) := by ring
    _ = g 0 + ∫ t in (0 : ℝ)..tHat, g' t := by rw [← hftc]
    _ = spatialInner μ Ω (ι (φ 0)) (ι (u 0 - U 0)) + (∫ t in (0 : ℝ)..tHat,
          spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t - U_t_lp t)) -
          ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t)) := by
      rw [hg_zero, hint_congr]
      dsimp only [rhs₁, rhs₂]
      ring

/-- Standard adjoint linear-functional error representation
from `HasStrongAdjointForm`. -/
theorem standard_error_rep {L₁_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    {L_adj : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)} {T tHat : ℝ} {u u_t U φ φ_t : ℝ → W}
    {U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)} {ψ : Lp F 2 (μ.restrict Ω)}
    (hadj₁ : HasFormalAdjoint μ Ω ι L₁ L₁_adj) (hsplit_adj : HasOperatorSplit μ Ω L₂ L₁_adj L_adj)
    (htHat : tHat ∈ Set.Ioc 0 T) (hu_cont : ContinuousOn (fun t ↦ ι (u t)) (Set.Icc 0 tHat))
    (hu_weak : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hU_cont : ContinuousOn U (Set.Icc 0 tHat))
    (hU_deriv : ∀ t ∈ Set.Ioo 0 tHat, HasDerivWithinAt (fun s ↦ ι (U s)) (U_t_lp t) (Set.Ioi t) t)
    (hφ_strong : HasStrongAdjointForm μ Ω ι L_adj f tHat u U φ φ_t ψ)
    (hu_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ f (ι (u t) x) x t) 2 (μ.restrict Ω))
    (hU_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ f (ι (U t) x) x t) 2 (μ.restrict Ω))
    (hsec_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ (secantPointwiseOp f (ι (u t) x)
      (ι (U t) x) x t).adjoint (ι (φ t) x)) 2 (μ.restrict Ω))
    (hC1 : ∀ t ∈ Set.Ioo 0 tHat, ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t))
    (hint : IntervalIntegrable (fun t ↦ spatialInner μ Ω (ι (φ t))
      (reactionLp μ Ω ι f (U t) t - U_t_lp t)) volume 0 tHat) :
    spatialInner μ Ω ψ (ι (u tHat - U tHat)) = spatialInner μ Ω (ι (φ 0)) (ι (u 0 - U 0)) +
      (∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t - U_t_lp t)) -
      ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t)) :=
  standard_error_rep_of_weak_adjoint μ Ω htHat hu_cont hu_weak hU_cont hU_deriv
    (hasWeakAdjointForm_of_hasStrongAdjointForm μ Ω hadj₁ hsplit_adj hφ_strong)
    hu_mem hU_mem hsec_mem hC1 hint

/-- Linear-forcing specialization of `standard_error_rep_of_weak_adjoint` for `f₀ : ℝ → Lp F 2`.
-/
theorem standard_error_rep_linear {f₀ : ℝ → Lp F 2 (μ.restrict Ω)} {T tHat : ℝ}
    {u u_t U φ φ_t : ℝ → W} {U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)} {ψ : Lp F 2 (μ.restrict Ω)}
    (htHat : tHat ∈ Set.Ioc 0 T) (hu_cont : ContinuousOn (fun t ↦ ι (u t)) (Set.Icc 0 tHat))
    (hu_weak : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (fun _ t ↦ f₀ t))
    (hU_cont : ContinuousOn U (Set.Icc 0 tHat))
    (hU_deriv : ∀ t ∈ Set.Ioo 0 tHat, HasDerivWithinAt (fun s ↦ ι (U s)) (U_t_lp t) (Set.Ioi t) t)
    (hφ_adj : HasWeakAdjointForm μ Ω ι L₁ L₂ (fun _ x t ↦ f₀ t x) tHat u U φ φ_t ψ)
    (hint : IntervalIntegrable
      (fun t ↦ spatialInner μ Ω (ι (φ t)) (f₀ t - U_t_lp t)) volume 0 tHat) :
    spatialInner μ Ω ψ (ι (u tHat - U tHat)) = spatialInner μ Ω (ι (φ 0)) (ι (u 0 - U 0)) +
      (∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (ι (φ t)) (f₀ t - U_t_lp t)) -
      ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t)) := by
  let g : F → E → ℝ → F := fun _ x t ↦ f₀ t x
  have hflp : reactionLp μ Ω ι g = fun _ t ↦ f₀ t :=
    funext₂ fun v t ↦ reactionLp_of_state_indep μ Ω ι f₀ v t
  have hu_weak' : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι g) := by
    rw [hflp]
    exact hu_weak
  have hint' : IntervalIntegrable (fun t ↦ spatialInner μ Ω (ι (φ t))
      (reactionLp μ Ω ι g (U t) t - U_t_lp t)) volume 0 tHat := by
    rw [hflp]
    exact hint
  have hrep := standard_error_rep_of_weak_adjoint μ Ω htHat hu_cont hu_weak' hU_cont hU_deriv
    hφ_adj (fun t _ ↦ Lp.memLp (f₀ t)) (fun t _ ↦ Lp.memLp (f₀ t))
    (fun t _ ↦ by
      rw [show (fun x ↦ (secantPointwiseOp g (ι (u t) x) (ι (U t) x) x t).adjoint (ι (φ t) x)) =
          0 from by ext x; rw [secantPointwiseOp_of_state_indep (fun x s ↦ f₀ s x)]; simp]
      exact MemLp.zero)
    (fun t _ ↦ Eventually.of_forall fun _ ↦ contDiff_const) hint'
  rwa [hflp] at hrep

end

end StandardErrorRep

section StandardErrorRepTrial

variable {E F G W : Type*} [MeasurableSpace E] [TopologicalSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Standard adjoint linear-functional error representation
specialized to a continuous-in-time finite element trajectory `U ∈ spaceTimeTrialSpace`. -/
theorem standard_error_rep_of_weak_adjoint_spaceTimeTrialSpace (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
    {f : F → E → ℝ → F} {V_s : Submodule ℝ W} {q_t N_t : ℕ} {t_mesh : Fin (N_t + 1) → ℝ}
    {τ : Fin N_t → Fin (q_t + 1) → ℝ} {T tHat : ℝ} {u u_t U φ φ_t : ℝ → W}
    {ψ : Lp F 2 (μ.restrict Ω)}
    (ht : Order.IsStrictIntervalSubdivision t_mesh 0 T) (htHat : tHat ∈ Set.Ioc 0 T)
    (hu_cont : ContinuousOn (fun t ↦ ι (u t)) (Set.Icc 0 tHat))
    (hu_weak : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hU_space : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ)
    (hφ_adj : HasWeakAdjointForm μ Ω ι L₁ L₂ f tHat u U φ φ_t ψ)
    (hu_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ f (ι (u t) x) x t) 2 (μ.restrict Ω))
    (hU_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ f (ι (U t) x) x t) 2 (μ.restrict Ω))
    (hsec_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ (secantPointwiseOp f (ι (u t) x)
      (ι (U t) x) x t).adjoint (ι (φ t) x)) 2 (μ.restrict Ω))
    (hC1 : ∀ t ∈ Set.Ioo 0 tHat, ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t))
    (hf_int : IntervalIntegrable
      (fun t ↦ spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t)) volume 0 tHat) :
    spatialInner μ Ω ψ (ι (u tHat - U tHat)) =
      spatialInner μ Ω (ι (φ 0)) (ι (u 0 - U 0)) +
        (∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (ι (φ t))
          (reactionLp μ Ω ι f (U t) t - ι (derivWithin U (Set.Ioi t) t))) -
        ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t)) := by
  have hU_cont : ContinuousOn U (Set.Icc 0 tHat) :=
    (continuousOn_of_mem_spaceTimeTrialSpace ht hU_space).mono (Set.Icc_subset_Icc_right htHat.2)
  have hU_deriv : ∀ t ∈ Set.Ioo 0 tHat,
      HasDerivWithinAt (fun s ↦ ι (U s)) (ι (derivWithin U (Set.Ioi t) t)) (Set.Ioi t) t :=
    fun t htm ↦ hasDerivWithinAt_comp_clm ι (hasDerivWithinAt_Ioi_of_mem_spaceTimeTrialSpace
      ht hU_space ⟨htm.1.le, htm.2.trans_le htHat.2⟩)
  have hUt_int : IntervalIntegrable
      (fun t ↦ spatialInner μ Ω (ι (φ t)) (ι (derivWithin U (Set.Ioi t) t))) volume 0 tHat := by
    simp only [spatialInner_def]
    exact intervalIntegrable_inner_continuousOn htHat.1.le (ι.continuous.comp_continuousOn hφ_adj.1)
      (intervalIntegrable_comp_derivWithin_Ioi_of_mem_spaceTimeTrialSpace ht hU_space ι
        (Set.Ioc_subset_Icc_self htHat))
  have hint : IntervalIntegrable (fun t ↦ spatialInner μ Ω (ι (φ t))
      (reactionLp μ Ω ι f (U t) t - ι (derivWithin U (Set.Ioi t) t))) volume 0 tHat := by
    simpa only [spatialInner_sub_right] using hf_int.sub hUt_int
  exact standard_error_rep_of_weak_adjoint μ Ω htHat hu_cont hu_weak hU_cont hU_deriv hφ_adj
    hu_mem hU_mem hsec_mem hC1 hint

/-- Strong-adjoint specialization of `standard_error_rep` on `spaceTimeTrialSpace`. -/
theorem standard_error_rep_spaceTimeTrialSpace (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
    {L₁_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    {L_adj : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)} {f : F → E → ℝ → F} {V_s : Submodule ℝ W}
    {q_t N_t : ℕ} {t_mesh : Fin (N_t + 1) → ℝ} {τ : Fin N_t → Fin (q_t + 1) → ℝ}
    {T tHat : ℝ} {u u_t U φ φ_t : ℝ → W} {ψ : Lp F 2 (μ.restrict Ω)}
    (hadj₁ : HasFormalAdjoint μ Ω ι L₁ L₁_adj) (hsplit_adj : HasOperatorSplit μ Ω L₂ L₁_adj L_adj)
    (ht : Order.IsStrictIntervalSubdivision t_mesh 0 T) (htHat : tHat ∈ Set.Ioc 0 T)
    (hu_cont : ContinuousOn (fun t ↦ ι (u t)) (Set.Icc 0 tHat))
    (hu_weak : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hU_space : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ)
    (hφ_strong : HasStrongAdjointForm μ Ω ι L_adj f tHat u U φ φ_t ψ)
    (hu_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ f (ι (u t) x) x t) 2 (μ.restrict Ω))
    (hU_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ f (ι (U t) x) x t) 2 (μ.restrict Ω))
    (hsec_mem : ∀ t ∈ Set.Ioo 0 tHat, MemLp (fun x ↦ (secantPointwiseOp f (ι (u t) x)
      (ι (U t) x) x t).adjoint (ι (φ t) x)) 2 (μ.restrict Ω))
    (hC1 : ∀ t ∈ Set.Ioo 0 tHat, ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t))
    (hf_int : IntervalIntegrable
      (fun t ↦ spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t)) volume 0 tHat) :
    spatialInner μ Ω ψ (ι (u tHat - U tHat)) =
      spatialInner μ Ω (ι (φ 0)) (ι (u 0 - U 0)) +
        (∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (ι (φ t))
          (reactionLp μ Ω ι f (U t) t - ι (derivWithin U (Set.Ioi t) t))) -
        ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t)) :=
  standard_error_rep_of_weak_adjoint_spaceTimeTrialSpace μ Ω ht htHat hu_cont hu_weak hU_space
    (hasWeakAdjointForm_of_hasStrongAdjointForm μ Ω hadj₁ hsplit_adj hφ_strong)
    hu_mem hU_mem hsec_mem hC1 hf_int

end StandardErrorRepTrial

/-! ### 3. Computable Error Estimate and Three Adjoint Problems (`\S 3.3`) -/

section ComputableEstimate

variable {E F G W : Type*} [MeasurableSpace E] [TopologicalSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Right-hand side of Theorem 3.2, Eq. (22) representing `(ψ, e(tHat))` via `φ`. -/
def adjointFunctionalRep (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (tHat : ℝ) (u U φ : ℝ → W)
    (U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)) : ℝ :=
  spatialInner μ Ω (ι (φ 0)) (ι (u 0 - U 0)) +
    (∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t - U_t_lp t)) -
    ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t))

theorem adjointFunctionalRep_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (tHat : ℝ) (u U φ : ℝ → W)
    (U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)) :
    adjointFunctionalRep μ Ω ι L₁ L₂ f tHat u U φ U_t_lp =
      spatialInner μ Ω (ι (φ 0)) (ι (u 0 - U 0)) + (∫ t in (0 : ℝ)..tHat,
        spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t - U_t_lp t)) -
        ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t)) := by rfl

/-- Computable space-time residual pairing (dropping `(ι(φ 0), ι(u 0 - U 0))`). -/
def computableAdjointResidual (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (tHat : ℝ) (U φ : ℝ → W) (U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)) : ℝ :=
  (∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t - U_t_lp t)) -
    ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t))

theorem computableAdjointResidual_def (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (tHat : ℝ) (U φ : ℝ → W) (U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)) :
    computableAdjointResidual μ Ω ι L₁ L₂ f tHat U φ U_t_lp =
      (∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (ι (φ t)) (reactionLp μ Ω ι f (U t) t - U_t_lp t)) -
        ∫ t in (0 : ℝ)..tHat, spatialInner μ Ω (L₂ (φ t)) (L₁ (U t)) := by rfl

/-- When `ι (u 0) = ι (U 0)`, `adjointFunctionalRep` equals `computableAdjointResidual`. -/
theorem adjointFunctionalRep_eq_computableAdjointResidual_of_init_eq (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (tHat : ℝ) {u U φ : ℝ → W} {U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)}
    (h0 : ι (u 0) = ι (U 0)) :
    adjointFunctionalRep μ Ω ι L₁ L₂ f tHat u U φ U_t_lp =
      computableAdjointResidual μ Ω ι L₁ L₂ f tHat U φ U_t_lp := by
  rw [adjointFunctionalRep_def, computableAdjointResidual_def, ι.map_sub, h0, sub_self,
    spatialInner_zero_right, zero_add]

@[simp, grind =]
theorem adjointFunctionalRep_zero_adjoint (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (tHat : ℝ) (u U : ℝ → W) (U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)) :
    adjointFunctionalRep μ Ω ι L₁ L₂ f tHat u U 0 U_t_lp = 0 := by simp [adjointFunctionalRep_def]

@[simp, grind =]
theorem computableAdjointResidual_zero_adjoint (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (tHat : ℝ) (U : ℝ → W) (U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)) :
    computableAdjointResidual μ Ω ι L₁ L₂ f tHat U 0 U_t_lp = 0 := by
  simp [computableAdjointResidual_def]

/-- First adjoint terminal condition `ψ⁽¹⁾ = ι w` for estimating `(w, e(t_c))`. -/
def firstAdjointInit (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (w : W) : Lp F 2 (μ.restrict Ω) := ι w

theorem firstAdjointInit_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (w : W) : firstAdjointInit μ Ω ι w = ι w := by rfl

/-- Second adjoint terminal condition `ψ⁽²⁾ = L^* w` for estimating `(L₂ w, L₁ e(t_c))`. -/
def secondAdjointInit (μ : Measure E) (Ω : Opens E) (L_adj : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω))
    (w : W) (hw : w ∈ L_adj.domain) : Lp F 2 (μ.restrict Ω) := L_adj ⟨w, hw⟩

theorem secondAdjointInit_def (μ : Measure E) (Ω : Opens E)
    (L_adj : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) (w : W) (hw : w ∈ L_adj.domain) :
    secondAdjointInit μ Ω L_adj w hw = L_adj ⟨w, hw⟩ := by rfl

/-- Computable denominator `\widehat{D}(U, t_c) = (L₂ w, L₁ U(t_c)) - (w, f(U, ·, t_c)) -
ℰ₃ + ℰ₂`. -/
def computableErrorDenom (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (w : W) (U : ℝ → W)
    (t_c ℰ₂ ℰ₃ : ℝ) : ℝ :=
  spatialInner μ Ω (L₂ w) (L₁ (U t_c)) -
    spatialInner μ Ω (ι w) (reactionLp μ Ω ι f (U t_c) t_c) - ℰ₃ + ℰ₂

theorem computableErrorDenom_def (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (w : W) (U : ℝ → W) (t_c ℰ₂ ℰ₃ : ℝ) :
    computableErrorDenom μ Ω ι L₁ L₂ f w U t_c ℰ₂ ℰ₃ = spatialInner μ Ω (L₂ w) (L₁ (U t_c)) -
      spatialInner μ Ω (ι w) (reactionLp μ Ω ι f (U t_c) t_c) - ℰ₃ + ℰ₂ := by rfl

/-- Computable QoI error estimate `ν = ℰ₁ / \widehat{D}`. -/
def computableQoIEstimate (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (w : W) (U : ℝ → W)
    (t_c ℰ₁ ℰ₂ ℰ₃ : ℝ) : ℝ := ℰ₁ / computableErrorDenom μ Ω ι L₁ L₂ f w U t_c ℰ₂ ℰ₃

theorem computableQoIEstimate_def (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (w : W) (U : ℝ → W) (t_c ℰ₁ ℰ₂ ℰ₃ : ℝ) :
    computableQoIEstimate μ Ω ι L₁ L₂ f w U t_c ℰ₁ ℰ₂ ℰ₃ =
      ℰ₁ / computableErrorDenom μ Ω ι L₁ L₂ f w U t_c ℰ₂ ℰ₃ := by rfl

section CompleteF

variable [CompleteSpace F]

/-- Third adjoint terminal condition `ψ⁽³⁾ = ∇_u f^⊤(U(t_c), ·, t_c) w`. -/
def thirdAdjointInit (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (U_val w : W) (t_c : ℝ) : Lp F 2 (μ.restrict Ω) :=
  jacobianAdjointLp μ Ω ι f U_val (ι w) t_c

theorem thirdAdjointInit_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (U_val w : W) (t_c : ℝ) :
    thirdAdjointInit μ Ω ι f U_val w t_c = jacobianAdjointLp μ Ω ι f U_val (ι w) t_c := by rfl

@[simp]
theorem thirdAdjointInit_of_state_indep (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (g : E → ℝ → F) (U_val w : W) (t_c : ℝ) :
    thirdAdjointInit μ Ω ι (fun _ ↦ g) U_val w t_c = 0 := by
  rw [thirdAdjointInit_def, jacobianAdjointLp_of_state_indep]

variable (μ : Measure E) (Ω : Opens E)
variable {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
variable {f : F → E → ℝ → F}

/-- First adjoint representation: `ℰ₁ = (ι w, ι(u(t_c) - U(t_c)))`. -/
theorem adjointEstimate_first {T t_c : ℝ} {w : W} {u u_t U φ₁ φ₁_t : ℝ → W}
    {U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)} (htc : t_c ∈ Set.Ioc 0 T)
    (hu_cont : ContinuousOn (fun t ↦ ι (u t)) (Set.Icc 0 t_c))
    (hu_weak : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hU_cont : ContinuousOn U (Set.Icc 0 t_c))
    (hU_deriv : ∀ t ∈ Set.Ioo 0 t_c, HasDerivWithinAt (fun s ↦ ι (U s)) (U_t_lp t) (Set.Ioi t) t)
    (hφ_adj : HasWeakAdjointForm μ Ω ι L₁ L₂ f t_c u U φ₁ φ₁_t (firstAdjointInit μ Ω ι w))
    (hu_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (ι (u t) x) x t) 2 (μ.restrict Ω))
    (hU_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (ι (U t) x) x t) 2 (μ.restrict Ω))
    (hsec_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ (secantPointwiseOp f (ι (u t) x)
      (ι (U t) x) x t).adjoint (ι (φ₁ t) x)) 2 (μ.restrict Ω))
    (hC1 : ∀ t ∈ Set.Ioo 0 t_c, ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t))
    (hint : IntervalIntegrable (fun t ↦ spatialInner μ Ω (ι (φ₁ t))
      (reactionLp μ Ω ι f (U t) t - U_t_lp t)) volume 0 t_c) :
    adjointFunctionalRep μ Ω ι L₁ L₂ f t_c u U φ₁ U_t_lp =
      spatialInner μ Ω (ι w) (ι (u t_c - U t_c)) := by
  rw [adjointFunctionalRep_def, ← firstAdjointInit_def μ Ω ι w]
  exact (standard_error_rep_of_weak_adjoint μ Ω htc hu_cont hu_weak hU_cont hU_deriv hφ_adj
    hu_mem hU_mem hsec_mem hC1 hint).symm

/-- Second adjoint representation: `ℰ₂ = (L^* w, ι(u(t_c) - U(t_c))) =
(L₂ w, L₁(u(t_c) - U(t_c)))`. -/
theorem adjointEstimate_second {L₁_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    {L_adj : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)} {T t_c : ℝ} {w : W} (hw_dom : w ∈ L_adj.domain)
    {u u_t U φ₂ φ₂_t : ℝ → W} {U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)}
    (hadj₁ : HasFormalAdjoint μ Ω ι L₁ L₁_adj) (hsplit_adj : HasOperatorSplit μ Ω L₂ L₁_adj L_adj)
    (htc : t_c ∈ Set.Ioc 0 T) (hu_cont : ContinuousOn (fun t ↦ ι (u t)) (Set.Icc 0 t_c))
    (hu_weak : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hU_cont : ContinuousOn U (Set.Icc 0 t_c))
    (hU_deriv : ∀ t ∈ Set.Ioo 0 t_c, HasDerivWithinAt (fun s ↦ ι (U s)) (U_t_lp t) (Set.Ioi t) t)
    (hφ_adj : HasWeakAdjointForm μ Ω ι L₁ L₂ f t_c u U φ₂ φ₂_t
      (secondAdjointInit μ Ω L_adj w hw_dom))
    (hu_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (ι (u t) x) x t) 2 (μ.restrict Ω))
    (hU_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (ι (U t) x) x t) 2 (μ.restrict Ω))
    (hsec_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ (secantPointwiseOp f (ι (u t) x)
      (ι (U t) x) x t).adjoint (ι (φ₂ t) x)) 2 (μ.restrict Ω))
    (hC1 : ∀ t ∈ Set.Ioo 0 t_c, ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t))
    (hint : IntervalIntegrable (fun t ↦ spatialInner μ Ω (ι (φ₂ t))
      (reactionLp μ Ω ι f (U t) t - U_t_lp t)) volume 0 t_c) :
    adjointFunctionalRep μ Ω ι L₁ L₂ f t_c u U φ₂ U_t_lp =
      spatialInner μ Ω (L₂ w) (L₁ (u t_c - U t_c)) := by
  have hrep := (standard_error_rep_of_weak_adjoint μ Ω htc hu_cont hu_weak hU_cont hU_deriv hφ_adj
    hu_mem hU_mem hsec_mem hC1 hint).symm
  rw [adjointFunctionalRep_def, hrep, secondAdjointInit_def,
    hsplit_adj.inner_eq hadj₁ ⟨w, hw_dom⟩ (u t_c - U t_c)]

/-- Third adjoint representation: `ℰ₃ = (∇_u f^⊤(U(t_c), ·, t_c) w, ι(u(t_c) - U(t_c)))`. -/
theorem adjointEstimate_third {T t_c : ℝ} {w : W} {u u_t U φ₃ φ₃_t : ℝ → W}
    {U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)} (htc : t_c ∈ Set.Ioc 0 T)
    (hu_cont : ContinuousOn (fun t ↦ ι (u t)) (Set.Icc 0 t_c))
    (hu_weak : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hU_cont : ContinuousOn U (Set.Icc 0 t_c))
    (hU_deriv : ∀ t ∈ Set.Ioo 0 t_c, HasDerivWithinAt (fun s ↦ ι (U s)) (U_t_lp t) (Set.Ioi t) t)
    (hφ_adj : HasWeakAdjointForm μ Ω ι L₁ L₂ f t_c u U φ₃ φ₃_t
      (thirdAdjointInit μ Ω ι f (U t_c) w t_c))
    (hu_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (ι (u t) x) x t) 2 (μ.restrict Ω))
    (hU_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (ι (U t) x) x t) 2 (μ.restrict Ω))
    (hsec_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ (secantPointwiseOp f (ι (u t) x)
      (ι (U t) x) x t).adjoint (ι (φ₃ t) x)) 2 (μ.restrict Ω))
    (hC1 : ∀ t ∈ Set.Ioo 0 t_c, ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t))
    (hint : IntervalIntegrable (fun t ↦ spatialInner μ Ω (ι (φ₃ t))
      (reactionLp μ Ω ι f (U t) t - U_t_lp t)) volume 0 t_c) :
    adjointFunctionalRep μ Ω ι L₁ L₂ f t_c u U φ₃ U_t_lp =
      spatialInner μ Ω (jacobianAdjointLp μ Ω ι f (U t_c) (ι w) t_c) (ι (u t_c - U t_c)) := by
  rw [adjointFunctionalRep_def, ← thirdAdjointInit_def μ Ω ι f (U t_c) w t_c]
  exact (standard_error_rep_of_weak_adjoint μ Ω htc hu_cont hu_weak hU_cont hU_deriv hφ_adj
    hu_mem hU_mem hsec_mem hC1 hint).symm

/-- For state-independent reactions, `φ₃ = 0` solves the third adjoint PDE and yields `ℰ₃ = 0`. -/
theorem adjointEstimate_third_of_state_indep (g : E → ℝ → F) (t_c : ℝ) (w : W) (u U : ℝ → W)
    (U_t_lp : ℝ → Lp F 2 (μ.restrict Ω)) :
    HasWeakAdjointForm μ Ω ι L₁ L₂ (fun _ ↦ g) t_c u U 0 0
        (thirdAdjointInit μ Ω ι (fun _ ↦ g) (U t_c) w t_c) ∧
      adjointFunctionalRep μ Ω ι L₁ L₂ (fun _ ↦ g) t_c u U 0 U_t_lp = 0 :=
  ⟨⟨continuousOn_const, fun t _ ↦ by
      change HasFDerivWithinAt (0 : ℝ → W) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : W))
        (Set.Ioo 0 t_c) t
      rw [ContinuousLinearMap.smulRight_zero]
      exact hasFDerivWithinAt_const (0 : W) t (Set.Ioo 0 t_c),
    by rw [thirdAdjointInit_of_state_indep]; simp, fun t _ v ↦ by simp⟩,
    adjointFunctionalRep_zero_adjoint μ Ω ι L₁ L₂ _ t_c u U U_t_lp⟩

/-- When `ℰ₂` and `ℰ₃` match the exact adjoint pairings, `computableErrorDenom = errorRepDenom`.
-/
theorem computableErrorDenom_eq_errorRepDenom {w : W} {u U : ℝ → W} {t_c ℰ₂ ℰ₃ : ℝ}
    (h2 : ℰ₂ = spatialInner μ Ω (L₂ w) (L₁ (u t_c - U t_c)))
    (h3 : ℰ₃ = spatialInner μ Ω (jacobianAdjointLp μ Ω ι f (U t_c) (ι w) t_c) (ι (u t_c - U t_c))) :
    computableErrorDenom μ Ω ι L₁ L₂ f w U t_c ℰ₂ ℰ₃ = errorRepDenom μ Ω ι L₁ L₂ f w u U t_c := by
  rw [computableErrorDenom_def, errorRepDenom_def, h2, h3]

/-- Exactness of `computableQoIEstimate` when adjoint estimates are exact and `(w, R₁) =
(w, R₂) = 0`. -/
theorem computableQoIEstimate_eq_qoiError {R τ T : ℝ} {w : W} {u u_t U : ℝ → W}
    {ℰ₁ ℰ₂ ℰ₃ : ℝ} (hτ : 0 ≤ τ)
    (ht_t : thresholdTime (wQoI μ Ω ι w) u R τ T ∈ crossingSet (wQoI μ Ω ι w) u R τ T)
    (ht_c : thresholdTime (wQoI μ Ω ι w) U R τ T ∈ crossingSet (wQoI μ Ω ι w) U R τ T)
    (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hu_mem : MemLp (fun x ↦ f (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)) 2 (μ.restrict Ω))
    (hU_mem : MemLp (fun x ↦ f (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)) 2 (μ.restrict Ω))
    (hJ_mem : MemLp (fun x ↦ reactionJacobian f
      (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)
      (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
        U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x)) 2 (μ.restrict Ω))
    (hJadj_mem : MemLp (fun x ↦ (reactionJacobian f
      (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)).adjoint (ι w x)) 2 (μ.restrict Ω))
    (hdenom : errorRepDenom μ Ω ι L₁ L₂ f w u U (thresholdTime (wQoI μ Ω ι w) U R τ T) -
      spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f
        (u (thresholdTime (wQoI μ Ω ι w) U R τ T))
        (U (thresholdTime (wQoI μ Ω ι w) U R τ T))
        (thresholdTime (wQoI μ Ω ι w) U R τ T)) ≠ 0)
    (h1 : ℰ₁ = spatialInner μ Ω (ι w) (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
      U (thresholdTime (wQoI μ Ω ι w) U R τ T))))
    (h2 : ℰ₂ = spatialInner μ Ω (L₂ w) (L₁ (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
      U (thresholdTime (wQoI μ Ω ι w) U R τ T))))
    (h3 : ℰ₃ = spatialInner μ Ω (jacobianAdjointLp μ Ω ι f
      (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) (ι w)
      (thresholdTime (wQoI μ Ω ι w) U R τ T))
      (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
        U (thresholdTime (wQoI μ Ω ι w) U R τ T))))
    (hR1 : spatialInner μ Ω (ι w) (temporalTaylorRem ι u u_t
      (thresholdTime (wQoI μ Ω ι w) U R τ T)
      (thresholdTime (wQoI μ Ω ι w) u R τ T)) = 0)
    (hR2 : spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f
      (u (thresholdTime (wQoI μ Ω ι w) U R τ T))
      (U (thresholdTime (wQoI μ Ω ι w) U R τ T))
      (thresholdTime (wQoI μ Ω ι w) U R τ T)) = 0) :
    computableQoIEstimate μ Ω ι L₁ L₂ f w U (thresholdTime (wQoI μ Ω ι w) U R τ T) ℰ₁ ℰ₂ ℰ₃ =
      qoiError (thresholdTime (wQoI μ Ω ι w) u R τ T)
        (thresholdTime (wQoI μ Ω ι w) U R τ T) := by
  rw [computableQoIEstimate_def, computableErrorDenom_eq_errorRepDenom μ Ω h2 h3, h1,
    qoiError_eq_err_rep μ Ω hτ ht_t ht_c hw hu_mem hU_mem hJ_mem hJadj_mem hdenom,
    hR1, hR2, add_zero, sub_zero]

/-- Explicit truncation and adjoint-approximation discrepancy `e_Q - ν`. -/
theorem qoiError_sub_computableQoIEstimate {R τ T : ℝ} {w : W} {u u_t U : ℝ → W}
    {ℰ₁ ℰ₂ ℰ₃ : ℝ} (hτ : 0 ≤ τ)
    (ht_t : thresholdTime (wQoI μ Ω ι w) u R τ T ∈ crossingSet (wQoI μ Ω ι w) u R τ T)
    (ht_c : thresholdTime (wQoI μ Ω ι w) U R τ T ∈ crossingSet (wQoI μ Ω ι w) U R τ T)
    (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hu_mem : MemLp (fun x ↦ f (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)) 2 (μ.restrict Ω))
    (hU_mem : MemLp (fun x ↦ f (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)) 2 (μ.restrict Ω))
    (hJ_mem : MemLp (fun x ↦ reactionJacobian f
      (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)
      (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
        U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x)) 2 (μ.restrict Ω))
    (hJadj_mem : MemLp (fun x ↦ (reactionJacobian f
      (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)).adjoint (ι w x)) 2 (μ.restrict Ω))
    (hdenom : errorRepDenom μ Ω ι L₁ L₂ f w u U (thresholdTime (wQoI μ Ω ι w) U R τ T) -
      spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f
        (u (thresholdTime (wQoI μ Ω ι w) U R τ T))
        (U (thresholdTime (wQoI μ Ω ι w) U R τ T))
        (thresholdTime (wQoI μ Ω ι w) U R τ T)) ≠ 0)
    (hDhat : computableErrorDenom μ Ω ι L₁ L₂ f w U
      (thresholdTime (wQoI μ Ω ι w) U R τ T) ℰ₂ ℰ₃ ≠ 0) :
    qoiError (thresholdTime (wQoI μ Ω ι w) u R τ T) (thresholdTime (wQoI μ Ω ι w) U R τ T) -
        computableQoIEstimate μ Ω ι L₁ L₂ f w U
          (thresholdTime (wQoI μ Ω ι w) U R τ T) ℰ₁ ℰ₂ ℰ₃ =
      (computableErrorDenom μ Ω ι L₁ L₂ f w U (thresholdTime (wQoI μ Ω ι w) U R τ T) ℰ₂ ℰ₃ *
          (spatialInner μ Ω (ι w) (temporalTaylorRem ι u u_t
            (thresholdTime (wQoI μ Ω ι w) U R τ T) (thresholdTime (wQoI μ Ω ι w) u R τ T)) +
            (spatialInner μ Ω (ι w) (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
              U (thresholdTime (wQoI μ Ω ι w) U R τ T))) - ℰ₁)) +
          ℰ₁ * (computableErrorDenom μ Ω ι L₁ L₂ f w U
              (thresholdTime (wQoI μ Ω ι w) U R τ T) ℰ₂ ℰ₃ -
            errorRepDenom μ Ω ι L₁ L₂ f w u U (thresholdTime (wQoI μ Ω ι w) U R τ T) +
            spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f
              (u (thresholdTime (wQoI μ Ω ι w) U R τ T))
              (U (thresholdTime (wQoI μ Ω ι w) U R τ T))
              (thresholdTime (wQoI μ Ω ι w) U R τ T)))) /
        (computableErrorDenom μ Ω ι L₁ L₂ f w U (thresholdTime (wQoI μ Ω ι w) U R τ T) ℰ₂ ℰ₃ *
          (errorRepDenom μ Ω ι L₁ L₂ f w u U (thresholdTime (wQoI μ Ω ι w) U R τ T) -
            spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f
              (u (thresholdTime (wQoI μ Ω ι w) U R τ T))
              (U (thresholdTime (wQoI μ Ω ι w) U R τ T))
              (thresholdTime (wQoI μ Ω ι w) U R τ T)))) := by
  set t_t := thresholdTime (wQoI μ Ω ι w) u R τ T
  set t_c := thresholdTime (wQoI μ Ω ι w) U R τ T
  set D := errorRepDenom μ Ω ι L₁ L₂ f w u U t_c
  set Dhat := computableErrorDenom μ Ω ι L₁ L₂ f w U t_c ℰ₂ ℰ₃
  set r₁ := spatialInner μ Ω (ι w) (temporalTaylorRem ι u u_t t_c t_t)
  set r₂ := spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f (u t_c) (U t_c) t_c)
  have h1 : D - r₂ ≠ 0 := hdenom
  have h2 : Dhat ≠ 0 := hDhat
  rw [qoiError_eq_err_rep μ Ω hτ ht_t ht_c hw hu_mem hU_mem hJ_mem hJadj_mem hdenom,
    computableQoIEstimate_def]
  change (spatialInner μ Ω (ι w) (ι (u t_c - U t_c)) + r₁) / (D - r₂) - ℰ₁ / Dhat = _
  field_simp [h1, h2]
  ring

end CompleteF

end ComputableEstimate

/-! ### 4. Concrete `Lp` Witnesses on `Ω = (0, 1)` (Remark 2 and Joint Non-Vacuity) -/

section Witnesses

private abbrev witnessUnitIoo : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

private noncomputable abbrev errUnitOne :
    Lp ℝ 2 (volume.restrict (witnessUnitIoo : Set ℝ)) :=
  Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)

private theorem lp_errUnitOne_inner : ⟪errUnitOne, errUnitOne⟫_ℝ = 1 := by
  have hconst : errUnitOne = indicatorConstLp 2 MeasurableSet.univ
      (measure_ne_top (volume.restrict (Set.Ioo (0 : ℝ) 1)) _) (1 : ℝ) := by
    simpa only [errUnitOne] using (indicatorConstLp_univ (p := 2)
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)).symm
  rw [hconst, MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    MeasurableSet.univ MeasurableSet.univ]
  simp only [Set.inter_self, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

private theorem errUnitOne_smul_ae (c : ℝ) :
    ((c • errUnitOne : Lp ℝ 2 (volume.restrict (witnessUnitIoo : Set ℝ))) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ c := by
  filter_upwards [Lp.coeFn_smul c errUnitOne,
    Lp.coeFn_const (p := 2) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (c := (1 : ℝ))]
    with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, Function.const_apply, smul_eq_mul, mul_one]

private theorem memLp_unit_of_ae {g : ℝ → ℝ} (c : ℝ)
    (h : g =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ c) :
    MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (memLp_const c).ae_eq h.symm

private theorem errUnitOne_dite_eq {g : ℝ → ℝ} (c : ℝ)
    (h : g =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ c) :
    (by classical exact (if hm : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) then
        hm.toLp g else 0) : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) = c • errUnitOne := by
  apply Lp.ext
  filter_upwards [dite_toLp_coeFn (memLp_unit_of_ae c h), h, errUnitOne_smul_ae c]
    with x h1 h2 h3
  rw [h1, h2, h3]

private theorem hasDerivAt_real_smul_lp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : ℝ → ℝ} {c' t : ℝ} (hc : HasDerivAt c c' t) (w : H) :
    HasDerivAt (fun s ↦ c s • w) (c' • w) t := by simpa only [one_smul] using hc.smul_const w

private theorem memLp_continuous_Ioo {H : Type*} [NormedAddCommGroup H]
    {a b : ℝ} {u : ℝ → H} (hc : ContinuousOn u (Set.Icc a b)) :
    MemLp u 2 (volume.restrict (Set.Ioo a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact MemLp.of_eNorm_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ENNReal.ofReal_ne_top ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC t (Ioo_subset_Icc_self ht)))

private theorem unit_quad_jac (x t z : ℝ) :
    reactionJacobian (fun z (_ : ℝ) t ↦ z ^ 2 + (1 + t - t ^ 2)) z x t =
      (2 * z) • ContinuousLinearMap.id ℝ ℝ := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 + (1 + t - t ^ 2)) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const (1 + t - t ^ 2)
  rw [reactionJacobian_def, hd.hasFDerivAt.fderiv]
  ext
  simp

private theorem unit_quad_sec_adj (u_x U_x x t : ℝ) :
    (secantPointwiseOp (fun z (_ : ℝ) t ↦ z ^ 2 + (1 + t - t ^ 2)) u_x U_x x t).adjoint =
      (u_x + U_x) • ContinuousLinearMap.id ℝ ℝ := by
  rw [secantPointwiseOp_def]
  have h_eq : (fun s : ℝ ↦ reactionJacobian (fun z (_ : ℝ) t ↦ z ^ 2 + (1 + t - t ^ 2))
      (s • u_x + (1 - s) • U_x) x t) =
      fun s : ℝ ↦ (2 * (s * u_x + (1 - s) * U_x)) • ContinuousLinearMap.id ℝ ℝ := by
    ext s
    simp only [unit_quad_jac, smul_eq_mul]
  rw [h_eq, intervalIntegral.integral_smul_const, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
    starRingEnd_apply, star_trivial]
  congr 1
  have hlin : (fun s : ℝ ↦ 2 * (s * u_x + (1 - s) * U_x)) =
      fun s ↦ (2 * (u_x - U_x)) * s + 2 * U_x := by ext s; ring
  have hc1 : IntervalIntegrable (fun s : ℝ ↦ (2 * (u_x - U_x)) * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  rw [hlin, intervalIntegral.integral_add hc1 intervalIntegrable_const,
    show (fun s : ℝ ↦ (2 * (u_x - U_x)) * s) = fun s ↦ (2 * (u_x - U_x)) * id s from rfl,
    intervalIntegral.integral_const_mul, show (id : ℝ → ℝ) = fun s ↦ s from rfl,
    intervalIntegral_id_zero_one, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem thresholdTime_affine_unit {G : (ℝ → Lp ℝ 2 (volume.restrict (witnessUnitIoo :
    Set ℝ))) → ℝ → ℝ} {U : ℝ → Lp ℝ 2 (volume.restrict (witnessUnitIoo : Set ℝ))}
    {R τ T t₀ a b : ℝ} (hG : ∀ t : ℝ, G U t = a * t + b) (ha : 0 < a) (h1 : τ < t₀)
    (h2 : t₀ ≤ T) (h3 : a * t₀ + b = R) : thresholdTime G U R τ T = t₀ := by
  have hm : t₀ ∈ crossingSet G U R τ T := (mem_crossingSet_iff _ _ _ _ _ _).mpr ⟨h1, h2, by
    rw [hG, h3]⟩
  refine le_antisymm (thresholdTime_le_of_mem hm) ?_
  exact le_thresholdTime_of_nonempty ⟨t₀, hm⟩ fun t ht ↦ by
    have hGt := ((mem_crossingSet_iff _ _ _ _ _ _).mp ht).2.2
    rw [hG] at hGt
    nlinarith

/-- Concrete `Lp` witness for Remark 2 on `Ω = (0, 1)`: the first crossing of `U` (`t_c = 5π/6`)
matches the second crossing of `u` (`π / 6 < 5π / 6`), so `U(t_c) = u(t_c)` makes `ν = 0`
despite `e_Q = -2π / 3 ≠ 0` (`ρ_eff = 0`). -/
theorem exists_event_index_mismatch_witness :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let W := Lp ℝ 2 (volume.restrict (Ω : Set ℝ))
    let ι : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
    let L₁ : W →L[ℝ] W := 0
    let L₂ : W →L[ℝ] W := 0
    let w : W := Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)
    let u : ℝ → W := fun t ↦ (Real.sin t) • w
    let u_t : ℝ → W := fun t ↦ (Real.cos t) • w
    let U : ℝ → W := fun t ↦ (t - 5 * Real.pi / 6 + 1 / 2) • w
    let f₀ : ℝ → W := fun t ↦ (Real.cos t) • w
    let t_t₁ := thresholdTime (wQoI volume Ω ι w) u (1 / 2) 0 Real.pi
    let t_t₂ := thresholdTime (wQoI volume Ω ι w) u (1 / 2) (Real.pi / 6) Real.pi
    let t_c₁ := thresholdTime (wQoI volume Ω ι w) U (1 / 2) 0 Real.pi
    HasWeakTimeEvoForm volume Ω ι L₁ L₂ Real.pi u u_t (fun _ t ↦ f₀ t) ∧
      t_t₁ = Real.pi / 6 ∧ t_t₂ = 5 * Real.pi / 6 ∧ t_c₁ = 5 * Real.pi / 6 ∧
      |t_c₁ - t_t₂| < |t_c₁ - t_t₁| ∧ qoiError t_t₁ t_c₁ = -2 * Real.pi / 3 ∧
      computableQoIEstimate volume Ω ι L₁ L₂ (fun _ x t ↦ f₀ t x) w U t_c₁
          (spatialInner volume Ω (ι w) (ι (u t_c₁ - U t_c₁))) 0 0 = 0 ∧
      effectivityRatio (computableQoIEstimate volume Ω ι L₁ L₂ (fun _ x t ↦ f₀ t x) w U t_c₁
          (spatialInner volume Ω (ι w) (ι (u t_c₁ - U t_c₁))) 0 0)
        (qoiError t_t₁ t_c₁) = 0 := by
  intro Ω W ι L₁ L₂ w u u_t U f₀ t_t₁ t_t₂ t_c₁
  have hw_sq : ⟪w, w⟫_ℝ = 1 := lp_errUnitOne_inner
  have hm := thresholdTime_multi_event_lp_witness
  have htt1 : t_t₁ = Real.pi / 6 := by
    dsimp only [t_t₁]
    rw [show wQoI volume Ω ι w = linearQoI w from funext₂ fun _ _ ↦ by rw [wQoI_def]; rfl]
    exact hm.1
  have htt2 : t_t₂ = 5 * Real.pi / 6 := by
    dsimp only [t_t₂]
    rw [show wQoI volume Ω ι w = linearQoI w from funext₂ fun _ _ ↦ by rw [wQoI_def]; rfl]
    exact hm.2.1
  have hwQoI_U : ∀ t : ℝ, wQoI volume Ω ι w U t = 1 * t + (-5 * Real.pi / 6 + 1 / 2) := fun t ↦ by
    rw [wQoI_eq_spatialInner, spatialInner_def]
    dsimp [ι, U]
    rw [inner_smul_right, hw_sq]
    ring
  have hpi := Real.pi_pos
  have htc1 : t_c₁ = 5 * Real.pi / 6 :=
    thresholdTime_affine_unit hwQoI_U zero_lt_one (by linarith) (by linarith) (by ring)
  have he_tc : u t_c₁ = U t_c₁ := by
    simp only [u, U, htc1, show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
    congr 1
    ring
  have hest : computableQoIEstimate volume Ω ι L₁ L₂ (fun _ x t ↦ f₀ t x) w U t_c₁
      (spatialInner volume Ω (ι w) (ι (u t_c₁ - U t_c₁))) 0 0 = 0 := by
    rw [computableQoIEstimate_def, he_tc, sub_self, map_zero, spatialInner_zero_right, zero_div]
  refine ⟨(hasWeakTimeEvoForm_iff volume Ω ι L₁ L₂ Real.pi u u_t (fun _ t ↦ f₀ t)).mpr
      ⟨memLp_continuous_Ioo (Real.continuous_sin.smul continuous_const).continuousOn,
      fun t _ ↦ (hasDerivAt_real_smul_lp (Real.hasDerivAt_sin t) w).hasDerivWithinAt,
      fun t _ v ↦ by simp [ι, L₁, L₂, u_t, f₀]⟩, htt1, htt2, htc1,
    by rw [htc1, htt2, htt1, sub_self, abs_zero]; exact abs_pos.mpr (by linarith),
    by rw [qoiError_def, htt1, htc1]; ring, hest, by rw [effectivityRatio_def, hest, zero_div]⟩

/-- Non-vacuity witness on `Ω = (0, 1)` for the nonlinear reaction `f(z, x, t) = z ^ 2 + (1 + t -
t ^ 2)` and nontrivial operators `L₁ = L₂ = id`, verifying `qoiError_eq_err_rep` and
`standard_error_rep` jointly. -/
theorem qoiError_and_standard_error_rep_nonlinear_witness :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let W := Lp ℝ 2 (volume.restrict (Ω : Set ℝ))
    let ι : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
    let L₁ : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
    let L₂ : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
    let L_adj : W →ₗ.[ℝ] W := (LinearMap.id : W →ₗ[ℝ] W).toPMap ⊤
    let w : W := Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)
    let f : ℝ → ℝ → ℝ → ℝ := fun z _ t ↦ z ^ 2 + (1 + t - t ^ 2)
    let u : ℝ → W := fun t ↦ t • w
    let u_t : ℝ → W := fun _ ↦ w
    let U : ℝ → W := fun t ↦ ((1 / 2) * t) • w
    let U_t_lp : ℝ → W := fun _ ↦ (1 / 2 : ℝ) • w
    let a : ℝ → ℝ := fun t ↦ Real.exp ((t - 1) - (3 / 4) * (t ^ 2 - 1))
    let φ : ℝ → W := fun t ↦ a t • w
    let φ_t : ℝ → W := fun t ↦ ((1 - (3 / 2) * t) * a t) • w
    let t_t := thresholdTime (wQoI volume Ω ι w) u (1 / 2) 0 2
    let t_c := thresholdTime (wQoI volume Ω ι w) U (1 / 2) 0 2
    HasWeakTimeEvoForm volume Ω ι L₁ L₂ 2 u u_t (reactionLp volume Ω ι f) ∧
      HasStrongAdjointForm volume Ω ι L_adj f t_c u U φ φ_t (ι w) ∧ t_t = 1 / 2 ∧ t_c = 1 ∧
      spatialInner volume Ω (ι w) (reactionTaylorRem volume Ω ι f (u t_c) (U t_c) t_c) = 1 / 4 ∧
      errorRepDenom volume Ω ι L₁ L₂ f w u U t_c -
        spatialInner volume Ω (ι w) (reactionTaylorRem volume Ω ι f (u t_c) (U t_c) t_c) = -1 ∧
      qoiError t_t t_c = (spatialInner volume Ω (ι w) (ι (u t_c - U t_c)) +
            spatialInner volume Ω (ι w) (temporalTaylorRem ι u u_t t_c t_t)) /
          (errorRepDenom volume Ω ι L₁ L₂ f w u U t_c -
            spatialInner volume Ω (ι w) (reactionTaylorRem volume Ω ι f (u t_c) (U t_c) t_c)) ∧
      spatialInner volume Ω (ι w) (ι (u t_c - U t_c)) =
        adjointFunctionalRep volume Ω ι L₁ L₂ f t_c u U φ U_t_lp := by
  intro Ω W ι L₁ L₂ L_adj w f u u_t U U_t_lp a φ φ_t t_t t_c
  let ν := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hw_sq : ⟪w, w⟫_ℝ = 1 := lp_errUnitOne_inner
  have hsmul_ae : ∀ c : ℝ, ((c • w : W) : ℝ → ℝ) =ᵐ[ν] fun _ ↦ c := errUnitOne_smul_ae
  have hw_ae : (w : ℝ → ℝ) =ᵐ[ν] fun _ ↦ 1 := by simpa only [one_smul] using hsmul_ae 1
  have hreact_smul : ∀ c t : ℝ, reactionLp volume Ω ι f (c • w) t = (c ^ 2 + (1 + t - t ^ 2)) • w :=
    fun c t ↦ by
      rw [reactionLp_def]
      exact errUnitOne_dite_eq _ ((hsmul_ae c).mono fun x hx ↦ by
        dsimp only [f, ι, ContinuousLinearMap.id_apply]
        rw [hx])
  have hjac_adj_eval : ∀ z x t : ℝ,
      (reactionJacobian f z x t).adjoint = (2 * z) • ContinuousLinearMap.id ℝ ℝ := fun z x t ↦ by
    rw [unit_quad_jac, map_smulₛₗ, ContinuousLinearMap.adjoint_id, starRingEnd_apply, star_trivial]
  have hjac_adj_smul : ∀ c1 c2 t : ℝ,
      jacobianAdjointLp volume Ω ι f (c1 • w) (c2 • w) t = (2 * c1 * c2) • w := fun c1 c2 t ↦ by
    rw [jacobianAdjointLp_def]
    exact errUnitOne_dite_eq _ (by
      filter_upwards [hsmul_ae c1, hsmul_ae c2] with x hx1 hx2
      dsimp only [ι, ContinuousLinearMap.id_apply]
      rw [hx1, hx2, hjac_adj_eval, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        mul_assoc])
  have hsec_adj_smul : ∀ c1 c2 c3 t : ℝ,
      secantAdjointLp volume Ω ι f (c1 • w) (c2 • w) (c3 • w) t = ((c1 + c2) * c3) • w :=
    fun c1 c2 c3 t ↦ by
      rw [secantAdjointLp_def]
      exact errUnitOne_dite_eq _ (by
        filter_upwards [hsmul_ae c1, hsmul_ae c2, hsmul_ae c3] with x hx1 hx2 hx3
        dsimp only [f, ι, ContinuousLinearMap.id_apply]
        rw [hx1, hx2, hx3, unit_quad_sec_adj, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul])
  have hwQoI_u : ∀ t : ℝ, wQoI volume Ω ι w u t = 1 * t + 0 := fun t ↦ by
    rw [wQoI_eq_spatialInner, spatialInner_def]
    dsimp [ι, u]
    rw [inner_smul_right, hw_sq]
    ring
  have hwQoI_U : ∀ t : ℝ, wQoI volume Ω ι w U t = (1 / 2) * t + 0 := fun t ↦ by
    rw [wQoI_eq_spatialInner, spatialInner_def]
    dsimp [ι, U]
    rw [inner_smul_right, hw_sq]
    ring
  have htt : t_t = 1 / 2 :=
    thresholdTime_affine_unit hwQoI_u zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  have htc : t_c = 1 :=
    thresholdTime_affine_unit hwQoI_U (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu_weak : HasWeakTimeEvoForm volume Ω ι L₁ L₂ 2 u u_t (reactionLp volume Ω ι f) :=
    (hasWeakTimeEvoForm_iff volume Ω ι L₁ L₂ 2 u u_t (reactionLp volume Ω ι f)).mpr
      ⟨memLp_continuous_Ioo (continuous_id.smul continuous_const).continuousOn,
      fun t _ ↦ by
        simpa [u, u_t] using (hasDerivAt_real_smul_lp (hasDerivAt_id t) w).hasDerivWithinAt,
      fun t _ v ↦ by
        simp only [ι, L₁, L₂, ContinuousLinearMap.id_apply, u, u_t]
        rw [hreact_smul t t, ← spatialInner_add_left]
        congr 2
        conv_lhs => lhs; rw [← one_smul ℝ w]
        rw [← add_smul]
        congr 1
        ring⟩
  have ha_deriv : ∀ t : ℝ, HasDerivAt a ((1 - (3 / 2) * t) * a t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ (s - 1) - (3 / 4) * (s ^ 2 - 1)) (1 - (3 / 2) * t) t :=
      (((hasDerivAt_id t).sub_const 1).fun_sub
        (((hasDerivAt_pow 2 t).sub_const 1).const_mul (3 / 4 : ℝ))).congr_deriv (by ring)
    simpa only [a, mul_comm] using hexp.exp
  have ha_cont : Continuous a := Real.continuous_exp.comp
    ((continuous_id.sub continuous_const).sub
      (continuous_const.mul ((continuous_pow 2).sub continuous_const)))
  have hφ_strong : HasStrongAdjointForm volume Ω ι L_adj f t_c u U φ φ_t (ι w) :=
    ⟨(ha_cont.smul continuous_const).continuousOn,
      fun t _ ↦ (hasDerivAt_real_smul_lp (ha_deriv t) w).hasDerivWithinAt,
      by simp [φ, a, htc, ι], fun t _ ↦ ⟨Submodule.mem_top, by
        change -(((1 - 3 / 2 * t) * a t) • w) + a t • w =
          secantAdjointLp volume Ω ι f (u t) (U t) (ι (φ t)) t
        rw [show ι (φ t) = a t • w from rfl, hsec_adj_smul, ← neg_smul, ← add_smul]
        congr 1
        ring⟩⟩
  have hu_mem_all : ∀ t : ℝ, MemLp (fun x ↦ f (ι (u t) x) x t) 2 ν := fun t ↦
    memLp_unit_of_ae (t ^ 2 + (1 + t - t ^ 2))
      ((hsmul_ae t).mono fun x hx ↦ by dsimp only [f, ι, ContinuousLinearMap.id_apply, u]; rw [hx])
  have hU_mem_all : ∀ t : ℝ, MemLp (fun x ↦ f (ι (U t) x) x t) 2 ν := fun t ↦
    memLp_unit_of_ae (((1 / 2) * t) ^ 2 + (1 + t - t ^ 2))
      ((hsmul_ae ((1 / 2) * t)).mono fun x hx ↦ by
        dsimp only [f, ι, ContinuousLinearMap.id_apply, U]; rw [hx])
  have hsub_tc : u t_c - U t_c = (1 / 2 : ℝ) • w := by
    simp only [u, U, htc]
    rw [← sub_smul]
    congr 1
    ring
  have hJ_mem_tc : MemLp (fun x ↦ reactionJacobian f (ι (U t_c) x) x t_c (ι (u t_c - U t_c) x))
      2 ν := memLp_unit_of_ae (1 / 2) (by
        rw [hsub_tc]
        exact (hsmul_ae (1 / 2)).mono fun x hx ↦ by
          dsimp only [ι, ContinuousLinearMap.id_apply, U]
          rw [htc, mul_one, unit_quad_jac, smul_apply, ContinuousLinearMap.id_apply,
            smul_eq_mul, hx]
          ring)
  have hJadj_mem_tc : MemLp (fun x ↦ (reactionJacobian f (ι (U t_c) x) x t_c).adjoint (ι w x))
      2 ν := memLp_unit_of_ae 1 (by
        filter_upwards [hsmul_ae (1 / 2), hw_ae] with x hx1 hx2
        dsimp only [ι, ContinuousLinearMap.id_apply, U]
        rw [htc, mul_one, hjac_adj_eval, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          hx1, hx2]
        ring)
  have hR2_eq : spatialInner volume Ω (ι w) (reactionTaylorRem volume Ω ι f (u t_c) (U t_c) t_c) =
      1 / 4 := by
    have hrem : reactionTaylorRem volume Ω ι f (u t_c) (U t_c) t_c = (1 / 4 : ℝ) • w := by
      rw [reactionTaylorRem_def]
      exact errUnitOne_dite_eq (1 / 4) (by
        rw [hsub_tc]
        filter_upwards [hw_ae, hsmul_ae (1 / 2)] with x hx1 hx2
        dsimp only [f, ι, ContinuousLinearMap.id_apply, u, U]
        rw [htc, one_smul, mul_one, unit_quad_jac, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, hx1, hx2]
        ring)
    rw [hrem, spatialInner_def]
    dsimp [ι]
    rw [inner_smul_right, hw_sq, mul_one]
  have hdenom_val : errorRepDenom volume Ω ι L₁ L₂ f w u U t_c -
      spatialInner volume Ω (ι w) (reactionTaylorRem volume Ω ι f (u t_c) (U t_c) t_c) = -1 := by
    rw [errorRepDenom_def, hR2_eq, hsub_tc, show U t_c = (1 / 2 : ℝ) • w by simp [U, htc],
      hreact_smul, show ι w = (1 : ℝ) • w by simp [ι], hjac_adj_smul]
    simp only [ι, L₁, ContinuousLinearMap.id_apply, htc, spatialInner_def, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, hw_sq]
    ring
  have hsec_mem : ∀ t ∈ Set.Ioo 0 t_c,
      MemLp (fun x ↦ (secantPointwiseOp f (ι (u t) x) (ι (U t) x) x t).adjoint (ι (φ t) x)) 2 ν :=
    fun t _ ↦ memLp_unit_of_ae ((t + (1 / 2) * t) * a t) (by
      filter_upwards [hsmul_ae t, hsmul_ae ((1 / 2) * t), hsmul_ae (a t)] with x hx1 hx2 hx3
      dsimp only [f, ι, ContinuousLinearMap.id_apply, u, U, φ]
      rw [hx1, hx2, hx3, unit_quad_sec_adj, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul])
  have hint : IntervalIntegrable
      (fun t ↦ spatialInner volume Ω (ι (φ t)) (reactionLp volume Ω ι f (U t) t - U_t_lp t))
      volume 0 t_c := by
    have hfn : (fun t ↦ spatialInner volume Ω (ι (φ t))
        (reactionLp volume Ω ι f (U t) t - U_t_lp t)) =
        fun t ↦ a t * (((1 / 2) * t) ^ 2 + (1 + t - t ^ 2) - 1 / 2) := by
      ext t
      simp only [U, φ, U_t_lp, hreact_smul, ι, ContinuousLinearMap.id_apply, ← sub_smul,
        spatialInner_def, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hw_sq]
      ring
    rw [hfn]
    exact (ha_cont.mul (((continuous_const.mul continuous_id).pow 2).add
      ((continuous_const.add continuous_id).sub (continuous_pow 2)) |>.sub
      continuous_const)).intervalIntegrable 0 t_c
  have hstd := standard_error_rep volume Ω (L₁_adj := L_adj)
    ((hasFormalAdjoint_iff volume Ω ι L₁ L_adj).mpr fun _ _ ↦ rfl)
    ((hasOperatorSplit_iff volume Ω L₂ L_adj L_adj).mpr fun _ ↦ ⟨trivial, rfl⟩)
    (show t_c ∈ Set.Ioc 0 2 by rw [htc]; exact ⟨by norm_num, by norm_num⟩)
    (ι.continuous.comp_continuousOn (continuous_id.smul continuous_const).continuousOn)
    hu_weak (continuous_const.mul continuous_id |>.smul continuous_const).continuousOn
    (fun t _ ↦ (hasDerivAt_real_smul_lp (c := fun s : ℝ ↦ (1 / 2 : ℝ) * s)
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (1 / 2 : ℝ))
      w).hasDerivWithinAt)
    hφ_strong (fun t _ ↦ hu_mem_all t) (fun t _ ↦ hU_mem_all t) hsec_mem
    (fun t _ ↦ Eventually.of_forall fun _ ↦ ((contDiff_id.pow 2).add contDiff_const).of_le le_top)
    hint
  have ht_t_mem : t_t ∈ crossingSet (wQoI volume Ω ι w) u (1 / 2) 0 2 :=
    (mem_crossingSet_iff _ _ _ _ _ _).mpr
      ⟨by rw [htt]; norm_num, by rw [htt]; norm_num, by rw [htt, hwQoI_u]; norm_num⟩
  have ht_c_mem : t_c ∈ crossingSet (wQoI volume Ω ι w) U (1 / 2) 0 2 :=
    (mem_crossingSet_iff _ _ _ _ _ _).mpr
      ⟨by rw [htc]; norm_num, by rw [htc]; norm_num, by rw [htc, hwQoI_U]; norm_num⟩
  exact ⟨hu_weak, hφ_strong, htt, htc, hR2_eq, hdenom_val,
    qoiError_eq_err_rep volume Ω le_rfl ht_t_mem ht_c_mem
      hu_weak (hu_mem_all t_c) (hU_mem_all t_c) hJ_mem_tc hJadj_mem_tc
      (by rw [hdenom_val]; norm_num),
    by rw [adjointFunctionalRep_def]; exact hstd⟩

end Witnesses

end Papers.arxiv_2111_09834

end
