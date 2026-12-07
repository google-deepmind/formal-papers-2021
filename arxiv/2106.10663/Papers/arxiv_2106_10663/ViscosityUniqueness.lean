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

public import Papers.arxiv_2106_10663.GeodesicMetric

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Crandall–Lions Comparison and Uniqueness for the Eikonal Equation

Comparison principle and uniqueness for coercive Crandall–Lions viscosity solutions of the
Dirichlet eikonal problem `H(x, Du) = 1` on `ℝ^d \ {y}`, `u(y) = -ω` (`\eqref{eq:gendist_HJ}` of
Camilli–Festa, `arXiv:2106.10663v3`) via the Kružkov transform `U(x) = 1 - exp(-(u(x) + ω))`
and quadratic variable doubling.

## Main declarations

* `eikonal_viscosity_comparison`: comparison principle `u ≤ v` between two `IsEikonalValueSol`
  solutions under `(L, δ)`-admissibility of the control field `C`.
* `eikonal_viscosity_unique`: uniqueness `u = fun x ↦ -ω + geodesicDist C y x` for every
  `IsEikonalValueSol C y ω u`.

## Source correspondence

Read against `Camilli_Festa_17_5_22.tex` (`arXiv:2106.10663v3`):

* Section 2 (`\label{sec:K_means}`, eq. `\eqref{eq:gendist_HJ}` and Proposition 2.2):
  `eikonal_viscosity_comparison`, `eikonal_viscosity_unique`.

## Formalization notes

None in the viscosity comparison and uniqueness argument formalized here.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section EikonalComparison

variable {d : ℕ}

private lemma hasFDerivAt_half_mul_dist_sq_left
    (z₀ x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (r / 2) * dist x z₀ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (r • (x₀ - z₀))) x₀ := by
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x - z₀)
      (ContinuousLinearMap.id ℝ _) x₀ :=
    (hasFDerivAt_id x₀).sub_const z₀
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - z₀‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • (x₀ - z₀))) x₀ := by
    have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - z₀‖ ^ 2)
        ((isBoundedBilinearMap_inner (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin d))).deriv (x₀ - z₀, x₀ - z₀) ∘L
          ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) x₀ := by
      simpa only [Function.comp_def, real_inner_self_eq_norm_sq] using
        (isBoundedBilinearMap_inner (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt (x₀ - z₀, x₀ - z₀) |>.comp x₀
          (hsub.prodMk hsub)
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
      InnerProductSpace.toDual_apply_apply]
    rw [real_inner_smul_left, real_inner_comm w]
    ring
  have hscaled := hsq.const_mul (r / 2)
  have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ (r / 2) * dist x z₀ ^ 2) =
      fun x ↦ (r / 2) * ‖x - z₀‖ ^ 2 := by
    ext x
    rw [dist_eq_norm]
  rw [hcongr]
  refine hscaled.congr_fderiv ?_
  ext w
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  ring

private lemma hasFDerivAt_neg_half_mul_dist_sq_right
    (x₀ z₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ -((r / 2) * dist x₀ z ^ 2))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (r • (x₀ - z₀))) z₀ := by
  have h1 := (hasFDerivAt_half_mul_dist_sq_left x₀ z₀ r).neg
  have hcongr : (fun z : EuclideanSpace ℝ (Fin d) ↦ -((r / 2) * dist x₀ z ^ 2)) =
      fun z ↦ -((r / 2) * dist z x₀ ^ 2) := by
    ext z
    rw [dist_comm]
  rw [hcongr]
  refine h1.congr_fderiv ?_
  ext w
  simp only [neg_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, inner_sub_left]
  ring

private lemma kruzkov_subsol_bound
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (ω : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sub : IsHJViscositySubsolOn (supportHamiltonian C) Set.univ u)
    (xr zr : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (hloc : ∀ᶠ x' in 𝓝 xr,
      (1 - Real.exp (-(u x' + ω))) - (r / 2) * dist x' zr ^ 2 ≤
        (1 - Real.exp (-(u xr + ω))) - (r / 2) * dist xr zr ^ 2) :
    supportHamiltonian C xr (r • (xr - zr)) ≤ Real.exp (-(u xr + ω)) := by
  let pr : EuclideanSpace ℝ (Fin d) := r • (xr - zr)
  let c₀ : ℝ := (1 - Real.exp (-(u xr + ω))) - (r / 2) * dist xr zr ^ 2
  let Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x' ↦ c₀ + (r / 2) * dist x' zr ^ 2
  have hΦ₀_cont : Continuous Φ₀ := by
    dsimp only [Φ₀]
    fun_prop
  have h1Φ₀_at : 1 - Φ₀ xr = Real.exp (-(u xr + ω)) := by
    dsimp only [Φ₀, c₀]
    ring
  have h1Φ₀_pos : 0 < 1 - Φ₀ xr := by
    rw [h1Φ₀_at]
    exact Real.exp_pos _
  have hΦ₀_deriv : HasFDerivAt Φ₀ (InnerProductSpace.toDual ℝ _ pr) xr := by
    simpa only [Φ₀] using (hasFDerivAt_half_mul_dist_sq_left zr xr r).const_add c₀
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x' ↦ -Real.log (1 - Φ₀ x') - ω
  have hφ_deriv : HasFDerivAt φ
      (InnerProductSpace.toDual ℝ _ ((1 - Φ₀ xr)⁻¹ • pr)) xr := by
    have hsub : HasFDerivAt (fun x' ↦ 1 - Φ₀ x') (-InnerProductSpace.toDual ℝ _ pr) xr :=
      hΦ₀_deriv.const_sub 1
    have hlog := (Real.hasDerivAt_log h1Φ₀_pos.ne').comp_hasFDerivAt xr hsub
    have hneg_log := hlog.neg.sub_const ω
    refine hneg_log.congr_fderiv ?_
    ext w
    simp only [neg_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hφ_grad : gradient φ xr = (1 - Φ₀ xr)⁻¹ • pr := by
    simp [gradient, hφ_deriv.fderiv]
  have hφ_lmax : IsLocalMax (fun x' ↦ u x' - φ x') xr := by
    rw [IsLocalMax, IsMaxFilter]
    have hev_pos : ∀ᶠ x' in 𝓝 xr, 0 < 1 - Φ₀ x' :=
      (continuous_const.sub hΦ₀_cont).continuousAt.eventually (Ioi_mem_nhds h1Φ₀_pos)
    filter_upwards [hloc, hev_pos] with x' hx'_loc hx'_pos
    have h1_le : 1 - Φ₀ x' ≤ Real.exp (-(u x' + ω)) := by
      dsimp only [Φ₀, c₀] at hx'_loc ⊢
      linarith
    have hlog_le : Real.log (1 - Φ₀ x') ≤ -(u x' + ω) := by
      calc Real.log (1 - Φ₀ x') ≤ Real.log (Real.exp (-(u x' + ω))) :=
            Real.log_le_log hx'_pos h1_le
        _ = -(u x' + ω) := Real.log_exp _
    have hlog_at : Real.log (1 - Φ₀ xr) = -(u xr + ω) := by
      rw [h1Φ₀_at, Real.log_exp]
    dsimp only [φ]
    linarith
  have h1 := hu_sub.2 xr (Set.mem_univ xr) φ hφ_deriv.differentiableAt hφ_lmax
  rw [hφ_grad, supportHamiltonian_smul_of_nonneg C xr pr (inv_nonneg.mpr h1Φ₀_pos.le)] at h1
  rw [← h1Φ₀_at]
  simpa only [mul_one, pr] using (inv_mul_le_iff₀ h1Φ₀_pos).mp h1

private lemma kruzkov_supersol_bound
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_sup : IsHJViscositySupersolOn (supportHamiltonian C) {x | x ≠ y} v)
    (xr zr : EuclideanSpace ℝ (Fin d)) (hzr : zr ≠ y) (r : ℝ)
    (hloc : ∀ᶠ z' in 𝓝 zr,
      -(1 - Real.exp (-(v z' + ω))) - (r / 2) * dist xr z' ^ 2 ≤
        -(1 - Real.exp (-(v zr + ω))) - (r / 2) * dist xr zr ^ 2) :
    Real.exp (-(v zr + ω)) ≤ supportHamiltonian C zr (r • (xr - zr)) := by
  let pr : EuclideanSpace ℝ (Fin d) := r • (xr - zr)
  let c₀ : ℝ := (1 - Real.exp (-(v zr + ω))) + (r / 2) * dist xr zr ^ 2
  let Ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z' ↦ c₀ - (r / 2) * dist xr z' ^ 2
  have h1Ψ₀_at : 1 - Ψ₀ zr = Real.exp (-(v zr + ω)) := by
    dsimp only [Ψ₀, c₀]
    ring
  have h1Ψ₀_pos : 0 < 1 - Ψ₀ zr := by
    rw [h1Ψ₀_at]
    exact Real.exp_pos _
  have hΨ₀_deriv : HasFDerivAt Ψ₀ (InnerProductSpace.toDual ℝ _ pr) zr := by
    have h1 := (hasFDerivAt_neg_half_mul_dist_sq_right xr zr r).const_add c₀
    have hcongr : (fun z' : EuclideanSpace ℝ (Fin d) ↦ c₀ + -((r / 2) * dist xr z' ^ 2)) =
        Ψ₀ := by
      ext z'
      dsimp only [Ψ₀]
      ring
    rwa [hcongr] at h1
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun z' ↦ -Real.log (1 - Ψ₀ z') - ω
  have hη_deriv : HasFDerivAt η
      (InnerProductSpace.toDual ℝ _ ((1 - Ψ₀ zr)⁻¹ • pr)) zr := by
    have hsub : HasFDerivAt (fun z' ↦ 1 - Ψ₀ z') (-InnerProductSpace.toDual ℝ _ pr) zr :=
      hΨ₀_deriv.const_sub 1
    have hlog := (Real.hasDerivAt_log h1Ψ₀_pos.ne').comp_hasFDerivAt zr hsub
    have hneg_log := hlog.neg.sub_const ω
    refine hneg_log.congr_fderiv ?_
    ext w
    simp only [neg_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hη_grad : gradient η zr = (1 - Ψ₀ zr)⁻¹ • pr := by
    simp [gradient, hη_deriv.fderiv]
  have hη_lmin : IsLocalMin (fun z' ↦ v z' - η z') zr := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hloc] with z' hz'_loc
    have h1_le : Real.exp (-(v z' + ω)) ≤ 1 - Ψ₀ z' := by
      dsimp only [Ψ₀, c₀] at hz'_loc ⊢
      linarith
    have hlog_le : -(v z' + ω) ≤ Real.log (1 - Ψ₀ z') := by
      calc -(v z' + ω) = Real.log (Real.exp (-(v z' + ω))) := (Real.log_exp _).symm
        _ ≤ Real.log (1 - Ψ₀ z') := Real.log_le_log (Real.exp_pos _) h1_le
    have hlog_at : Real.log (1 - Ψ₀ zr) = -(v zr + ω) := by
      rw [h1Ψ₀_at, Real.log_exp]
    dsimp only [η]
    linarith
  have h1 := hv_sup.2 zr hzr η hη_deriv.differentiableAt hη_lmin
  rw [hη_grad, supportHamiltonian_smul_of_nonneg C zr pr (inv_nonneg.mpr h1Ψ₀_pos.le)] at h1
  rw [← h1Ψ₀_at]
  simpa only [mul_one, pr] using (le_inv_mul_iff₀ h1Ψ₀_pos).mp h1

private lemma kruzkov_doubling_false
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) (huy : u y = -ω)
    (hu_sub : IsHJViscositySubsolOn (supportHamiltonian C) Set.univ u)
    (hv_cont : Continuous v) (hvy : v y = -ω)
    (hv_sup : IsHJViscositySupersolOn (supportHamiltonian C) {x | x ≠ y} v)
    {R M C_UV δ₀ : ℝ} (hR_pos : 0 < R) (hM_pos : 0 < M) (hC_UV_pos : 0 < C_UV)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ M)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_B : xStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hM_eq : (1 - Real.exp (-(u xStar + ω))) - (1 - Real.exp (-(v xStar + ω))) = M)
    (hM_max : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      (1 - Real.exp (-(u z + ω))) - (1 - Real.exp (-(v z + ω))) ≤ M)
    (hC_UV_bd : ∀ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (1 - Real.exp (-(u a + ω))) - (1 - Real.exp (-(v b + ω))) ≤ C_UV)
    (hfar_small : ∀ a b : EuclideanSpace ℝ (Fin d),
      R - 1 / 2 ≤ ‖a‖ → R - 1 / 2 ≤ ‖b‖ →
        (1 - Real.exp (-(u a + ω))) - (1 - Real.exp (-(v b + ω))) < δ₀ / 4) :
    False := by
  let U : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ 1 - Real.exp (-(u z + ω))
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ 1 - Real.exp (-(v z + ω))
  have hU_cont : Continuous U := by dsimp only [U]; fun_prop
  have hUy : U y = 0 := by simp [U, huy]
  have hVy : V y = 0 := by simp [V, hvy]
  have hB_comp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hB_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    ⟨0, by simp [hR_pos.le]⟩
  have hU_unif : UniformContinuousOn U (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    hB_comp.uniformContinuousOn_of_continuous hU_cont.continuousOn
  let ε_target : ℝ := M / (4 * L + 1)
  have hε_target_pos : 0 < ε_target := div_pos hM_pos (by linarith [hC.1])
  obtain ⟨δ₁, hδ₁_pos, hδ₁_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp hU_unif ε_target hε_target_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂_y⟩ :=
    Metric.continuousAt_iff.mp (hU_cont.continuousAt (x := y)) (δ₀ / 2) (half_pos hδ₀_pos)
  let s : ℝ := min (1 / 2) (min δ₁ δ₂)
  have hs_pos : 0 < s := lt_min (by norm_num) (lt_min hδ₁_pos hδ₂_pos)
  let r : ℝ := max 1 (2 * C_UV / s ^ 2 + 1)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ U p.1 - V p.2 - (r / 2) * dist p.1 p.2 ^ 2
  have hΨ_cont : Continuous Ψ := by dsimp only [Ψ]; fun_prop
  obtain ⟨⟨xr, zr⟩, hxz_mem, hxz_max⟩ :=
    (hB_comp.prod hB_comp).exists_isMaxOn (hB_ne.prod hB_ne) hΨ_cont.continuousOn
  have hxr_B : xr ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hxz_mem.1
  have hzr_B : zr ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hxz_mem.2
  have hdiag_le : M ≤ U xr - V zr - (r / 2) * dist xr zr ^ 2 := by
    have h1 : Ψ (xStar, xStar) ≤ Ψ (xr, zr) := hxz_max (Set.mk_mem_prod hxStar_B hxStar_B)
    dsimp only [Ψ, U, V] at h1 ⊢
    rw [dist_self] at h1
    linarith
  have hpen_nonneg : 0 ≤ (r / 2) * dist xr zr ^ 2 := by positivity
  have hgap_ge_M : M ≤ U xr - V zr := by linarith
  have hpen_le_C : (r / 2) * dist xr zr ^ 2 ≤ C_UV := by
    have h1 := hC_UV_bd xr hxr_B zr hzr_B
    dsimp only [U, V] at hdiag_le
    linarith
  have hdist_lt_s : dist xr zr < s := by
    have hr_ge : 2 * C_UV / s ^ 2 + 1 ≤ r := le_max_right _ _
    have hmul1 : (2 * C_UV / s ^ 2 + 1) * dist xr zr ^ 2 ≤ r * dist xr zr ^ 2 :=
      mul_le_mul_of_nonneg_right hr_ge (sq_nonneg _)
    have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    have hdiv : (2 * C_UV / s ^ 2 + 1) * s ^ 2 = 2 * C_UV + s ^ 2 := by
      field_simp [hs_sq_pos.ne']
    by_contra hnot_lt
    push Not at hnot_lt
    have hsq_le : s ^ 2 ≤ dist xr zr ^ 2 := pow_le_pow_left₀ hs_pos.le hnot_lt 2
    have hmul2 : (2 * C_UV / s ^ 2 + 1) * s ^ 2 ≤
        (2 * C_UV / s ^ 2 + 1) * dist xr zr ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    linarith
  have hdist_lt_half : dist xr zr < 1 / 2 := lt_of_lt_of_le hdist_lt_s (min_le_left _ _)
  have hdist_lt_δ₁ : dist xr zr < δ₁ :=
    lt_of_lt_of_le hdist_lt_s ((min_le_right _ _).trans (min_le_left _ _))
  have hdist_lt_δ₂ : dist xr zr < δ₂ :=
    lt_of_lt_of_le hdist_lt_s ((min_le_right _ _).trans (min_le_right _ _))
  have hxr_int : xr ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hnot_lt
    push Not at hnot_lt
    have hzr_far : R - 1 / 2 ≤ ‖zr‖ := by
      have htri : ‖xr‖ ≤ ‖zr‖ + dist xr zr := by
        rw [dist_eq_norm]
        exact norm_le_insert' xr zr
      linarith
    have hsmall : U xr - V zr < δ₀ / 4 := hfar_small xr zr (by linarith) hzr_far
    linarith
  have hzr_int : zr ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hnot_lt
    push Not at hnot_lt
    have hxr_far : R - 1 / 2 ≤ ‖xr‖ := by
      have htri : ‖zr‖ ≤ ‖xr‖ + dist xr zr := by
        rw [dist_comm, dist_eq_norm]
        exact norm_le_insert' zr xr
      linarith
    have hsmall : U xr - V zr < δ₀ / 4 := hfar_small xr zr hxr_far (by linarith)
    linarith
  have hzr_ne_y : zr ≠ y := by
    intro hzy
    have hdist_y : dist xr y < δ₂ := hzy ▸ hdist_lt_δ₂
    have hUy_close := hδ₂_y hdist_y
    rw [hUy, Real.dist_eq, sub_zero, abs_lt] at hUy_close
    have hVz_zero : V zr = 0 := by rw [hzy, hVy]
    linarith
  have hpen_le_Udiff : r * dist xr zr ^ 2 ≤ 2 * (U xr - U zr) := by
    have hzr_M : U zr - V zr ≤ M := hM_max zr hzr_B
    linarith
  have hUdiff_lt : U xr - U zr < ε_target := by
    have h1 := hδ₁_unif xr hxr_B zr hzr_B hdist_lt_δ₁
    rw [Real.dist_eq, abs_lt] at h1
    exact h1.2
  have hloc_x : ∀ᶠ x' in 𝓝 xr,
      (1 - Real.exp (-(u x' + ω))) - (r / 2) * dist x' zr ^ 2 ≤
        (1 - Real.exp (-(u xr + ω))) - (r / 2) * dist xr zr ^ 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxr_int] with x' hx'_ball
    have hmax_x' : Ψ (x', zr) ≤ Ψ (xr, zr) :=
      hxz_max (Set.mk_mem_prod (Metric.ball_subset_closedBall hx'_ball) hzr_B)
    dsimp only [Ψ, U, V] at hmax_x' ⊢
    linarith
  have hloc_z : ∀ᶠ z' in 𝓝 zr,
      -(1 - Real.exp (-(v z' + ω))) - (r / 2) * dist xr z' ^ 2 ≤
        -(1 - Real.exp (-(v zr + ω))) - (r / 2) * dist xr zr ^ 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzr_int] with z' hz'_ball
    have hmax_z' : Ψ (xr, z') ≤ Ψ (xr, zr) :=
      hxz_max (Set.mk_mem_prod hxr_B (Metric.ball_subset_closedBall hz'_ball))
    dsimp only [Ψ, U, V] at hmax_z' ⊢
    linarith
  have hsub_ineq : supportHamiltonian C xr (r • (xr - zr)) ≤ Real.exp (-(u xr + ω)) :=
    kruzkov_subsol_bound C ω hu_sub xr zr r hloc_x
  have hsup_ineq : Real.exp (-(v zr + ω)) ≤ supportHamiltonian C zr (r • (xr - zr)) :=
    kruzkov_supersol_bound C y ω hv_sup xr zr hzr_ne_y r hloc_z
  have hLip_H : supportHamiltonian C zr (r • (xr - zr)) -
      supportHamiltonian C xr (r • (xr - zr)) ≤ L * (r * dist xr zr ^ 2) := by
    have h1 : supportHamiltonian C zr (r • (xr - zr)) -
        supportHamiltonian C xr (r • (xr - zr)) ≤
        |supportHamiltonian C zr (r • (xr - zr)) -
          supportHamiltonian C xr (r • (xr - zr))| := le_abs_self _
    have h2 := abs_supportHamiltonian_sub_le hC zr xr (r • (xr - zr))
    have hpr_norm : ‖r • (xr - zr)‖ = r * dist xr zr := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, ← dist_eq_norm]
    rw [hpr_norm, dist_comm zr xr] at h2
    calc supportHamiltonian C zr (r • (xr - zr)) - supportHamiltonian C xr (r • (xr - zr))
        ≤ L * dist xr zr * (r * dist xr zr) := h1.trans h2
      _ = L * (r * dist xr zr ^ 2) := by ring
  have hUV_eq : U xr - V zr = Real.exp (-(v zr + ω)) - Real.exp (-(u xr + ω)) := by
    dsimp only [U, V]
    ring
  have hM_le_rhs : M ≤ L * (2 * ε_target) := by
    have h1 : U xr - V zr ≤ L * (r * dist xr zr ^ 2) := by linarith
    have h2 : L * (r * dist xr zr ^ 2) ≤ L * (2 * (U xr - U zr)) :=
      mul_le_mul_of_nonneg_left hpen_le_Udiff hC.1.le
    have h3 : L * (2 * (U xr - U zr)) ≤ L * (2 * ε_target) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.1.le
    linarith
  have hrhs_lt_M : L * (2 * ε_target) < M := by
    dsimp only [ε_target]
    have hden_pos : 0 < 4 * L + 1 := by linarith [hC.1]
    rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hden_pos]
    nlinarith [hC.1]
  linarith

/-- Crandall–Lions comparison principle for the Dirichlet eikonal problem `\eqref{eq:gendist_HJ}`:
under `(L, δ)`-admissibility of `C`, any two coercive viscosity solutions `u, v` of `H(x, Du) = 1`
on `ℝ^d \ {y}` with `u(y) = v(y) = -ω` satisfy `u(x) ≤ v(x)` everywhere on `ℝ^d`. -/
theorem eikonal_viscosity_comparison
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsEikonalValueSol C y ω u)
    (hv : IsEikonalValueSol C y ω v)
    (x : EuclideanSpace ℝ (Fin d)) :
    u x ≤ v x := by
  by_contra hnot
  push Not at hnot
  rcases hu with ⟨hu_cont, huy, hu_sub, _, hu_coerc⟩
  rcases hv with ⟨hv_cont, hvy, _, hv_sup, hv_coerc⟩
  let U : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ 1 - Real.exp (-(u z + ω))
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ 1 - Real.exp (-(v z + ω))
  have hU_cont : Continuous U := by dsimp only [U]; fun_prop
  have hV_cont : Continuous V := by dsimp only [V]; fun_prop
  let δ₀ : ℝ := U x - V x
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀, U, V]
    have hlt : Real.exp (-(u x + ω)) < Real.exp (-(v x + ω)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hU_tendsto : Tendsto U (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    have h1 : Tendsto (fun z ↦ -(u z + ω)) (cocompact (EuclideanSpace ℝ (Fin d))) atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (hu_coerc.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun z ↦ Real.exp (-(u z + ω)))
        (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa [U] using tendsto_const_nhds.sub h2
  have hV_tendsto : Tendsto V (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    have h1 : Tendsto (fun z ↦ -(v z + ω)) (cocompact (EuclideanSpace ℝ (Fin d))) atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (hv_coerc.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun z ↦ Real.exp (-(v z + ω)))
        (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa [V] using tendsto_const_nhds.sub h2
  have hev_UV : ∀ᶠ z in cocompact (EuclideanSpace ℝ (Fin d)),
      |U z - 1| < δ₀ / 8 ∧ |V z - 1| < δ₀ / 8 :=
    (Metric.tendsto_nhds.mp hU_tendsto (δ₀ / 8) (by positivity)).and
      (Metric.tendsto_nhds.mp hV_tendsto (δ₀ / 8) (by positivity))
  obtain ⟨K₁, hK₁_comp, hK₁_out⟩ := Filter.mem_cocompact.mp hev_UV
  obtain ⟨R₁, hR₁⟩ := hK₁_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max (max R₁ 1) (max ‖x‖ ‖y‖) + 1
  have hR_pos : 0 < R := by
    have : (1 : ℝ) ≤ max R₁ 1 := le_max_right _ _
    have : max R₁ 1 ≤ max (max R₁ 1) (max ‖x‖ ‖y‖) := le_max_left _ _
    dsimp only [R]
    linarith
  have hB_comp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hB_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    ⟨0, by simp [hR_pos.le]⟩
  have hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, R]
    have : ‖x‖ ≤ max ‖x‖ ‖y‖ := le_max_left _ _
    have : max ‖x‖ ‖y‖ ≤ max (max R₁ 1) (max ‖x‖ ‖y‖) := le_max_right _ _
    linarith
  have hfar_small : ∀ a b : EuclideanSpace ℝ (Fin d),
      R - 1 / 2 ≤ ‖a‖ → R - 1 / 2 ≤ ‖b‖ → U a - V b < δ₀ / 4 := by
    intro a b ha hb
    have ha_not : a ∉ K₁ := by
      intro haK
      have hle : ‖a‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ haK
      have : R₁ ≤ max R₁ 1 := le_max_left _ _
      have : max R₁ 1 ≤ max (max R₁ 1) (max ‖x‖ ‖y‖) := le_max_left _ _
      dsimp only [R] at ha
      linarith
    have hb_not : b ∉ K₁ := by
      intro hbK
      have hle : ‖b‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hbK
      have : R₁ ≤ max R₁ 1 := le_max_left _ _
      have : max R₁ 1 ≤ max (max R₁ 1) (max ‖x‖ ‖y‖) := le_max_left _ _
      dsimp only [R] at hb
      linarith
    have ha_close := (hK₁_out ha_not).1
    have hb_close := (hK₁_out hb_not).2
    rw [abs_lt] at ha_close hb_close
    linarith
  obtain ⟨xStar, hxStar_B, hxStar_max⟩ :=
    hB_comp.exists_isMaxOn hB_ne (hU_cont.sub hV_cont).continuousOn
  let M : ℝ := U xStar - V xStar
  have hM_ge_δ₀ : δ₀ ≤ M := hxStar_max hxB
  have hM_pos : 0 < M := lt_of_lt_of_le hδ₀_pos hM_ge_δ₀
  obtain ⟨C_UV, hC_UV_pos, hC_UV_bd⟩ : ∃ C_UV > 0,
      ∀ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ∀ b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, U a - V b ≤ C_UV := by
    obtain ⟨MU, hMU⟩ := (hB_comp.image hU_cont).bddAbove
    obtain ⟨mV, hmV⟩ := (hB_comp.image hV_cont).bddBelow
    refine ⟨|MU| + |mV| + 1, by positivity, fun a ha b hb ↦ ?_⟩
    have h1 : U a ≤ MU := hMU ⟨a, ha, rfl⟩
    have h2 : mV ≤ V b := hmV ⟨b, hb, rfl⟩
    linarith [le_abs_self MU, neg_abs_le mV]
  exact kruzkov_doubling_false hC y ω hu_cont huy hu_sub hv_cont hvy hv_sup
    hR_pos hM_pos hC_UV_pos hδ₀_pos hM_ge_δ₀ hxStar_B rfl hxStar_max hC_UV_bd hfar_small

/-- Uniqueness for the Dirichlet eikonal problem `\eqref{eq:gendist_HJ}`: under
`(L, δ)`-admissibility of `C`, any `u` satisfying `IsEikonalValueSol C y ω u` coincides
everywhere on `ℝ^d` with `x ↦ -ω + geodesicDist C y x`. -/
theorem eikonal_viscosity_unique
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsEikonalValueSol C y ω u) :
    u = fun x ↦ -ω + geodesicDist C y x := by
  have hd_sol := isEikonalValueSol_geodesicDist hC y ω
  ext x
  exact le_antisymm
    (eikonal_viscosity_comparison hC y ω hu hd_sol x)
    (eikonal_viscosity_comparison hC y ω hd_sol hu x)

end EikonalComparison

end Papers.arxiv_2106_10663
