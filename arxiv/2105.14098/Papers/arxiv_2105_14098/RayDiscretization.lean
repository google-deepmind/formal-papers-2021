module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, Ben Cox, "Ray-based
   inversion accounting for scattering for biomedical ultrasound computed tomography",
   arXiv:2105.14098, https://arxiv.org/abs/2105.14098, DOI:
   https://doi.org/10.1088/1361-6420/ac28ed. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.GridFlux
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.Optimization.FirstOrder.ExactLineSearch

/-!
# Ray-Tracing Discretisation, Ray Linking, and Sampled Green's Functions (`arXiv:2105.14098`)

Lean 4 formalization of Sections 5.2, 5.4–5.5, and Section 6 of Ashkan Javaherian and
Ben Cox, *Ray-based inversion accounting for scattering for biomedical ultrasound tomography*
(`RayToWave_v3.tex`, `arXiv:2105.14098v2`).

The companion module `Papers.arxiv_2105_14098.BSplineInterpolation` formalizes Section 5.3
(uniform cubic B-spline grid-to-ray interpolation and global $C^2$ regularity).

## Main declarations

- **Section 5.2 — Heun ray tracing and direction normalization**:
  `rayPhaseVectorField`, `rayHeunTableau_explicitStep_eq_heunStep`,
  `norm_rayHeunStep_local_error_le`, `norm_rayPhaseVectorField_sub_le_on`, `normalizeWavevector`,
  `normalizedRayFirstPosDir`, `normalizedRayAuxPos`, `normalizedRayAuxRawWavevec`,
  `normalizedRaySecondPosDir`, `normalizedRayHeunStep`, `normalizedRayHeunIterate`,
  `norm_normalizedRayFirstPosDir`, `norm_normalizedRaySecondPosDir`,
  `norm_normalizedRayHeunStep_fst_sub_le`, `normalizedRayHeunStep_const_wavenumber`,
  `normalizedRayHeunIterate_const_wavenumber`.
- **Sections 5.4–5.5 & 6.1 — Ray linking, sampled arc-length coordinates, and ray absorption**:
  `shootingAngleResidual`, `secantRayLinkStep`, `secantRayLinkIter`,
  `shootingAngleResidual_secantRayLinkStep_affine`, `regulaFalsiStep`,
  `regulaFalsiStep_eq_secantStep`, `regulaFalsiStep_mem_Ioo`, `regulaFalsiStep_bracket_preserved`,
  `sampledRayArcLength`, `sampledRayArcLength_zero`, `sampledRayArcLength_terminal_step`,
  `sampledRayArcLength_mono_on`, `sampledRayArcLength_step_le`, `sampledGreens2D`,
  `sampledRayAbsorption`, `sampledRayAbsorption_self`, `sampledRayAbsorption_mul`.
- **Sections 6.2–6.3 — Ray Jacobian, finite differences, and KMAH caustics**:
  `rayTransformMatrix`, `rayJacobian`, `rayJacobian_eq_det_transpose`, `rayJacobian_eq_cross`,
  `polarUnitVec`, `straightPolarRay`, `rayJacobian_straightPolarRay`, `convergingWavefrontRay`,
  `rayJacobian_convergingWavefrontRay`, `centralDiffArcLength`, `centralDiffAngle`,
  `rayLinkedDiffAngle`, `rayJacobianFD`, `rayLinkedJacobianFD`,
  `centralDiffArcLength_eq_centralDiffGrad`, `centralDiffAngle_eq_centralDiffGrad`,
  `norm_centralDiffArcLength_sub_deriv_le`, `norm_centralDiffAngle_sub_deriv_le`,
  `abs_rayJacobianFD_sub_rayJacobian_le`, `causticSignChangeCount`, `sampledRayPhase`,
  `sampledGeomAmplitude`, `sampledDiscretisedGreens2D`,
  `sampledGeomAmplitude_eq_literal_of_mul_pos`, `sampledGeomAmplitude_straightPolarRay`,
  `convergingWavefrontRay_caustic_sign_flip`,
  `exists_convergingWavefrontRay_caustic_sign_flip`.

## Source correspondence

- **Section 5.2 (``, ``,
  ``)**: `rayPhaseVectorField`,
  `rayHeunTableau_explicitStep_eq_heunStep`, `norm_rayHeunStep_local_error_le`,
  `norm_rayPhaseVectorField_sub_le_on`, `normalizedRayHeunStep`, `normalizedRayHeunIterate`,
  `norm_normalizedRayFirstPosDir`, `norm_normalizedRaySecondPosDir`,
  `norm_normalizedRayHeunStep_fst_sub_le`, `normalizedRayHeunStep_const_wavenumber`,
  `normalizedRayHeunIterate_const_wavenumber`.
- **Sections 5.4–5.5 (``, ``,
  ``, ``)**: `shootingAngleResidual`,
  `secantRayLinkStep`, `secantRayLinkIter`, `regulaFalsiStep`, `sampledRayArcLength`.
- **Section 6 (``, ``,
  ``, ``, ``,
  ``, ``,
  ``, ``,
  ``)**: `sampledGreens2D`, `sampledRayAbsorption`,
  `rayTransformMatrix`, `rayJacobian`, `rayJacobian_eq_det_transpose`, `straightPolarRay`,
  `convergingWavefrontRay`, `centralDiffArcLength`, `centralDiffAngle`, `rayLinkedDiffAngle`,
  `rayJacobianFD`, `rayLinkedJacobianFD`, `causticSignChangeCount`, `sampledRayPhase`,
  `sampledGeomAmplitude`, `sampledDiscretisedGreens2D`.

## Formalization notes

1. **Section 6.2 (``, line 807 — caustic Jacobian sign)**:
   Across an odd number of caustics (`J(s₁) * J(s_m) < 0`), the unguarded ratio `J(s₁) / J(s_m)`
   in the geometrical spreading radicand is strictly negative
   (`convergingWavefrontRay_caustic_sign_flip`), whereas `sampledGeomAmplitude` uses
   `|J(s₁)| / |J(s_m)|` paired with the KMAH `π / 2` phase shift in `sampledRayPhase`, agreeing
   identically with the unguarded formula whenever `J(s₁)` and `J(s_m)` share the same sign
   (`sampledGeomAmplitude_eq_literal_of_mul_pos`).
-/

@[expose] public section

open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_14098

/-! ### 1. Section 5.2: Ray Tracing with Heun's Method and Direction Normalization -/

section HeunRayTracing

/-- Coupled first-order ray phase-space vector field `q(x, κ) = (κ / k(x), ∇k(x))` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. At `k(x) = 0`, `(k x)⁻¹` totalizes to `0`;
physical ray theorems guard `0 < k x`. -/
noncomputable def rayPhaseVectorField {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  ((k y.1)⁻¹ • y.2, gradient k y.1)
theorem rayPhaseVectorField_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) :
    rayPhaseVectorField k = fun y ↦ ((k y.1)⁻¹ • y.2, gradient k y.1) := rfl
@[simp, grind =] theorem rayPhaseVectorField_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    rayPhaseVectorField k y = ((k y.1)⁻¹ • y.2, gradient k y.1) := rfl

/-- On the dispersion shell `‖κ‖ = k(x)` with `0 < k(x)`, the spatial velocity component
`(rayPhaseVectorField k y).1 = κ / k(x)` has unit Euclidean norm. -/
theorem norm_fst_rayPhaseVectorField_eq_one {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hk : 0 < k y.1) (hshell : ‖y.2‖ = k y.1) :
    ‖(rayPhaseVectorField k y).1‖ = 1 := by
  rw [rayPhaseVectorField_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk), hshell,
    inv_mul_cancel₀ hk.ne']

/-- Exact agreement between the Butcher-tableau rollout `heunTableau.explicitStep` and the
closed-form predictor-corrector step `heunStep` on `rayPhaseVectorField k`. -/
theorem rayHeunTableau_explicitStep_eq_heunStep {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δs : ℝ) (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    heunTableau.explicitStep (rayPhaseVectorField k) Δs y =
      heunStep (rayPhaseVectorField k) Δs y :=
  heunTableau_explicitStep_eq_heunStep (rayPhaseVectorField k) Δs y

private lemma norm_le_of_derivWithin_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt G (G' u) (Set.Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u) (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) :
    ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma hasDerivWithinAt_iterDeriv_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {h : ℝ} {m : ℕ} (hh : 0 < h) (hm : (m : WithTop ℕ∞) < 3)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h)) {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    HasDerivWithinAt (iteratedDerivWithin m y (Set.Icc 0 h))
      (iteratedDerivWithin (m + 1) y (Set.Icc 0 h) t) (Set.Icc 0 h) t := by
  rw [iteratedDerivWithin_succ]
  exact (hy.differentiableOn_iteratedDerivWithin hm (uniqueDiffOn_Icc hh) t ht).hasDerivWithinAt

private lemma hasDerivWithinAt_iterDeriv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {h u : ℝ} {m : ℕ} (hh : 0 < h) (hm : (m : WithTop ℕ∞) < 3)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h)) (hu : u ∈ Set.Icc 0 h) :
    HasDerivWithinAt (fun s ↦ iteratedDerivWithin m y (Set.Icc 0 h) (h - s))
      ((-1 : ℝ) • iteratedDerivWithin (m + 1) y (Set.Icc 0 h) (h - u)) (Set.Icc 0 h) u :=
  have hmaps : Set.MapsTo (fun s : ℝ ↦ h - s) (Set.Icc 0 h) (Set.Icc 0 h) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  (hasDerivWithinAt_iterDeriv_lt hh hm hy (hmaps hu)).scomp u
    (by simpa using (hasDerivWithinAt_id u (Set.Icc 0 h)).const_sub h) hmaps

/-- Third-order local truncation error `O((Δs) ^ 3)` for the unnormalized Heun ray-tracing step
`heunStep (rayPhaseVectorField k) Δs` along any `C^3` solution of the coupled ray equations when
`rayPhaseVectorField k` is `L`-Lipschitz on a phase-space set `U` containing the Euler predictor
state and exact endpoint. -/
theorem norm_rayHeunStep_local_error_le {d : ℕ} {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {y : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {L Δs M₂ M₃ : ℝ}
    (hΔs : 0 < Δs) (hL : 0 ≤ L)
    (hkLip : ∀ u ∈ U, ∀ v ∈ U, ‖rayPhaseVectorField k u - rayPhaseVectorField k v‖ ≤ L * ‖u - v‖)
    (hpred : y 0 + Δs • rayPhaseVectorField k (y 0) ∈ U) (hend : y Δs ∈ U)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 Δs))
    (hyOde : ∀ s ∈ Set.Icc 0 Δs,
      HasDerivWithinAt y (rayPhaseVectorField k (y s)) (Set.Icc 0 Δs) s)
    (hM₂ : ∀ s ∈ Set.Icc 0 Δs, ‖iteratedDerivWithin 2 y (Set.Icc 0 Δs) s‖ ≤ M₂)
    (hM₃ : ∀ s ∈ Set.Icc 0 Δs, ‖iteratedDerivWithin 3 y (Set.Icc 0 Δs) s‖ ≤ M₃) :
    ‖heunStep (rayPhaseVectorField k) Δs (y 0) - y Δs‖ ≤ (L * M₂ / 4 + M₃ / 12) * Δs ^ 3 := by
  let f := rayPhaseVectorField k
  let y1 := iteratedDerivWithin 1 y (Set.Icc 0 Δs)
  let y2 := iteratedDerivWithin 2 y (Set.Icc 0 Δs)
  let y3 := iteratedDerivWithin 3 y (Set.Icc 0 Δs)
  have hy1_eq : ∀ t ∈ Set.Icc 0 Δs, y1 t = f (y t) := fun t ht ↦ by
    dsimp [y1]; rw [iteratedDerivWithin_one]
    exact (hyOde t ht).derivWithin (uniqueDiffOn_Icc hΔs t ht)
  have heuler : ‖y 0 + Δs • f (y 0) - y Δs‖ ≤ M₂ / 2 * Δs ^ 2 := by
    let G := fun u ↦ y (Δs - u) + u • y1 (Δs - u) - y Δs
    have hres := norm_le_of_derivWithin_le (G := G) (G' := fun u ↦ -(u • y2 (Δs - u)))
      (B := fun u ↦ M₂ * u ^ 2 / 2) (B' := fun u ↦ M₂ * u) hΔs.le (by simp [G]) (by simp)
      (fun u hu ↦ by
        have h0 : HasDerivWithinAt (fun s ↦ y (Δs - s)) ((-1 : ℝ) • y1 (Δs - u))
            (Set.Icc 0 Δs) u := by
          simpa [y1] using hasDerivWithinAt_iterDeriv_sub (m := 0) hΔs (by norm_num) hy hu
        have h1 := hasDerivWithinAt_iterDeriv_sub (m := 1) hΔs (by norm_num) hy hu
        exact ((h0.add ((hasDerivWithinAt_id u _).smul h1)).sub_const (y Δs)).congr_deriv
          (by dsimp only [y1, y2, id]; module))
      (fun u ↦ (((hasDerivAt_pow 2 u).const_mul M₂).div_const 2).congr_deriv (by ring))
      (fun u hu ↦ by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, mul_comm M₂ u]
        exact mul_le_mul_of_nonneg_left (hM₂ (Δs - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
          hu.1)
    rw [← hy1_eq 0 ⟨le_rfl, hΔs.le⟩, show y 0 + Δs • y1 0 - y Δs = G Δs by simp [G]]
    exact hres.trans_eq (by ring)
  have htrap : ‖y 0 + (Δs / 2) • (f (y 0) + f (y Δs)) - y Δs‖ ≤ M₃ / 12 * Δs ^ 3 := by
    let Φ := fun u ↦ -y u + (u - Δs / 2) • y1 u + (u * (Δs - u) / 2) • y2 u + y 0 + (Δs / 2) • y1 0
    have hres := norm_le_of_derivWithin_le (G := Φ) (G' := fun u ↦ (u * (Δs - u) / 2) • y3 u)
      (B := fun u ↦ M₃ * (Δs * u ^ 2 / 4 - u ^ 3 / 6))
      (B' := fun u ↦ M₃ * (Δs * u / 2 - u ^ 2 / 2)) hΔs.le (by simp [Φ]) (by simp)
      (fun u hu ↦ by
        have hy0 : HasDerivWithinAt y (y1 u) (Set.Icc 0 Δs) u := by
          simpa [y1] using hasDerivWithinAt_iterDeriv_lt (m := 0) hΔs (by norm_num) hy hu
        have hy1 := hasDerivWithinAt_iterDeriv_lt (m := 1) hΔs (by norm_num) hy hu
        have hy2 := hasDerivWithinAt_iterDeriv_lt (m := 2) hΔs (by norm_num) hy hu
        have hc1 : HasDerivWithinAt (fun s : ℝ ↦ s - Δs / 2) 1 (Set.Icc 0 Δs) u :=
          (hasDerivWithinAt_id u _).sub_const (Δs / 2)
        have hc2 : HasDerivWithinAt (fun s : ℝ ↦ s * (Δs - s) / 2) (Δs / 2 - u) (Set.Icc 0 Δs) u :=
          (((hasDerivWithinAt_id u _).fun_mul
            ((hasDerivWithinAt_const u _ Δs).fun_sub (hasDerivWithinAt_id u _))).div_const
            2).congr_deriv (by dsimp only [id]; ring)
        exact ((((hy0.neg.fun_add (hc1.fun_smul hy1)).fun_add (hc2.fun_smul hy2)).add_const
          (y 0)).add_const ((Δs / 2) • y1 0)).congr_deriv (by dsimp only [y1, y2, y3]; module))
      (fun u ↦ ((((hasDerivAt_pow 2 u).const_mul Δs).div_const 4).sub
        ((hasDerivAt_pow 3 u).div_const 6)).const_mul M₃ |>.congr_deriv (by ring))
      (fun u hu ↦ by
        have hq : 0 ≤ u * (Δs - u) / 2 :=
          div_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2.le)) zero_le_two
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
        exact (mul_le_mul_of_nonneg_left (hM₃ u (Set.Ico_subset_Icc_self hu)) hq).trans_eq
          (by ring))
    have heq : y 0 + (Δs / 2) • (y1 0 + y1 Δs) - y Δs = Φ Δs := by
      simp only [Φ, sub_self, mul_zero, zero_div, zero_smul, add_zero]
      rw [show Δs - Δs / 2 = Δs / 2 by ring]; module
    rw [← hy1_eq 0 ⟨le_rfl, hΔs.le⟩, ← hy1_eq Δs ⟨hΔs.le, le_rfl⟩, heq]
    exact hres.trans_eq (by ring)
  have hsplit : heunStep f Δs (y 0) - y Δs =
      (Δs / 2) • (f (y 0 + Δs • f (y 0)) - f (y Δs)) +
        (y 0 + (Δs / 2) • (f (y 0) + f (y Δs)) - y Δs) := by
    rw [heunStep_apply, smul_sub, smul_add, smul_add]; abel
  have hnorm := hsplit ▸ norm_add_le ((Δs / 2) • (f (y 0 + Δs • f (y 0)) - f (y Δs)))
    (y 0 + (Δs / 2) • (f (y 0) + f (y Δs)) - y Δs)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
  have hpred_err : (Δs / 2) * ‖f (y 0 + Δs • f (y 0)) - f (y Δs)‖ ≤ (L * M₂ / 4) * Δs ^ 3 := by
    have hfl := (hkLip _ hpred _ hend).trans (mul_le_mul_of_nonneg_left heuler hL)
    exact (mul_le_mul_of_nonneg_left hfl (by positivity)).trans_eq (by ring)
  linarith

/-- Local Lipschitz bound for `rayPhaseVectorField k` on any bounded-momentum phase-space cylinder
`U₁ ×ˢ Metric.closedBall 0 K_max` over a spatial region `U₁` where `0 < k_min ≤ k` and both `k`
and `gradient k` are Lipschitz. -/
theorem norm_rayPhaseVectorField_sub_le_on {d : ℕ} {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {U₁ : Set (EuclideanSpace ℝ (Fin d))} {k_min K_max L_k L_grad : ℝ}
    (hk_min : 0 < k_min) (hK : 0 ≤ K_max) (hLk : 0 ≤ L_k) (hLg : 0 ≤ L_grad)
    (hk_lb : ∀ x ∈ U₁, k_min ≤ k x)
    (hk_lip : ∀ x ∈ U₁, ∀ z ∈ U₁, |k x - k z| ≤ L_k * ‖x - z‖)
    (hgrad_lip : ∀ x ∈ U₁, ∀ z ∈ U₁, ‖gradient k x - gradient k z‖ ≤ L_grad * ‖x - z‖) :
    ∀ u ∈ U₁ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K_max,
    ∀ v ∈ U₁ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K_max,
      ‖rayPhaseVectorField k u - rayPhaseVectorField k v‖ ≤
        max (k_min⁻¹ + K_max * L_k / k_min ^ 2) L_grad * ‖u - v‖ := by
  intro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩
  have hkx : 0 < k u.1 := hk_min.trans_le (hk_lb u.1 hu1)
  have hkz : 0 < k v.1 := hk_min.trans_le (hk_lb v.1 hv1)
  have hv_norm : ‖v.2‖ ≤ K_max := by simpa [Metric.mem_closedBall, dist_zero_right] using hv2
  have hfst_le : ‖u.1 - v.1‖ ≤ ‖u - v‖ := norm_fst_le (u - v)
  have hsnd_le : ‖u.2 - v.2‖ ≤ ‖u - v‖ := norm_snd_le (u - v)
  rw [rayPhaseVectorField_apply, rayPhaseVectorField_apply, Prod.norm_mk, max_le_iff]
  refine ⟨?_, ?_⟩
  · have hsplit : (k u.1)⁻¹ • u.2 - (k v.1)⁻¹ • v.2 =
        (k u.1)⁻¹ • (u.2 - v.2) + ((k u.1)⁻¹ - (k v.1)⁻¹) • v.2 := by
      rw [smul_sub, sub_smul]; abel
    have hinv_diff : |(k u.1)⁻¹ - (k v.1)⁻¹| ≤ (L_k / k_min ^ 2) * ‖u.1 - v.1‖ := by
      rw [inv_sub_inv hkx.ne' hkz.ne', abs_div, abs_sub_comm, abs_mul, abs_of_pos hkx,
        abs_of_pos hkz]
      have hden : k_min ^ 2 ≤ k u.1 * k v.1 := by
        rw [sq]; exact mul_le_mul (hk_lb u.1 hu1) (hk_lb v.1 hv1) hk_min.le hkx.le
      calc |k u.1 - k v.1| / (k u.1 * k v.1)
          ≤ (L_k * ‖u.1 - v.1‖) / k_min ^ 2 :=
            div_le_div₀ (by positivity) (hk_lip u.1 hu1 v.1 hv1) (by positivity) hden
        _ = (L_k / k_min ^ 2) * ‖u.1 - v.1‖ := by ring
    have h1 : ‖(k u.1)⁻¹ • (u.2 - v.2)‖ ≤ k_min⁻¹ * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hkx)]
      exact mul_le_mul (inv_anti₀ hk_min (hk_lb u.1 hu1)) hsnd_le (norm_nonneg _) (by positivity)
    have h2 : ‖((k u.1)⁻¹ - (k v.1)⁻¹) • v.2‖ ≤ (K_max * L_k / k_min ^ 2) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |(k u.1)⁻¹ - (k v.1)⁻¹| * ‖v.2‖
          ≤ ((L_k / k_min ^ 2) * ‖u.1 - v.1‖) * K_max :=
            mul_le_mul hinv_diff hv_norm (norm_nonneg _) (by positivity)
        _ ≤ ((L_k / k_min ^ 2) * ‖u - v‖) * K_max :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfst_le (by positivity)) hK
        _ = (K_max * L_k / k_min ^ 2) * ‖u - v‖ := by ring
    calc ‖(k u.1)⁻¹ • u.2 - (k v.1)⁻¹ • v.2‖
        ≤ ‖(k u.1)⁻¹ • (u.2 - v.2)‖ + ‖((k u.1)⁻¹ - (k v.1)⁻¹) • v.2‖ :=
          hsplit ▸ norm_add_le _ _
      _ ≤ (k_min⁻¹ + K_max * L_k / k_min ^ 2) * ‖u - v‖ := by linarith
      _ ≤ max (k_min⁻¹ + K_max * L_k / k_min ^ 2) L_grad * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · calc ‖gradient k u.1 - gradient k v.1‖
        ≤ L_grad * ‖u.1 - v.1‖ := hgrad_lip u.1 hu1 v.1 hv1
      _ ≤ L_grad * ‖u - v‖ := mul_le_mul_of_nonneg_left hfst_le hLg
      _ ≤ max (k_min⁻¹ + K_max * L_k / k_min ^ 2) L_grad * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Wavevector normalization `(kVal / ‖κ‖) • κ` projecting a nonzero direction `κ` onto the sphere
of radius `kVal`. -/
noncomputable def normalizeWavevector {d : ℕ} (kVal : ℝ)
    (κ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (kVal / ‖κ‖) • κ
theorem normalizeWavevector_def {d : ℕ} (kVal : ℝ) :
    normalizeWavevector (d := d) kVal = fun κ ↦ (kVal / ‖κ‖) • κ := rfl

@[simp, grind =]
theorem normalizeWavevector_apply {d : ℕ} (kVal : ℝ) (κ : EuclideanSpace ℝ (Fin d)) :
    normalizeWavevector kVal κ = (kVal / ‖κ‖) • κ := rfl

/-- When `0 ≤ kVal` and `κ ≠ 0`, `normalizeWavevector kVal κ` has Euclidean norm `kVal`. -/
theorem norm_normalizeWavevector {d : ℕ} {kVal : ℝ} {κ : EuclideanSpace ℝ (Fin d)}
    (hk : 0 ≤ kVal) (hκ : κ ≠ 0) :
    ‖normalizeWavevector kVal κ‖ = kVal := by
  have hnorm : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  rw [normalizeWavevector_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hk hnorm.le), div_mul_cancel₀ _ hnorm.ne']

/-- First-stage normalized spatial ray direction `q_x = κ_norm / k(x)` in the mixed-step Heun
ray-tracing iteration. -/
noncomputable def normalizedRayFirstPosDir {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (k y.1)⁻¹ • normalizeWavevector (k y.1) y.2
theorem normalizedRayFirstPosDir_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) :
    normalizedRayFirstPosDir k = fun y ↦ (k y.1)⁻¹ • normalizeWavevector (k y.1) y.2 := rfl
@[simp, grind =] theorem normalizedRayFirstPosDir_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    normalizedRayFirstPosDir k y = (k y.1)⁻¹ • normalizeWavevector (k y.1) y.2 := rfl

/-- Auxiliary predictor ray position `x' = x + Δs • q_x` in the direction-normalized Heun step. -/
noncomputable def normalizedRayAuxPos {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y.1 + Δs • normalizedRayFirstPosDir k y
theorem normalizedRayAuxPos_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ) :
    normalizedRayAuxPos k Δs = fun y ↦ y.1 + Δs • normalizedRayFirstPosDir k y := rfl

@[simp, grind =]
theorem normalizedRayAuxPos_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    normalizedRayAuxPos k Δs y = y.1 + Δs • normalizedRayFirstPosDir k y := rfl

/-- Unnormalized predictor wavevector `κ'_raw = κ_norm + Δs • ∇k(x)` prior to auxiliary sphere
projection. -/
noncomputable def normalizedRayAuxRawWavevec {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  normalizeWavevector (k y.1) y.2 + Δs • gradient k y.1
theorem normalizedRayAuxRawWavevec_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ) :
    normalizedRayAuxRawWavevec k Δs =
      fun y ↦ normalizeWavevector (k y.1) y.2 + Δs • gradient k y.1 := rfl

@[simp, grind =]
theorem normalizedRayAuxRawWavevec_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    normalizedRayAuxRawWavevec k Δs y =
      normalizeWavevector (k y.1) y.2 + Δs • gradient k y.1 := rfl

/-- Second-stage normalized spatial ray direction `q_x' = κ' / k(x')` in the direction-normalized
Heun step. -/
noncomputable def normalizedRaySecondPosDir {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let k' := k (normalizedRayAuxPos k Δs y)
  k'⁻¹ • normalizeWavevector k' (normalizedRayAuxRawWavevec k Δs y)
theorem normalizedRaySecondPosDir_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ) :
    normalizedRaySecondPosDir k Δs = fun y ↦
      let k' := k (normalizedRayAuxPos k Δs y)
      k'⁻¹ • normalizeWavevector k' (normalizedRayAuxRawWavevec k Δs y) := rfl

@[simp, grind =]
theorem normalizedRaySecondPosDir_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    normalizedRaySecondPosDir k Δs y =
      (k (normalizedRayAuxPos k Δs y))⁻¹ •
        normalizeWavevector (k (normalizedRayAuxPos k Δs y))
          (normalizedRayAuxRawWavevec k Δs y) := rfl

/-- One iteration of the direction-normalized Heun ray-tracing step: normalizes `κ` to magnitude
`k(x)`, advances an Euler predictor to `x' = x + Δs • q_x` and `κ'_raw = κ_norm + Δs • ∇k(x)`,
normalizes `κ'` to magnitude `k(x')` to form `q_x' = κ' / k(x')`, and averages the two stage
slopes `(q_x, q_κ)` and `(q_x', q_κ')`. -/
noncomputable def normalizedRayHeunStep {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let κNorm := (k y.1 / ‖y.2‖) • y.2
  let qx := (k y.1)⁻¹ • κNorm
  let qκ := gradient k y.1
  let x' := y.1 + Δs • qx
  let k' := k x'
  let κ'Raw := κNorm + Δs • qκ
  let κ' := (k' / ‖κ'Raw‖) • κ'Raw
  let qx' := k'⁻¹ • κ'
  let qκ' := gradient k x'
  (y.1 + (Δs / 2) • (qx + qx'), κNorm + (Δs / 2) • (qκ + qκ'))
theorem normalizedRayHeunStep_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ) :
    normalizedRayHeunStep k Δs = fun y ↦
      let κNorm := (k y.1 / ‖y.2‖) • y.2
      let qx := (k y.1)⁻¹ • κNorm
      let qκ := gradient k y.1
      let x' := y.1 + Δs • qx
      let k' := k x'
      let κ'Raw := κNorm + Δs • qκ
      let κ' := (k' / ‖κ'Raw‖) • κ'Raw
      let qx' := k'⁻¹ • κ'
      let qκ' := gradient k x'
      (y.1 + (Δs / 2) • (qx + qx'), κNorm + (Δs / 2) • (qκ + qκ')) := rfl

@[simp, grind =]
theorem normalizedRayHeunStep_fst {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (normalizedRayHeunStep k Δs y).1 =
      y.1 + (Δs / 2) • (normalizedRayFirstPosDir k y + normalizedRaySecondPosDir k Δs y) := rfl

@[simp, grind =]
theorem normalizedRayHeunStep_snd {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (normalizedRayHeunStep k Δs y).2 =
      normalizeWavevector (k y.1) y.2 +
        (Δs / 2) • (gradient k y.1 + gradient k (normalizedRayAuxPos k Δs y)) := rfl

/-- When `k(x) ≠ 0`, `normalizedRayFirstPosDir k y` simplifies to the unit vector `‖κ‖⁻¹ • κ`. -/
theorem normalizedRayFirstPosDir_eq_inv_norm_smul {d : ℕ} {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hk : k y.1 ≠ 0) :
    normalizedRayFirstPosDir k y = ‖y.2‖⁻¹ • y.2 := by
  rw [normalizedRayFirstPosDir_apply, normalizeWavevector_apply, smul_smul,
    inv_mul_eq_div, div_div_cancel_left₀ hk]

/-- Unit-speed invariant for the first stage direction `q_x`: when `0 < k(x)` and `κ ≠ 0`,
`‖normalizedRayFirstPosDir k y‖ = 1`. -/
theorem norm_normalizedRayFirstPosDir {d : ℕ} {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hk : 0 < k y.1) (hκ : y.2 ≠ 0) :
    ‖normalizedRayFirstPosDir k y‖ = 1 := by
  have hnorm : 0 < ‖y.2‖ := norm_pos_iff.mpr hκ
  rw [normalizedRayFirstPosDir_eq_inv_norm_smul hk.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']

/-- Unit-speed invariant for the auxiliary stage direction `q_x'`: when `0 < k(x')` and
`κ'_raw ≠ 0`, `‖normalizedRaySecondPosDir k Δs y‖ = 1`. -/
theorem norm_normalizedRaySecondPosDir {d : ℕ} {k : EuclideanSpace ℝ (Fin d) → ℝ} {Δs : ℝ}
    {y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hk' : 0 < k (normalizedRayAuxPos k Δs y))
    (hκ' : normalizedRayAuxRawWavevec k Δs y ≠ 0) :
    ‖normalizedRaySecondPosDir k Δs y‖ = 1 := by
  have hnorm : 0 < ‖normalizedRayAuxRawWavevec k Δs y‖ := norm_pos_iff.mpr hκ'
  rw [normalizedRaySecondPosDir_apply, normalizeWavevector_apply, smul_smul, inv_mul_eq_div,
    div_div_cancel_left₀ hk'.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']

/-- Stage unit-speed invariants and spatial step-length bound for `normalizedRayHeunStep`: when
`0 < k(x)`, `κ ≠ 0`, `0 < k(x')`, and `κ'_raw ≠ 0`, both stage directions `q_x` and `q_x'` have
exact unit Euclidean norm and the position increment has norm at most `|Δs|`. -/
theorem norm_normalizedRayHeunStep_fst_sub_le {d : ℕ} {k : EuclideanSpace ℝ (Fin d) → ℝ}
    {Δs : ℝ} {y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hk : 0 < k y.1) (hκ : y.2 ≠ 0)
    (hk' : 0 < k (normalizedRayAuxPos k Δs y))
    (hκ' : normalizedRayAuxRawWavevec k Δs y ≠ 0) :
    ‖normalizedRayFirstPosDir k y‖ = 1 ∧
      ‖normalizedRaySecondPosDir k Δs y‖ = 1 ∧
      ‖(normalizedRayHeunStep k Δs y).1 - y.1‖ ≤ |Δs| := by
  have h1 := norm_normalizedRayFirstPosDir hk hκ
  have h2 := norm_normalizedRaySecondPosDir hk' hκ'
  refine ⟨h1, h2, ?_⟩
  rw [normalizedRayHeunStep_fst, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hsum : ‖normalizedRayFirstPosDir k y + normalizedRaySecondPosDir k Δs y‖ ≤ 2 := by
    linarith [norm_add_le (normalizedRayFirstPosDir k y) (normalizedRaySecondPosDir k Δs y)]
  calc (|Δs| / 2) * ‖normalizedRayFirstPosDir k y + normalizedRaySecondPosDir k Δs y‖
      ≤ (|Δs| / 2) * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = |Δs| := by ring

private lemma gradient_const_zero {d : ℕ} (k₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ k₀) x = 0 := by
  have hf : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ k₀) x = 0 :=
    (hasFDerivAt_const k₀ x).fderiv
  ext i
  have hcoord : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ k₀) x i =
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ k₀) x (EuclideanSpace.single i 1) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial]
  rw [hcoord, hf]
  simp

/-- Homogeneous-medium exactness of `normalizedRayHeunStep`: in a constant positive wavenumber
medium `k(x) = k₀ > 0` with nonzero initial wavevector `κ ≠ 0`, `normalizedRayHeunStep` advances
`x` along the exact straight-line ray `x + Δs • (‖κ‖⁻¹ • κ)` and preserves the normalized
wavevector magnitude `‖κ_next‖ = k₀`. -/
theorem normalizedRayHeunStep_const_wavenumber {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀) (Δs : ℝ)
    {y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hκ : y.2 ≠ 0) :
    (normalizedRayHeunStep (fun _ ↦ k₀) Δs y).1 = y.1 + Δs • (‖y.2‖⁻¹ • y.2) ∧
      (normalizedRayHeunStep (fun _ ↦ k₀) Δs y).2 = (k₀ / ‖y.2‖) • y.2 ∧
      ‖(normalizedRayHeunStep (fun _ ↦ k₀) Δs y).2‖ = k₀ := by
  have hκNorm_norm : ‖normalizeWavevector k₀ y.2‖ = k₀ := norm_normalizeWavevector hk₀.le hκ
  have hgrad1 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ k₀) y.1 = 0 :=
    gradient_const_zero k₀ y.1
  have hgrad2 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ k₀)
      (normalizedRayAuxPos (fun _ ↦ k₀) Δs y) = 0 :=
    gradient_const_zero k₀ _
  have hraw : normalizedRayAuxRawWavevec (fun _ ↦ k₀) Δs y = normalizeWavevector k₀ y.2 := by
    rw [normalizedRayAuxRawWavevec_apply, hgrad1, smul_zero, add_zero]
  have hdir1 : normalizedRayFirstPosDir (fun _ ↦ k₀) y = ‖y.2‖⁻¹ • y.2 :=
    normalizedRayFirstPosDir_eq_inv_norm_smul hk₀.ne'
  have hdir2 : normalizedRaySecondPosDir (fun _ ↦ k₀) Δs y = ‖y.2‖⁻¹ • y.2 := by
    rw [normalizedRaySecondPosDir_apply, hraw, normalizeWavevector_apply, hκNorm_norm,
      div_self hk₀.ne', one_smul, normalizeWavevector_apply, smul_smul, inv_mul_eq_div,
      div_div_cancel_left₀ hk₀.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [normalizedRayHeunStep_fst, hdir1, hdir2, ← two_smul ℝ (‖y.2‖⁻¹ • y.2), smul_smul]
    congr 2
    ring
  · rw [normalizedRayHeunStep_snd, hgrad1, hgrad2, add_zero, smul_zero, add_zero,
      normalizeWavevector_apply]
  · rw [normalizedRayHeunStep_snd, hgrad1, hgrad2, add_zero, smul_zero, add_zero]
    exact hκNorm_norm

/-- Multi-step direction-normalized Heun rollout `normalizedRayHeunIterate k Δs y₀ n` iterating
`normalizedRayHeunStep k Δs` for `n` steps from initial phase state `y₀ = (x_e, κ_e)`. -/
noncomputable def normalizedRayHeunIterate {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δs : ℝ) (y₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (normalizedRayHeunStep k Δs)^[n] y₀
theorem normalizedRayHeunIterate_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    normalizedRayHeunIterate k Δs y₀ = fun n ↦ (normalizedRayHeunStep k Δs)^[n] y₀ := rfl

@[simp, grind =]
theorem normalizedRayHeunIterate_zero {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    normalizedRayHeunIterate k Δs y₀ 0 = y₀ := rfl

@[simp, grind =]
theorem normalizedRayHeunIterate_succ {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (Δs : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    normalizedRayHeunIterate k Δs y₀ (n + 1) =
      normalizedRayHeunStep k Δs (normalizedRayHeunIterate k Δs y₀ n) :=
  Function.iterate_succ_apply' (normalizedRayHeunStep k Δs) n y₀

/-- Multi-step homogeneous-medium exactness of `normalizedRayHeunIterate`: for `k(x) = k₀ > 0` and
`κ₀ ≠ 0`, after `n ≥ 1` steps `normalizedRayHeunIterate` reaches
`x₀ + (n * Δs) • (‖κ₀‖⁻¹ • κ₀)` with wavevector `(k₀ / ‖κ₀‖) • κ₀` of exact norm `k₀`. -/
theorem normalizedRayHeunIterate_const_wavenumber {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀) (Δs : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hκ₀ : y₀.2 ≠ 0) :
    ∀ n : ℕ, 1 ≤ n →
      (normalizedRayHeunIterate (fun _ ↦ k₀) Δs y₀ n).1 =
          y₀.1 + ((n : ℝ) * Δs) • (‖y₀.2‖⁻¹ • y₀.2) ∧
        (normalizedRayHeunIterate (fun _ ↦ k₀) Δs y₀ n).2 = (k₀ / ‖y₀.2‖) • y₀.2 ∧
        ‖(normalizedRayHeunIterate (fun _ ↦ k₀) Δs y₀ n).2‖ = k₀ := by
  intro n hn
  induction n with
  | zero => exact absurd hn (by omega)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using normalizedRayHeunStep_const_wavenumber hk₀ Δs hκ₀
    · obtain ⟨ih1, ih2, ih3⟩ := ih hm
      have hne : (normalizedRayHeunIterate (fun _ ↦ k₀) Δs y₀ m).2 ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at ih3
        linarith
      obtain ⟨hs1, hs2, hs3⟩ := normalizedRayHeunStep_const_wavenumber hk₀ Δs hne
      have hunit : ‖(k₀ / ‖y₀.2‖) • y₀.2‖⁻¹ • ((k₀ / ‖y₀.2‖) • y₀.2) = ‖y₀.2‖⁻¹ • y₀.2 := by
        have hnorm : ‖(k₀ / ‖y₀.2‖) • y₀.2‖ = k₀ := by
          simpa [normalizeWavevector_apply] using norm_normalizeWavevector hk₀.le hκ₀
        rw [hnorm, smul_smul, inv_mul_eq_div, div_div_cancel_left₀ hk₀.ne']
      have hnorm2 : (k₀ / ‖(k₀ / ‖y₀.2‖) • y₀.2‖) • ((k₀ / ‖y₀.2‖) • y₀.2) =
          (k₀ / ‖y₀.2‖) • y₀.2 := by
        have hnorm : ‖(k₀ / ‖y₀.2‖) • y₀.2‖ = k₀ := by
          simpa [normalizeWavevector_apply] using norm_normalizeWavevector hk₀.le hκ₀
        rw [hnorm, div_self hk₀.ne', one_smul]
      rw [normalizedRayHeunIterate_succ]
      refine ⟨?_, ?_, hs3⟩
      · rw [hs1, ih1, ih2, hunit, add_assoc, ← add_smul]
        congr 2; push_cast; ring
      · rw [hs2, ih2, hnorm2]

end HeunRayTracing

/-! ### 2. Sections 5.4, 5.5 & 6.1: Ray Linking, Sampled Arc-Length Coordinates, and Absorption -/

section RayLinkingAndSampling

/-- One-dimensional two-point ray-linking shooting residual `θ_recv(θ) - θ_target` for an initial
radiation angle `θ`. -/
def shootingAngleResidual (θRecv : ℝ → ℝ) (θTarget θ : ℝ) : ℝ :=
  θRecv θ - θTarget
theorem shootingAngleResidual_def (θRecv : ℝ → ℝ) (θTarget : ℝ) :
    shootingAngleResidual θRecv θTarget = fun θ ↦ θRecv θ - θTarget := rfl

@[grind =]
theorem shootingAngleResidual_apply (θRecv : ℝ → ℝ) (θTarget θ : ℝ) :
    shootingAngleResidual θRecv θTarget θ = θRecv θ - θTarget := rfl

@[simp, grind =] theorem shootingAngleResidual_eq_zero_iff (θRecv : ℝ → ℝ) (θTarget θ : ℝ) :
    shootingAngleResidual θRecv θTarget θ = 0 ↔ θRecv θ = θTarget :=
  sub_eq_zero

/-- One secant ray-linking update on `shootingAngleResidual θRecv θTarget` from initial guesses
`(θ₀, θ₁)`. -/
noncomputable def secantRayLinkStep (θRecv : ℝ → ℝ) (θTarget θ₀ θ₁ : ℝ) : ℝ :=
  Optimization.secantStep (shootingAngleResidual θRecv θTarget) θ₀ θ₁
theorem secantRayLinkStep_def (θRecv : ℝ → ℝ) (θTarget : ℝ) :
    secantRayLinkStep θRecv θTarget =
      fun θ₀ θ₁ ↦ Optimization.secantStep (shootingAngleResidual θRecv θTarget) θ₀ θ₁ := rfl
@[simp, grind =] theorem secantRayLinkStep_apply (θRecv : ℝ → ℝ) (θTarget θ₀ θ₁ : ℝ) :
    secantRayLinkStep θRecv θTarget θ₀ θ₁ =
      Optimization.secantStep (shootingAngleResidual θRecv θTarget) θ₀ θ₁ := rfl

/-- Two-point secant ray-linking trajectory initialized at `(θ₀, θ₁)`. -/
noncomputable def secantRayLinkIter (θRecv : ℝ → ℝ) (θTarget θ₀ θ₁ : ℝ) (n : ℕ) : ℝ :=
  Optimization.secantIter (shootingAngleResidual θRecv θTarget) θ₀ θ₁ n
theorem secantRayLinkIter_def (θRecv : ℝ → ℝ) (θTarget θ₀ θ₁ : ℝ) :
    secantRayLinkIter θRecv θTarget θ₀ θ₁ =
      Optimization.secantIter (shootingAngleResidual θRecv θTarget) θ₀ θ₁ := rfl
@[simp, grind =] theorem secantRayLinkIter_apply (θRecv : ℝ → ℝ) (θTarget θ₀ θ₁ : ℝ) (n : ℕ) :
    secantRayLinkIter θRecv θTarget θ₀ θ₁ n =
      Optimization.secantIter (shootingAngleResidual θRecv θTarget) θ₀ θ₁ n := rfl

/-- Exact one-step convergence of `secantRayLinkStep` for any non-constant affine reception-angle
map `θ ↦ a * θ + b` (`a ≠ 0`) from distinct initial angles `θ₁ ≠ θ₀`. -/
theorem shootingAngleResidual_secantRayLinkStep_affine {a b θTarget θ₀ θ₁ : ℝ}
    (ha : a ≠ 0) (hθ : θ₁ ≠ θ₀) :
    shootingAngleResidual (fun θ ↦ a * θ + b) θTarget
        (secantRayLinkStep (fun θ ↦ a * θ + b) θTarget θ₀ θ₁) = 0 := by
  have hEq : shootingAngleResidual (fun θ ↦ a * θ + b) θTarget = fun θ ↦ a * θ + (b - θTarget) :=
    funext fun θ ↦ by rw [shootingAngleResidual_apply]; ring
  rw [secantRayLinkStep_apply, hEq]
  exact Optimization.affine_secantStep_eq_zero ha hθ

/-- Regula Falsi root-finding update `(a * f b - b * f a) / (f b - f a)` on a sign-changing
bracket `[a, b]`. -/
noncomputable def regulaFalsiStep (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (a * f b - b * f a) / (f b - f a)
theorem regulaFalsiStep_def (f : ℝ → ℝ) :
    regulaFalsiStep f = fun a b ↦ (a * f b - b * f a) / (f b - f a) := rfl
@[simp, grind =] theorem regulaFalsiStep_apply (f : ℝ → ℝ) (a b : ℝ) :
    regulaFalsiStep f a b = (a * f b - b * f a) / (f b - f a) := rfl

/-- Whenever `f b ≠ f a`, `regulaFalsiStep f a b` coincides with `Optimization.secantStep f a b`. -/
theorem regulaFalsiStep_eq_secantStep {f : ℝ → ℝ} {a b : ℝ} (hf : f b ≠ f a) :
    regulaFalsiStep f a b = Optimization.secantStep f a b :=
  (Optimization.secantStep_eq_weighted_avg hf).symm

/-- Strict interior bracket containment: if `a < b` and `f a * f b < 0`, then
`regulaFalsiStep f a b ∈ Set.Ioo a b`. -/
theorem regulaFalsiStep_mem_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hbr : f a * f b < 0) :
    regulaFalsiStep f a b ∈ Set.Ioo a b := by
  rw [regulaFalsiStep_apply, Set.mem_Ioo]
  rcases lt_trichotomy (f b - f a) 0 with hneg | heq | hpos
  · have hfb : f b < 0 := by nlinarith
    have hfa : 0 < f a := by nlinarith
    exact ⟨(lt_div_iff_of_neg hneg).mpr (by nlinarith), (div_lt_iff_of_neg hneg).mpr (by nlinarith)⟩
  · have hfb : f b = f a := sub_eq_zero.mp heq
    rw [hfb] at hbr
    exact False.elim (lt_irrefl 0 (lt_of_le_of_lt (mul_self_nonneg (f a)) hbr))
  · have hfa : f a < 0 := by nlinarith
    have hfb : 0 < f b := by nlinarith
    exact ⟨(lt_div_iff₀ hpos).mpr (by nlinarith), (div_lt_iff₀ hpos).mpr (by nlinarith)⟩

/-- Sign-bracket preservation of Regula Falsi: whenever `f a * f b < 0`, at least one of the two
sub-brackets `[a, c]` or `[c, b]` (`c = regulaFalsiStep f a b`) preserves opposite endpoint signs
`f a * f c ≤ 0 ∨ f c * f b ≤ 0`. -/
theorem regulaFalsiStep_bracket_preserved {f : ℝ → ℝ} {a b : ℝ} (hbr : f a * f b < 0) :
    let c := regulaFalsiStep f a b
    f a * f c ≤ 0 ∨ f c * f b ≤ 0 := by
  intro c
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  have hprod : 0 < (f a * f c) * (f c * f b) := mul_pos h1 h2
  nlinarith [sq_nonneg (f c)]

/-- Sampled arc-length coordinates `s_m` (`m ∈ {0, ..., M}`) along a linked ray with uniform
interior step `Δs` and terminal reception-matching step `Δs'`. -/
def sampledRayArcLength (M : ℕ) (Δs Δs' : ℝ) (m : ℕ) : ℝ :=
  if m < M then (m : ℝ) * Δs else ((M - 1 : ℕ) : ℝ) * Δs + Δs'
theorem sampledRayArcLength_def (M : ℕ) (Δs Δs' : ℝ) :
    sampledRayArcLength M Δs Δs' =
      fun m ↦ if m < M then (m : ℝ) * Δs else ((M - 1 : ℕ) : ℝ) * Δs + Δs' := rfl

theorem sampledRayArcLength_apply (M : ℕ) (Δs Δs' : ℝ) (m : ℕ) :
    sampledRayArcLength M Δs Δs' m =
      if m < M then (m : ℝ) * Δs else ((M - 1 : ℕ) : ℝ) * Δs + Δs' := rfl

@[simp, grind =] theorem sampledRayArcLength_of_lt {M m : ℕ} (hm : m < M) (Δs Δs' : ℝ) :
    sampledRayArcLength M Δs Δs' m = (m : ℝ) * Δs := by
  rw [sampledRayArcLength_apply, ite_eq_left hm]

@[simp, grind =] theorem sampledRayArcLength_self (M : ℕ) (Δs Δs' : ℝ) :
    sampledRayArcLength M Δs Δs' M = ((M - 1 : ℕ) : ℝ) * Δs + Δs' := by
  rw [sampledRayArcLength_apply, ite_eq_right (lt_irrefl M)]

/-- Initial arc length at the emitter (`m = 0`) vanishes whenever `1 ≤ M`. -/
theorem sampledRayArcLength_zero {M : ℕ} (hM : 1 ≤ M) (Δs Δs' : ℝ) :
    sampledRayArcLength M Δs Δs' 0 = 0 := by
  rw [sampledRayArcLength_of_lt (Nat.pos_of_ne_zero (by omega))]
  simp

/-- Terminal step identity `s_M - s_{M - 1} = Δs'` matching the reception point when `1 ≤ M`. -/
theorem sampledRayArcLength_terminal_step {M : ℕ} (hM : 1 ≤ M) (Δs Δs' : ℝ) :
    sampledRayArcLength M Δs Δs' M - sampledRayArcLength M Δs Δs' (M - 1) = Δs' := by
  rw [sampledRayArcLength_self, sampledRayArcLength_of_lt (by omega : M - 1 < M)]
  ring

/-- Monotonicity of `sampledRayArcLength M Δs Δs'` across `{0, ..., M}` when `1 ≤ M`, `0 ≤ Δs`,
and `0 ≤ Δs'`. -/
theorem sampledRayArcLength_mono_on {M : ℕ} (hM : 1 ≤ M) {Δs Δs' : ℝ}
    (hΔs : 0 ≤ Δs) (hΔs' : 0 ≤ Δs') {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ M) :
    sampledRayArcLength M Δs Δs' m₁ ≤ sampledRayArcLength M Δs Δs' m₂ := by
  rcases eq_or_lt_of_le hm₂ with rfl | hm₂_lt
  · rcases eq_or_lt_of_le hm₁₂ with rfl | hm₁_lt
    · exact le_rfl
    · rw [sampledRayArcLength_of_lt hm₁_lt, sampledRayArcLength_self]
      have hle : (m₁ : ℝ) ≤ ((m₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m₁ ≤ m₂ - 1)
      linarith [mul_le_mul_of_nonneg_right hle hΔs]
  · rw [sampledRayArcLength_of_lt (hm₁₂.trans_lt hm₂_lt), sampledRayArcLength_of_lt hm₂_lt]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm₁₂) hΔs

/-- Uniform step bound `s_{m + 1} - s_m ≤ Δs` for every `m < M` (`1 ≤ M`) when `Δs' ≤ Δs`. -/
theorem sampledRayArcLength_step_le {M m : ℕ} (hM : 1 ≤ M) (hm : m < M) {Δs Δs' : ℝ}
    (hΔs' : Δs' ≤ Δs) :
    sampledRayArcLength M Δs Δs' (m + 1) - sampledRayArcLength M Δs Δs' m ≤ Δs := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with heq | hlt
  · have hm_eq : m = M - 1 := by omega
    subst hm_eq
    rw [show M - 1 + 1 = M by omega, sampledRayArcLength_terminal_step hM]
    exact hΔs'
  · rw [sampledRayArcLength_of_lt hlt, sampledRayArcLength_of_lt hm]
    push_cast
    linarith

/-- Sampled 2D heterogeneous Green's function
`A(x(s_m, θ)) * exp(i * (φ(x(s_m, θ)) + π / 4))` along a linked ray `xRay`. -/
noncomputable def sampledGreens2D (A φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (sₘ θ : ℝ) : ℂ :=
  (A (xRay sₘ θ) : ℂ) * Complex.exp (Complex.I * ((φ (xRay sₘ θ) : ℂ) + (Real.pi / 4 : ℂ)))
theorem sampledGreens2D_def (A φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    sampledGreens2D A φ xRay = fun sₘ θ ↦
      (A (xRay sₘ θ) : ℂ) *
        Complex.exp (Complex.I * ((φ (xRay sₘ θ) : ℂ) + (Real.pi / 4 : ℂ))) := rfl
@[simp, grind =] theorem sampledGreens2D_apply (A φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (sₘ θ : ℝ) :
    sampledGreens2D A φ xRay sₘ θ =
      (A (xRay sₘ θ) : ℂ) *
        Complex.exp (Complex.I * ((φ (xRay sₘ θ) : ℂ) + (Real.pi / 4 : ℂ))) := rfl

/-- Modulus identity `‖sampledGreens2D A φ xRay sₘ θ‖ = |A (xRay sₘ θ)|`. -/
theorem norm_sampledGreens2D (A φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (sₘ θ : ℝ) :
    ‖sampledGreens2D A φ xRay sₘ θ‖ = |A (xRay sₘ θ)| := by
  rw [sampledGreens2D_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * ((φ (xRay sₘ θ) : ℂ) + (Real.pi / 4 : ℂ)) =
      (((φ (xRay sₘ θ) + Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Discretised acoustic absorption factor `exp(-∫_{s₀}^{s_m} α(x(s, θ)) ds)` along a linked ray. -/
noncomputable def sampledRayAbsorption (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ sₘ θ : ℝ) : ℝ :=
  Real.exp (-∫ s in s₀..sₘ, α (xRay s θ))
theorem sampledRayAbsorption_def (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    sampledRayAbsorption α xRay = fun s₀ sₘ θ ↦ Real.exp (-∫ s in s₀..sₘ, α (xRay s θ)) := rfl

theorem sampledRayAbsorption_apply (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ sₘ θ : ℝ) :
    sampledRayAbsorption α xRay s₀ sₘ θ = Real.exp (-∫ s in s₀..sₘ, α (xRay s θ)) := rfl

/-- At the emission point `s_m = s₀`, the accumulated ray absorption factor equals `1`. -/
@[simp, grind =] theorem sampledRayAbsorption_self (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ θ : ℝ) :
    sampledRayAbsorption α xRay s₀ s₀ θ = 1 := by
  rw [sampledRayAbsorption_apply, intervalIntegral.integral_same, neg_zero, Real.exp_zero]

/-- Multiplicative semigroup law of `sampledRayAbsorption` along adjacent ray segments under
interval integrability. -/
theorem sampledRayAbsorption_mul {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    {xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ s₁ s₂ θ : ℝ}
    (h01 : IntervalIntegrable (fun s ↦ α (xRay s θ)) MeasureTheory.volume s₀ s₁)
    (h12 : IntervalIntegrable (fun s ↦ α (xRay s θ)) MeasureTheory.volume s₁ s₂) :
    sampledRayAbsorption α xRay s₀ s₁ θ * sampledRayAbsorption α xRay s₁ s₂ θ =
      sampledRayAbsorption α xRay s₀ s₂ θ := by
  rw [sampledRayAbsorption_apply, sampledRayAbsorption_apply, sampledRayAbsorption_apply,
    ← Real.exp_add, ← neg_add, intervalIntegral.integral_add_adjacent_intervals h01 h12]

end RayLinkingAndSampling

/-! ### 3. Sections 6.2 & 6.3: Ray Jacobian, Polar/Caustic Benchmarks, Finite Differences & KMAH -/

section RayJacobianAndSpreading

/-- The `2 × 2` ray-to-Cartesian transformation matrix `Q_{i, i'} = ∂x_i / ∂γ_{i'}` with ray
coordinates `γ = (θ, s)`, whose column `0` is `∂_θ x(s, θ)` and column `1` is `∂_s x(s, θ)`. -/
noncomputable def rayTransformMatrix (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match j.1 with
    | 0 => deriv (fun θ' ↦ xRay s θ') θ i
    | _ => deriv (fun s' ↦ xRay s' θ) s i
theorem rayTransformMatrix_def (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    rayTransformMatrix xRay = fun s θ ↦ Matrix.of fun i j : Fin 2 ↦
      match j.1 with
      | 0 => deriv (fun θ' ↦ xRay s θ') θ i
      | _ => deriv (fun s' ↦ xRay s' θ) s i := rfl

@[simp, grind =] theorem rayTransformMatrix_col_zero (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s θ : ℝ) (i : Fin 2) :
    rayTransformMatrix xRay s θ i 0 = deriv (fun θ' ↦ xRay s θ') θ i := rfl

@[simp, grind =] theorem rayTransformMatrix_col_one (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s θ : ℝ) (i : Fin 2) :
    rayTransformMatrix xRay s θ i 1 = deriv (fun s' ↦ xRay s' θ) s i := rfl

/-- The 2D ray Jacobian `J(s, θ) = det Q(s, θ)` measuring signed infinitesimal ray-tube cross
section. -/
noncomputable def rayJacobian (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) : ℝ :=
  (rayTransformMatrix xRay s θ).det
theorem rayJacobian_def (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    rayJacobian xRay = fun s θ ↦ (rayTransformMatrix xRay s θ).det := rfl

theorem rayJacobian_apply (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    rayJacobian xRay s θ = (rayTransformMatrix xRay s θ).det := rfl

/-- Exact equivalence of the column-matrix determinant `det Q` and the transposed row-matrix
determinant `det ([∂_θ x, ∂_s x]^T)`. -/
theorem rayJacobian_eq_det_transpose (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    rayJacobian xRay s θ = (rayTransformMatrix xRay s θ)ᵀ.det :=
  (Matrix.det_transpose (rayTransformMatrix xRay s θ)).symm

/-- Explicit `2 × 2` cross-product formula `(∂_θ x_0)(∂_s x_1) - (∂_s x_0)(∂_θ x_1)` for
`rayJacobian`. -/
theorem rayJacobian_eq_cross (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    rayJacobian xRay s θ =
      deriv (fun θ' ↦ xRay s θ') θ 0 * deriv (fun s' ↦ xRay s' θ) s 1 -
        deriv (fun s' ↦ xRay s' θ) s 0 * deriv (fun θ' ↦ xRay s θ') θ 1 := by
  rw [rayJacobian_apply, Matrix.det_fin_two]
  simp only [Fin.isValue, rayTransformMatrix_col_zero, rayTransformMatrix_col_one]

/-- Unit polar radiation vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1
theorem polarUnitVec_def :
    polarUnitVec = fun θ ↦
      Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1 := rfl

@[simp, grind =] theorem polarUnitVec_zero (θ : ℝ) : polarUnitVec θ 0 = Real.cos θ := by
  simp [polarUnitVec]

@[simp, grind =] theorem polarUnitVec_one (θ : ℝ) : polarUnitVec θ 1 = Real.sin θ := by
  simp [polarUnitVec]

@[simp, grind =] theorem norm_polarUnitVec (θ : ℝ) : ‖polarUnitVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, polarUnitVec_zero, polarUnitVec_one, Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma hasDerivAt_polarUnitVec (θ : ℝ) :
    HasDerivAt polarUnitVec
      ((-Real.sin θ) • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single 1 1) θ :=
  ((Real.hasDerivAt_cos θ).smul_const (EuclideanSpace.single 0 1)).add
    ((Real.hasDerivAt_sin θ).smul_const (EuclideanSpace.single 1 1))

/-- Homogeneous straight polar ray family `x(s, θ) = x_e + s • (cos θ, sin θ)` emanating from
emitter `x_e`. -/
noncomputable def straightPolarRay (xₑ : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  xₑ + s • polarUnitVec θ
theorem straightPolarRay_def (xₑ : EuclideanSpace ℝ (Fin 2)) :
    straightPolarRay xₑ = fun s θ ↦ xₑ + s • polarUnitVec θ := rfl
@[simp, grind =] theorem straightPolarRay_apply (xₑ : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    straightPolarRay xₑ s θ = xₑ + s • polarUnitVec θ := rfl

/-- Exact ray Jacobian `J(s, θ) = -s` on homogeneous straight polar rays `straightPolarRay xₑ`. -/
@[simp, grind =] theorem rayJacobian_straightPolarRay (xₑ : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    rayJacobian (straightPolarRay xₑ) s θ = -s := by
  have hdθ : HasDerivAt (fun θ' ↦ straightPolarRay xₑ s θ')
      (s • ((-Real.sin θ) • EuclideanSpace.single 0 1 +
        Real.cos θ • EuclideanSpace.single 1 1)) θ :=
    ((hasDerivAt_polarUnitVec θ).const_smul s).const_add xₑ
  have hds : HasDerivAt (fun s' ↦ straightPolarRay xₑ s' θ) (polarUnitVec θ) s :=
    (((hasDerivAt_id' s).smul_const (polarUnitVec θ)).const_add xₑ).congr_deriv (by simp)
  rw [rayJacobian_eq_cross, hdθ.deriv, hds.deriv]
  simp only [Fin.isValue, polarUnitVec_zero, polarUnitVec_one, PiLp.smul_apply, PiLp.add_apply,
    EuclideanSpace.single, PiLp.single_eq_same,
    PiLp.single_eq_of_ne (2 : ENNReal) (by decide : (0 : Fin 2) ≠ 1),
    PiLp.single_eq_of_ne (2 : ENNReal) (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one]
  linear_combination -s * Real.sin_sq_add_cos_sq θ

/-- Vanishing of the straight-ray Jacobian at the emitter `s = 0` and strict positivity of
`|J(s, θ)| = s` for `0 < s`. -/
theorem rayJacobian_straightPolarRay_emitter_and_pos (xₑ : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    rayJacobian (straightPolarRay xₑ) 0 θ = 0 ∧
      |rayJacobian (straightPolarRay xₑ) s θ| = s ∧
      0 < |rayJacobian (straightPolarRay xₑ) s θ| := by
  rw [rayJacobian_straightPolarRay, rayJacobian_straightPolarRay, neg_zero, abs_neg,
    abs_of_pos hs]
  exact ⟨rfl, rfl, hs⟩

/-- Converging circular wavefront ray family `x(s, θ) = (R - s) • (cos θ, sin θ)` focusing at a
caustic at arc length `s = R`. -/
noncomputable def convergingWavefrontRay (R s θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (R - s) • polarUnitVec θ
theorem convergingWavefrontRay_def (R : ℝ) :
    convergingWavefrontRay R = fun s θ ↦ (R - s) • polarUnitVec θ := rfl
@[simp, grind =] theorem convergingWavefrontRay_apply (R s θ : ℝ) :
    convergingWavefrontRay R s θ = (R - s) • polarUnitVec θ := rfl

/-- Exact ray Jacobian `J(s, θ) = R - s` on the converging circular wavefront
`convergingWavefrontRay R`, vanishing at the focal caustic `s = R` and strictly reversing sign from
`0 < R - s` (`s < R`) to `R - s < 0` (`R < s`). -/
@[simp, grind =] theorem rayJacobian_convergingWavefrontRay (R s θ : ℝ) :
    rayJacobian (convergingWavefrontRay R) s θ = R - s := by
  have hdθ : HasDerivAt (fun θ' ↦ convergingWavefrontRay R s θ')
      ((R - s) • ((-Real.sin θ) • EuclideanSpace.single 0 1 +
        Real.cos θ • EuclideanSpace.single 1 1)) θ :=
    (hasDerivAt_polarUnitVec θ).const_smul (R - s)
  have hds : HasDerivAt (fun s' ↦ convergingWavefrontRay R s' θ) (-polarUnitVec θ) s :=
    (((hasDerivAt_const s R).sub (hasDerivAt_id' s)).smul_const (polarUnitVec θ)).congr_deriv
      (by simp)
  rw [rayJacobian_eq_cross, hdθ.deriv, hds.deriv]
  simp only [Fin.isValue, polarUnitVec_zero, polarUnitVec_one, PiLp.smul_apply, PiLp.add_apply,
    PiLp.neg_apply, EuclideanSpace.single, PiLp.single_eq_same,
    PiLp.single_eq_of_ne (2 : ENNReal) (by decide : (0 : Fin 2) ≠ 1),
    PiLp.single_eq_of_ne (2 : ENNReal) (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one]
  linear_combination (R - s) * Real.sin_sq_add_cos_sq θ

/-- Second-order central finite-difference approximation `(x(s + Δs, θ) - x(s - Δs, θ)) / (2 * Δs)`
to `∂_s x(s, θ)`. -/
noncomputable def centralDiffArcLength (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s θ Δs : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * Δs)⁻¹ • (xRay (s + Δs) θ - xRay (s - Δs) θ)
theorem centralDiffArcLength_def (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    centralDiffArcLength xRay =
      fun s θ Δs ↦ (2 * Δs)⁻¹ • (xRay (s + Δs) θ - xRay (s - Δs) θ) := rfl
@[simp, grind =] theorem centralDiffArcLength_apply (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s θ Δs : ℝ) :
    centralDiffArcLength xRay s θ Δs = (2 * Δs)⁻¹ • (xRay (s + Δs) θ - xRay (s - Δs) θ) := rfl

/-- Second-order auxiliary-ray central finite-difference approximation
`(x(s, θ + Δθ) - x(s, θ - Δθ)) / (2 * Δθ)` to `∂_θ x(s, θ)`. -/
noncomputable def centralDiffAngle (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s θ Δθ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * Δθ)⁻¹ • (xRay s (θ + Δθ) - xRay s (θ - Δθ))
theorem centralDiffAngle_def (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    centralDiffAngle xRay =
      fun s θ Δθ ↦ (2 * Δθ)⁻¹ • (xRay s (θ + Δθ) - xRay s (θ - Δθ)) := rfl
@[simp, grind =] theorem centralDiffAngle_apply (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s θ Δθ : ℝ) :
    centralDiffAngle xRay s θ Δθ = (2 * Δθ)⁻¹ • (xRay s (θ + Δθ) - xRay s (θ - Δθ)) := rfl

/-- Auxiliary-free ray-linked angular finite difference using modular circular receiver neighbors
`r + 1` and `r - 1` in `Fin Nᵣ`. -/
noncomputable def rayLinkedDiffAngle {Nᵣ : ℕ} [NeZero Nᵣ]
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (θLink : Fin Nᵣ → ℝ)
    (s : ℝ) (r : Fin Nᵣ) : EuclideanSpace ℝ (Fin 2) :=
  (θLink (r + 1) - θLink (r - 1))⁻¹ • (xRay s (θLink (r + 1)) - xRay s (θLink (r - 1)))
theorem rayLinkedDiffAngle_def {Nᵣ : ℕ} [NeZero Nᵣ]
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (θLink : Fin Nᵣ → ℝ) :
    rayLinkedDiffAngle xRay θLink = fun s r ↦
      (θLink (r + 1) - θLink (r - 1))⁻¹ • (xRay s (θLink (r + 1)) - xRay s (θLink (r - 1))) := rfl
@[simp, grind =] theorem rayLinkedDiffAngle_apply {Nᵣ : ℕ} [NeZero Nᵣ]
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (θLink : Fin Nᵣ → ℝ)
    (s : ℝ) (r : Fin Nᵣ) :
    rayLinkedDiffAngle xRay θLink s r =
      (θLink (r + 1) - θLink (r - 1))⁻¹ • (xRay s (θLink (r + 1)) - xRay s (θLink (r - 1))) := rfl

/-- When adjacent linked rays satisfy `θLink (r + 1) = θLink r + Δθ` and
`θLink (r - 1) = θLink r - Δθ`, `rayLinkedDiffAngle` coincides with `centralDiffAngle`. -/
theorem rayLinkedDiffAngle_eq_centralDiffAngle {Nᵣ : ℕ} [NeZero Nᵣ]
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (θLink : Fin Nᵣ → ℝ) (s Δθ : ℝ) (r : Fin Nᵣ)
    (hplus : θLink (r + 1) = θLink r + Δθ) (hminus : θLink (r - 1) = θLink r - Δθ) :
    rayLinkedDiffAngle xRay θLink s r = centralDiffAngle xRay s (θLink r) Δθ := by
  rw [rayLinkedDiffAngle_apply, centralDiffAngle_apply, hplus, hminus,
    show (θLink r + Δθ) - (θLink r - Δθ) = 2 * Δθ by ring]

/-- Coordinate bridge identifying `centralDiffArcLength` with axis `1` of
`NumericalAnalysis.centralDiffGrad` in ray coordinates `γ = (θ, s)`. -/
theorem centralDiffArcLength_eq_centralDiffGrad (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s θ Δs : ℝ) (i : Fin 2) :
    centralDiffArcLength xRay s θ Δs i =
      NumericalAnalysis.centralDiffGrad (fun γ : EuclideanSpace ℝ (Fin 2) ↦ xRay (γ 1) (γ 0) i) Δs
        (θ • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1) 1 := by
  rw [centralDiffArcLength_apply, NumericalAnalysis.centralDiffGrad_apply]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, NumericalAnalysis.gridShift_apply,
    PiLp.add_apply, EuclideanSpace.single, PiLp.single_eq_same,
    PiLp.single_eq_of_ne (2 : ENNReal) (by decide : (0 : Fin 2) ≠ 1),
    PiLp.single_eq_of_ne (2 : ENNReal) (by decide : (1 : Fin 2) ≠ 0), Int.cast_one, Int.cast_neg,
    one_mul, neg_mul, mul_one]
  rw [show θ * 0 + s + Δs = s + Δs by ring, show θ + s * 0 + Δs * 0 = θ by ring,
    show θ * 0 + s + -Δs = s - Δs by ring, show θ + s * 0 + -(Δs * 0) = θ by ring]
  ring

/-- Coordinate bridge identifying `centralDiffAngle` with axis `0` of
`NumericalAnalysis.centralDiffGrad` in ray coordinates `γ = (θ, s)`. -/
theorem centralDiffAngle_eq_centralDiffGrad (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s θ Δθ : ℝ) (i : Fin 2) :
    centralDiffAngle xRay s θ Δθ i =
      NumericalAnalysis.centralDiffGrad (fun γ : EuclideanSpace ℝ (Fin 2) ↦ xRay (γ 1) (γ 0) i) Δθ
        (θ • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1) 0 := by
  rw [centralDiffAngle_apply, NumericalAnalysis.centralDiffGrad_apply]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, NumericalAnalysis.gridShift_apply,
    PiLp.add_apply, EuclideanSpace.single, PiLp.single_eq_same,
    PiLp.single_eq_of_ne (2 : ENNReal) (by decide : (0 : Fin 2) ≠ 1),
    PiLp.single_eq_of_ne (2 : ENNReal) (by decide : (1 : Fin 2) ≠ 0), Int.cast_one, Int.cast_neg,
    one_mul, neg_mul, mul_one]
  rw [show θ * 0 + s + Δθ * 0 = s by ring, show θ + s * 0 + Δθ = θ + Δθ by ring,
    show θ * 0 + s + -(Δθ * 0) = s by ring, show θ + s * 0 + -Δθ = θ - Δθ by ring]
  ring

private lemma norm_le_of_hasDerivAt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u, HasDerivAt G (G' u) u) (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u _ ↦ (hG u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hG u).hasDerivWithinAt)
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma norm_centralDiff_vector_sub_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {s δ M₃ : ℝ} (hδ : δ ≠ 0) (hγ : ContDiff ℝ 3 γ)
    (hM₃ : ∀ r, ‖iteratedDeriv 3 γ r‖ ≤ M₃) :
    ‖(2 * δ)⁻¹ • (γ (s + δ) - γ (s - δ)) - deriv γ s‖ ≤ (M₃ / 6) * δ ^ 2 := by
  have h0 : ∀ r, HasDerivAt γ (iteratedDeriv 1 γ r) r := fun r ↦ by
    rw [iteratedDeriv_one]; exact (hγ.differentiable (by norm_num) r).hasDerivAt
  have h1 : ∀ r, HasDerivAt (iteratedDeriv 1 γ) (iteratedDeriv 2 γ r) r := fun r ↦ by
    rw [← show deriv (iteratedDeriv 1 γ) r = iteratedDeriv 2 γ r from
      (congrFun (iteratedDeriv_succ (n := 1) (f := γ)) r).symm]
    exact (hγ.differentiable_iteratedDeriv 1 (by norm_num) r).hasDerivAt
  have h2 : ∀ r, HasDerivAt (iteratedDeriv 2 γ) (iteratedDeriv 3 γ r) r := fun r ↦ by
    rw [← show deriv (iteratedDeriv 2 γ) r = iteratedDeriv 3 γ r from
      (congrFun (iteratedDeriv_succ (n := 2) (f := γ)) r).symm]
    exact (hγ.differentiable_iteratedDeriv 2 (by norm_num) r).hasDerivAt
  have hb2 : ∀ u : ℝ, 0 ≤ u → ‖iteratedDeriv 2 γ (s + u) - iteratedDeriv 2 γ (s - u)‖ ≤
      2 * M₃ * u := fun u hu ↦ by
    let G₂ : ℝ → E := fun t ↦ iteratedDeriv 2 γ (s + t) - iteratedDeriv 2 γ (s - t)
    have hG₂ : ∀ t, HasDerivAt G₂ (iteratedDeriv 3 γ (s + t) + iteratedDeriv 3 γ (s - t)) t :=
      fun t ↦ by
        have hsub : HasDerivAt (fun x ↦ iteratedDeriv 2 γ (s - x))
            (-iteratedDeriv 3 γ (s - t)) t := by
          simpa using (h2 (s - t)).comp_const_sub s t
        exact (((h2 (s + t)).comp_const_add s t).sub hsub).congr_deriv (by rw [sub_neg_eq_add])
    refine (norm_le_of_hasDerivAt_le (B := fun t ↦ (2 * M₃) * t) (B' := fun _ ↦ 2 * M₃) hu
      (by simp [G₂]) (mul_zero _) hG₂
      (fun t ↦ ((hasDerivAt_id' t).const_mul (2 * M₃)).congr_deriv (by simp))
      (fun t _ ↦ (norm_add_le _ _).trans (by linarith [hM₃ (s + t), hM₃ (s - t)]))).trans_eq
      (by ring)
  have hb1 : ∀ u : ℝ, 0 ≤ u →
      ‖iteratedDeriv 1 γ (s + u) + iteratedDeriv 1 γ (s - u) - (2 : ℝ) • iteratedDeriv 1 γ s‖ ≤
        M₃ * u ^ 2 := fun u hu ↦ by
    let G₁ : ℝ → E :=
      fun t ↦ iteratedDeriv 1 γ (s + t) + iteratedDeriv 1 γ (s - t) - (2 : ℝ) • iteratedDeriv 1 γ s
    have hG₁ : ∀ t, HasDerivAt G₁ (iteratedDeriv 2 γ (s + t) - iteratedDeriv 2 γ (s - t)) t :=
      fun t ↦ by
        have hsub : HasDerivAt (fun x ↦ iteratedDeriv 1 γ (s - x))
            (-iteratedDeriv 2 γ (s - t)) t := by
          simpa using (h1 (s - t)).comp_const_sub s t
        exact ((((h1 (s + t)).comp_const_add s t).add hsub).sub_const _).congr_deriv
          (by rw [← sub_eq_add_neg])
    exact norm_le_of_hasDerivAt_le (B := fun t ↦ M₃ * t ^ 2) (B' := fun t ↦ 2 * M₃ * t) hu
      (by simp [G₁, two_smul]) (by simp) hG₁
      (fun t ↦ (((hasDerivAt_id' t).fun_pow 2).const_mul M₃).congr_deriv (by ring))
      (fun t ht ↦ hb2 t ht.1)
  let G₀ : ℝ → E := fun u ↦ γ (s + u) - γ (s - u) - (2 * u) • iteratedDeriv 1 γ s
  have hG₀ : ∀ t, HasDerivAt G₀
      (iteratedDeriv 1 γ (s + t) + iteratedDeriv 1 γ (s - t) - (2 : ℝ) • iteratedDeriv 1 γ s) t :=
    fun t ↦ by
      have hsub : HasDerivAt (fun x ↦ γ (s - x)) (-iteratedDeriv 1 γ (s - t)) t := by
        simpa using (h0 (s - t)).comp_const_sub s t
      have hlin : HasDerivAt (fun u : ℝ ↦ (2 * u) • iteratedDeriv 1 γ s)
          ((2 : ℝ) • iteratedDeriv 1 γ s) t :=
        (((hasDerivAt_id' t).const_mul 2).smul_const _).congr_deriv (by simp)
      exact ((((h0 (s + t)).comp_const_add s t).sub hsub).sub hlin).congr_deriv
        (by rw [sub_neg_eq_add])
  have hb0 : ‖G₀ |δ|‖ ≤ (M₃ / 3) * |δ| ^ 3 :=
    norm_le_of_hasDerivAt_le (B := fun t ↦ (M₃ / 3) * t ^ 3) (B' := fun t ↦ M₃ * t ^ 2)
      (abs_nonneg δ) (by simp [G₀]) (by simp) hG₀
      (fun t ↦ (((hasDerivAt_id' t).fun_pow 3).const_mul (M₃ / 3)).congr_deriv (by ring))
      (fun t ht ↦ hb1 t ht.1)
  have hnorm_eq : ‖(2 * δ)⁻¹ • (γ (s + δ) - γ (s - δ)) - deriv γ s‖ =
      (2 * |δ|)⁻¹ * ‖G₀ |δ|‖ := by
    have h2δ : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ
    have hd1 : deriv γ s = iteratedDeriv 1 γ s := by rw [iteratedDeriv_one]
    have hrew : (2 * δ)⁻¹ • (γ (s + δ) - γ (s - δ)) - deriv γ s =
        (2 * δ)⁻¹ • (γ (s + δ) - γ (s - δ) - (2 * δ) • iteratedDeriv 1 γ s) := by
      rw [hd1, smul_sub (2 * δ)⁻¹ (γ (s + δ) - γ (s - δ)), smul_smul,
        inv_mul_cancel₀ h2δ, one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2)]
    congr 1
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · rw [abs_of_neg hneg]
      have hneg_eq : γ (s + δ) - γ (s - δ) - (2 * δ) • iteratedDeriv 1 γ s = -(G₀ (-δ)) := by
        dsimp only [G₀, sub_neg_eq_add]
        rw [show s + -δ = s - δ by ring, show 2 * -δ = -(2 * δ) by ring, neg_smul]
        abel_nf
      rw [hneg_eq, norm_neg]
    · rw [abs_of_pos hpos]
  rw [hnorm_eq]
  have hpos_abs : 0 < |δ| := abs_pos.mpr hδ
  calc (2 * |δ|)⁻¹ * ‖G₀ |δ|‖
      ≤ (2 * |δ|)⁻¹ * ((M₃ / 3) * |δ| ^ 3) :=
        mul_le_mul_of_nonneg_left hb0 (inv_nonneg.mpr (by positivity))
    _ = (M₃ / 6) * |δ| ^ 2 := by field_simp [hpos_abs.ne']; ring
    _ = (M₃ / 6) * δ ^ 2 := by rw [sq_abs]

/-- Quantitative second-order Taylor consistency bound `(M₃ / 6) * Δs ^ 2` for
`centralDiffArcLength` on any `C^3` ray trajectory (`Δs ≠ 0`). -/
theorem norm_centralDiffArcLength_sub_deriv_le {xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {s θ Δs M₃ : ℝ} (hΔs : Δs ≠ 0) (hx : ContDiff ℝ 3 (fun s' ↦ xRay s' θ))
    (hM₃ : ∀ r, ‖iteratedDeriv 3 (fun s' ↦ xRay s' θ) r‖ ≤ M₃) :
    ‖centralDiffArcLength xRay s θ Δs - deriv (fun s' ↦ xRay s' θ) s‖ ≤ (M₃ / 6) * Δs ^ 2 := by
  rw [centralDiffArcLength_apply]
  exact norm_centralDiff_vector_sub_deriv_le hΔs hx hM₃

/-- Quantitative second-order Taylor consistency bound `(M₃ / 6) * Δθ ^ 2` for
`centralDiffAngle` on any angularly `C^3` ray family (`Δθ ≠ 0`). -/
theorem norm_centralDiffAngle_sub_deriv_le {xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {s θ Δθ M₃ : ℝ} (hΔθ : Δθ ≠ 0) (hx : ContDiff ℝ 3 (fun θ' ↦ xRay s θ'))
    (hM₃ : ∀ r, ‖iteratedDeriv 3 (fun θ' ↦ xRay s θ') r‖ ≤ M₃) :
    ‖centralDiffAngle xRay s θ Δθ - deriv (fun θ' ↦ xRay s θ') θ‖ ≤ (M₃ / 6) * Δθ ^ 2 := by
  rw [centralDiffAngle_apply]
  exact norm_centralDiff_vector_sub_deriv_le hΔθ hx hM₃

/-- Second-order finite-difference ray Jacobian `det [centralDiffAngle, centralDiffArcLength]^T`
with auxiliary-ray angular step `Δθ` and arc-length step `Δs`. -/
noncomputable def rayJacobianFD (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s θ Δs Δθ : ℝ) : ℝ :=
  centralDiffAngle xRay s θ Δθ 0 * centralDiffArcLength xRay s θ Δs 1 -
    centralDiffArcLength xRay s θ Δs 0 * centralDiffAngle xRay s θ Δθ 1
theorem rayJacobianFD_def (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    rayJacobianFD xRay = fun s θ Δs Δθ ↦
      centralDiffAngle xRay s θ Δθ 0 * centralDiffArcLength xRay s θ Δs 1 -
        centralDiffArcLength xRay s θ Δs 0 * centralDiffAngle xRay s θ Δθ 1 := rfl

@[simp, grind =]
theorem rayJacobianFD_apply (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s θ Δs Δθ : ℝ) :
    rayJacobianFD xRay s θ Δs Δθ =
      centralDiffAngle xRay s θ Δθ 0 * centralDiffArcLength xRay s θ Δs 1 -
        centralDiffArcLength xRay s θ Δs 0 * centralDiffAngle xRay s θ Δθ 1 := rfl

/-- Auxiliary-free ray-linked finite-difference Jacobian combining `rayLinkedDiffAngle` across
neighboring linked receivers with `centralDiffArcLength`. -/
noncomputable def rayLinkedJacobianFD {Nᵣ : ℕ} [NeZero Nᵣ]
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (θLink : Fin Nᵣ → ℝ)
    (s Δs : ℝ) (r : Fin Nᵣ) : ℝ :=
  rayLinkedDiffAngle xRay θLink s r 0 * centralDiffArcLength xRay s (θLink r) Δs 1 -
    centralDiffArcLength xRay s (θLink r) Δs 0 * rayLinkedDiffAngle xRay θLink s r 1
theorem rayLinkedJacobianFD_def {Nᵣ : ℕ} [NeZero Nᵣ]
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (θLink : Fin Nᵣ → ℝ) :
    rayLinkedJacobianFD xRay θLink = fun s Δs r ↦
      rayLinkedDiffAngle xRay θLink s r 0 * centralDiffArcLength xRay s (θLink r) Δs 1 -
        centralDiffArcLength xRay s (θLink r) Δs 0 * rayLinkedDiffAngle xRay θLink s r 1 := rfl
@[simp, grind =] theorem rayLinkedJacobianFD_apply {Nᵣ : ℕ} [NeZero Nᵣ]
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (θLink : Fin Nᵣ → ℝ)
    (s Δs : ℝ) (r : Fin Nᵣ) :
    rayLinkedJacobianFD xRay θLink s Δs r =
      rayLinkedDiffAngle xRay θLink s r 0 * centralDiffArcLength xRay s (θLink r) Δs 1 -
        centralDiffArcLength xRay s (θLink r) Δs 0 * rayLinkedDiffAngle xRay θLink s r 1 := rfl

private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  simpa [Real.norm_eq_abs] using h

private lemma abs_det2_sub_le (a b a' b' : EuclideanSpace ℝ (Fin 2)) :
    |(a' 0 * b' 1 - b' 0 * a' 1) - (a 0 * b 1 - b 0 * a 1)| ≤
      (‖b'‖ + ‖b‖) * ‖a' - a‖ + (‖a‖ + ‖a'‖) * ‖b' - b‖ := by
  have hrew : (a' 0 * b' 1 - b' 0 * a' 1) - (a 0 * b 1 - b 0 * a 1) =
      ((a' 0 - a 0) * b' 1 + a 0 * (b' 1 - b 1)) -
        ((b' 0 - b 0) * a' 1 + b 0 * (a' 1 - a 1)) := by ring
  rw [hrew]
  have ha0 : |(a' 0 - a 0)| ≤ ‖a' - a‖ := abs_coord_le_norm (a' - a) 0
  have ha1 : |(a' 1 - a 1)| ≤ ‖a' - a‖ := abs_coord_le_norm (a' - a) 1
  have hb0 : |(b' 0 - b 0)| ≤ ‖b' - b‖ := abs_coord_le_norm (b' - b) 0
  have hb1 : |(b' 1 - b 1)| ≤ ‖b' - b‖ := abs_coord_le_norm (b' - b) 1
  have h1 : |(a' 0 - a 0) * b' 1 + a 0 * (b' 1 - b 1)| ≤
      ‖a' - a‖ * ‖b'‖ + ‖a‖ * ‖b' - b‖ := by
    calc |(a' 0 - a 0) * b' 1 + a 0 * (b' 1 - b 1)|
        ≤ |(a' 0 - a 0) * b' 1| + |a 0 * (b' 1 - b 1)| := abs_add_le _ _
      _ = |a' 0 - a 0| * |b' 1| + |a 0| * |b' 1 - b 1| := by simp [abs_mul]
      _ ≤ ‖a' - a‖ * ‖b'‖ + ‖a‖ * ‖b' - b‖ := by
          gcongr
          · exact abs_coord_le_norm b' 1
          · exact abs_coord_le_norm a 0
  have h2 : |(b' 0 - b 0) * a' 1 + b 0 * (a' 1 - a 1)| ≤
      ‖b' - b‖ * ‖a'‖ + ‖b‖ * ‖a' - a‖ := by
    calc |(b' 0 - b 0) * a' 1 + b 0 * (a' 1 - a 1)|
        ≤ |(b' 0 - b 0) * a' 1| + |b 0 * (a' 1 - a 1)| := abs_add_le _ _
      _ = |b' 0 - b 0| * |a' 1| + |b 0| * |a' 1 - a 1| := by simp [abs_mul]
      _ ≤ ‖b' - b‖ * ‖a'‖ + ‖b‖ * ‖a' - a‖ := by
          gcongr
          · exact abs_coord_le_norm a' 1
          · exact abs_coord_le_norm b 0
  calc |((a' 0 - a 0) * b' 1 + a 0 * (b' 1 - b 1)) -
          ((b' 0 - b 0) * a' 1 + b 0 * (a' 1 - a 1))|
      ≤ |(a' 0 - a 0) * b' 1 + a 0 * (b' 1 - b 1)| +
          |(b' 0 - b 0) * a' 1 + b 0 * (a' 1 - a 1)| := abs_sub _ _
    _ ≤ (‖a' - a‖ * ‖b'‖ + ‖a‖ * ‖b' - b‖) + (‖b' - b‖ * ‖a'‖ + ‖b‖ * ‖a' - a‖) :=
        add_le_add h1 h2
    _ = (‖b'‖ + ‖b‖) * ‖a' - a‖ + (‖a‖ + ‖a'‖) * ‖b' - b‖ := by ring

/-- Second-order $O(\Delta s^2 + \Delta\theta^2)$ consistency bound for the finite-difference ray
Jacobian `rayJacobianFD` against `rayJacobian` along any `C^3` ray family. -/
theorem abs_rayJacobianFD_sub_rayJacobian_le {xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {s θ Δs Δθ M₃s M₃θ Bθ Bs : ℝ} (hΔs : Δs ≠ 0) (hΔθ : Δθ ≠ 0)
    (hxs : ContDiff ℝ 3 (fun s' ↦ xRay s' θ)) (hxθ : ContDiff ℝ 3 (fun θ' ↦ xRay s θ'))
    (hM₃s : ∀ r, ‖iteratedDeriv 3 (fun s' ↦ xRay s' θ) r‖ ≤ M₃s)
    (hM₃θ : ∀ r, ‖iteratedDeriv 3 (fun θ' ↦ xRay s θ') r‖ ≤ M₃θ)
    (hBs : ‖deriv (fun s' ↦ xRay s' θ) s‖ ≤ Bs)
    (hBθ : ‖deriv (fun θ' ↦ xRay s θ') θ‖ ≤ Bθ) :
    |rayJacobianFD xRay s θ Δs Δθ - rayJacobian xRay s θ| ≤
      (2 * Bs + (M₃s / 6) * Δs ^ 2) * ((M₃θ / 6) * Δθ ^ 2) +
        (2 * Bθ + (M₃θ / 6) * Δθ ^ 2) * ((M₃s / 6) * Δs ^ 2) := by
  have hds := norm_centralDiffArcLength_sub_deriv_le (s := s) hΔs hxs hM₃s
  have hdθ := norm_centralDiffAngle_sub_deriv_le (θ := θ) hΔθ hxθ hM₃θ
  have hBs_nn : 0 ≤ Bs := (norm_nonneg _).trans hBs
  have hBθ_nn : 0 ≤ Bθ := (norm_nonneg _).trans hBθ
  have hM₃s_nn : 0 ≤ M₃s := (norm_nonneg _).trans (hM₃s s)
  have hM₃θ_nn : 0 ≤ M₃θ := (norm_nonneg _).trans (hM₃θ θ)
  have hes_nn : 0 ≤ (M₃s / 6) * Δs ^ 2 := by positivity
  have heθ_nn : 0 ≤ (M₃θ / 6) * Δθ ^ 2 := by positivity
  have hbs' : ‖centralDiffArcLength xRay s θ Δs‖ ≤ Bs + (M₃s / 6) * Δs ^ 2 := by
    have htri : ‖centralDiffArcLength xRay s θ Δs‖ ≤
        ‖centralDiffArcLength xRay s θ Δs - deriv (fun s' ↦ xRay s' θ) s‖ +
          ‖deriv (fun s' ↦ xRay s' θ) s‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (centralDiffArcLength xRay s θ Δs - deriv (fun s' ↦ xRay s' θ) s)
        (deriv (fun s' ↦ xRay s' θ) s)
    linarith
  have hbθ' : ‖centralDiffAngle xRay s θ Δθ‖ ≤ Bθ + (M₃θ / 6) * Δθ ^ 2 := by
    have htri : ‖centralDiffAngle xRay s θ Δθ‖ ≤
        ‖centralDiffAngle xRay s θ Δθ - deriv (fun θ' ↦ xRay s θ') θ‖ +
          ‖deriv (fun θ' ↦ xRay s θ') θ‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (centralDiffAngle xRay s θ Δθ - deriv (fun θ' ↦ xRay s θ') θ)
        (deriv (fun θ' ↦ xRay s θ') θ)
    linarith
  rw [rayJacobianFD_apply, rayJacobian_eq_cross]
  have hdet := abs_det2_sub_le (deriv (fun θ' ↦ xRay s θ') θ) (deriv (fun s' ↦ xRay s' θ) s)
    (centralDiffAngle xRay s θ Δθ) (centralDiffArcLength xRay s θ Δs)
  refine hdet.trans ?_
  have hsum1 : ‖centralDiffArcLength xRay s θ Δs‖ + ‖deriv (fun s' ↦ xRay s' θ) s‖ ≤
      2 * Bs + (M₃s / 6) * Δs ^ 2 := by linarith
  have hsum2 : ‖deriv (fun θ' ↦ xRay s θ') θ‖ + ‖centralDiffAngle xRay s θ Δθ‖ ≤
      2 * Bθ + (M₃θ / 6) * Δθ ^ 2 := by linarith
  have hmul1 : (‖centralDiffArcLength xRay s θ Δs‖ + ‖deriv (fun s' ↦ xRay s' θ) s‖) *
      ‖centralDiffAngle xRay s θ Δθ - deriv (fun θ' ↦ xRay s θ') θ‖ ≤
      (2 * Bs + (M₃s / 6) * Δs ^ 2) * ((M₃θ / 6) * Δθ ^ 2) :=
    mul_le_mul hsum1 hdθ (norm_nonneg _) (by positivity)
  have hmul2 : (‖deriv (fun θ' ↦ xRay s θ') θ‖ + ‖centralDiffAngle xRay s θ Δθ‖) *
      ‖centralDiffArcLength xRay s θ Δs - deriv (fun s' ↦ xRay s' θ) s‖ ≤
      (2 * Bθ + (M₃θ / 6) * Δθ ^ 2) * ((M₃s / 6) * Δs ^ 2) :=
    mul_le_mul hsum2 hds (norm_nonneg _) (by positivity)
  exact add_le_add hmul1 hmul2

/-- Cumulative count of strict ray-Jacobian sign changes (`J_j * J_{j + 1} < 0`) along sampled
points `1, ..., m`. -/
noncomputable def causticSignChangeCount (Jseq : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.Ico 1 m).filter fun j ↦ Jseq j * Jseq (j + 1) < 0).card
theorem causticSignChangeCount_def (Jseq : ℕ → ℝ) :
    causticSignChangeCount Jseq =
      fun m ↦ ((Finset.Ico 1 m).filter fun j ↦ Jseq j * Jseq (j + 1) < 0).card := rfl

theorem causticSignChangeCount_apply (Jseq : ℕ → ℝ) (m : ℕ) :
    causticSignChangeCount Jseq m =
      ((Finset.Ico 1 m).filter fun j ↦ Jseq j * Jseq (j + 1) < 0).card := rfl

@[simp, grind =]
theorem causticSignChangeCount_zero (Jseq : ℕ → ℝ) : causticSignChangeCount Jseq 0 = 0 := by
  simp [causticSignChangeCount_apply]

@[simp, grind =]
theorem causticSignChangeCount_one (Jseq : ℕ → ℝ) : causticSignChangeCount Jseq 1 = 0 := by
  simp [causticSignChangeCount_apply]

/-- Step recursion for `causticSignChangeCount` when `1 ≤ m`. -/
theorem causticSignChangeCount_succ {Jseq : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) :
    causticSignChangeCount Jseq (m + 1) =
      causticSignChangeCount Jseq m + (if Jseq m * Jseq (m + 1) < 0 then 1 else 0) := by
  classical
  rw [causticSignChangeCount_apply, causticSignChangeCount_apply,
    Nat.Ico_succ_right_eq_insert_Ico hm, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

/-- Discretised accumulated ray phase with KMAH caustic shift
`(∫_{s₀}^{s_m} k(x(s, θ)) ds) + φ₀ + (π / 2) * K`. -/
noncomputable def sampledRayPhase (k : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ sₘ θ φ₀ : ℝ) (K : ℕ) : ℝ :=
  (∫ s in s₀..sₘ, k (xRay s θ)) + φ₀ + (Real.pi / 2) * (K : ℝ)
theorem sampledRayPhase_def (k : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    sampledRayPhase k xRay = fun s₀ sₘ θ φ₀ (K : ℕ) ↦
      (∫ s in s₀..sₘ, k (xRay s θ)) + φ₀ + (Real.pi / 2) * (K : ℝ) := rfl

theorem sampledRayPhase_apply (k : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ sₘ θ φ₀ : ℝ) (K : ℕ) :
    sampledRayPhase k xRay s₀ sₘ θ φ₀ K =
      (∫ s in s₀..sₘ, k (xRay s θ)) + φ₀ + (Real.pi / 2) * (K : ℝ) := rfl

@[simp, grind =] theorem sampledRayPhase_emitter (k : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ θ φ₀ : ℝ) :
    sampledRayPhase k xRay s₀ s₀ θ φ₀ 0 = φ₀ := by
  simp [sampledRayPhase_apply]

/-- Crossing one additional caustic increments `sampledRayPhase` by `π / 2`. -/
theorem sampledRayPhase_succ_caustic (k : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ sₘ θ φ₀ : ℝ) (K : ℕ) :
    sampledRayPhase k xRay s₀ sₘ θ φ₀ (K + 1) =
      sampledRayPhase k xRay s₀ sₘ θ φ₀ K + Real.pi / 2 := by
  rw [sampledRayPhase_apply, sampledRayPhase_apply]
  push_cast
  ring

/-- Magnitude-guarded discretised geometrical spreading factor
`√((c(x(s_m, θ)) / c(x(s₁, θ))) * (|J(s₁, θ)| / |J(s_m, θ)|))` relative to the homogeneous
reference point `s₁`. -/
noncomputable def sampledGeomAmplitude (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₁ sₘ θ : ℝ) : ℝ :=
  Real.sqrt ((c (xRay sₘ θ) / c (xRay s₁ θ)) *
    (|rayJacobian xRay s₁ θ| / |rayJacobian xRay sₘ θ|))
theorem sampledGeomAmplitude_def (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    sampledGeomAmplitude c xRay = fun s₁ sₘ θ ↦
      Real.sqrt ((c (xRay sₘ θ) / c (xRay s₁ θ)) *
        (|rayJacobian xRay s₁ θ| / |rayJacobian xRay sₘ θ|)) := rfl
@[simp, grind =] theorem sampledGeomAmplitude_apply (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₁ sₘ θ : ℝ) :
    sampledGeomAmplitude c xRay s₁ sₘ θ =
      Real.sqrt ((c (xRay sₘ θ) / c (xRay s₁ θ)) *
        (|rayJacobian xRay s₁ θ| / |rayJacobian xRay sₘ θ|)) := rfl

/-- Before any caustic (or after an even number of caustics, so `0 < J(s₁, θ) * J(s_m, θ)`),
`|J(s₁, θ)| / |J(s_m, θ)| = J(s₁, θ) / J(s_m, θ)` and `sampledGeomAmplitude` matches the unguarded
ratio identically. -/
theorem sampledGeomAmplitude_eq_literal_of_mul_pos (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) {s₁ sₘ θ : ℝ}
    (hJ : 0 < rayJacobian xRay s₁ θ * rayJacobian xRay sₘ θ) :
    |rayJacobian xRay s₁ θ| / |rayJacobian xRay sₘ θ| =
        rayJacobian xRay s₁ θ / rayJacobian xRay sₘ θ ∧
      sampledGeomAmplitude c xRay s₁ sₘ θ =
        Real.sqrt ((c (xRay sₘ θ) / c (xRay s₁ θ)) *
          (rayJacobian xRay s₁ θ / rayJacobian xRay sₘ θ)) := by
  have hdiv : |rayJacobian xRay s₁ θ| / |rayJacobian xRay sₘ θ| =
      rayJacobian xRay s₁ θ / rayJacobian xRay sₘ θ := by
    rcases lt_trichotomy (rayJacobian xRay s₁ θ) 0 with hneg | hzero | hpos
    · have hneg2 : rayJacobian xRay sₘ θ < 0 := by nlinarith
      rw [abs_of_neg hneg, abs_of_neg hneg2, neg_div_neg_eq]
    · rw [hzero, zero_mul] at hJ; exact False.elim (lt_irrefl 0 hJ)
    · have hpos2 : 0 < rayJacobian xRay sₘ θ := by nlinarith
      rw [abs_of_pos hpos, abs_of_pos hpos2]
  exact ⟨hdiv, by rw [sampledGeomAmplitude_apply, hdiv]⟩

/-- Cylindrical `√(s₁ / s_m)` geometrical spreading law on homogeneous straight polar rays
(`c(x) = c₀ > 0`, `0 < s₁`, `0 < s_m`). -/
theorem sampledGeomAmplitude_straightPolarRay (xₑ : EuclideanSpace ℝ (Fin 2)) {c₀ s₁ sₘ : ℝ}
    (hc₀ : 0 < c₀) (hs₁ : 0 < s₁) (hsₘ : 0 < sₘ) (θ : ℝ) :
    sampledGeomAmplitude (fun _ ↦ c₀) (straightPolarRay xₑ) s₁ sₘ θ = Real.sqrt (s₁ / sₘ) := by
  rw [sampledGeomAmplitude_apply, rayJacobian_straightPolarRay, rayJacobian_straightPolarRay,
    div_self hc₀.ne', one_mul, abs_neg, abs_neg, abs_of_pos hs₁, abs_of_pos hsₘ]

/-- **Caustic sign-flip theorem**: on `convergingWavefrontRay R` across the focal caustic
`s₁ < R < s_m` in a positive-speed medium (`c(x) = c₀ > 0`), the unguarded radicand
`(c(x(s_m)) / c(x(s₁))) * (J(s₁) / J(s_m))` is strictly negative (collapsing `Real.sqrt` to `0`),
whereas `sampledGeomAmplitude` equals `√((R - s₁) / (s_m - R)) > 0` and `causticSignChangeCount`
increments by `1` (producing the `π / 2` KMAH phase shift). -/
theorem convergingWavefrontRay_caustic_sign_flip {R s₁ sₘ c₀ : ℝ}
    (hc₀ : 0 < c₀) (h1R : s₁ < R) (hRm : R < sₘ) (θ : ℝ)
    (sSeq : ℕ → ℝ) (hsSeq1 : sSeq 1 = s₁) (hsSeq2 : sSeq 2 = sₘ) :
    let xRay := convergingWavefrontRay R
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ c₀
    (c (xRay sₘ θ) / c (xRay s₁ θ)) * (rayJacobian xRay s₁ θ / rayJacobian xRay sₘ θ) < 0 ∧
      Real.sqrt ((c (xRay sₘ θ) / c (xRay s₁ θ)) *
        (rayJacobian xRay s₁ θ / rayJacobian xRay sₘ θ)) = 0 ∧
      sampledGeomAmplitude c xRay s₁ sₘ θ = Real.sqrt ((R - s₁) / (sₘ - R)) ∧
      0 < sampledGeomAmplitude c xRay s₁ sₘ θ ∧
      causticSignChangeCount (fun j ↦ rayJacobian xRay (sSeq j) θ) 2 = 1 := by
  intro xRay c
  have hJ1 : rayJacobian xRay s₁ θ = R - s₁ := rayJacobian_convergingWavefrontRay R s₁ θ
  have hJm : rayJacobian xRay sₘ θ = R - sₘ := rayJacobian_convergingWavefrontRay R sₘ θ
  have hpos1 : 0 < R - s₁ := sub_pos.mpr h1R
  have hnegm : R - sₘ < 0 := sub_neg.mpr hRm
  have hposm : 0 < sₘ - R := sub_pos.mpr hRm
  have hrad_neg : (c (xRay sₘ θ) / c (xRay s₁ θ)) *
      (rayJacobian xRay s₁ θ / rayJacobian xRay sₘ θ) < 0 := by
    change (c₀ / c₀) * (rayJacobian xRay s₁ θ / rayJacobian xRay sₘ θ) < 0
    rw [div_self hc₀.ne', one_mul, hJ1, hJm]
    exact div_neg_of_pos_of_neg hpos1 hnegm
  have hamp : sampledGeomAmplitude c xRay s₁ sₘ θ = Real.sqrt ((R - s₁) / (sₘ - R)) := by
    rw [sampledGeomAmplitude_apply]
    change Real.sqrt ((c₀ / c₀) * (|rayJacobian xRay s₁ θ| / |rayJacobian xRay sₘ θ|)) = _
    rw [div_self hc₀.ne', one_mul, hJ1, hJm, abs_of_pos hpos1, abs_of_neg hnegm, neg_sub]
  refine ⟨hrad_neg, Real.sqrt_eq_zero_of_nonpos hrad_neg.le, hamp, ?_, ?_⟩
  · rw [hamp]
    exact Real.sqrt_pos.mpr (div_pos hpos1 hposm)
  · rw [causticSignChangeCount_succ (le_refl 1), causticSignChangeCount_one, zero_add, hsSeq1,
      hsSeq2, hJ1, hJm, ite_eq_left (mul_neg_of_pos_of_neg hpos1 hnegm)]

/-- Concrete non-vacuity witness for `convergingWavefrontRay_caustic_sign_flip` at `R = 2`,
`s₁ = 1`, `sₘ = 3`, `c₀ = 1`, `θ = 0`, and `sSeq j = if j = 1 then 1 else 3`. -/
theorem exists_convergingWavefrontRay_caustic_sign_flip :
    ∃ (R s₁ sₘ c₀ θ : ℝ) (sSeq : ℕ → ℝ),
      0 < c₀ ∧ s₁ < R ∧ R < sₘ ∧ sSeq 1 = s₁ ∧ sSeq 2 = sₘ ∧
      let xRay := convergingWavefrontRay R
      let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ c₀
      (c (xRay sₘ θ) / c (xRay s₁ θ)) * (rayJacobian xRay s₁ θ / rayJacobian xRay sₘ θ) < 0 ∧
        Real.sqrt ((c (xRay sₘ θ) / c (xRay s₁ θ)) *
          (rayJacobian xRay s₁ θ / rayJacobian xRay sₘ θ)) = 0 ∧
        sampledGeomAmplitude c xRay s₁ sₘ θ = Real.sqrt ((R - s₁) / (sₘ - R)) ∧
        0 < sampledGeomAmplitude c xRay s₁ sₘ θ ∧
        causticSignChangeCount (fun j ↦ rayJacobian xRay (sSeq j) θ) 2 = 1 :=
  ⟨2, 1, 3, 1, 0, fun j ↦ if j = 1 then 1 else 3,
    by norm_num, by norm_num, by norm_num, rfl, rfl,
    convergingWavefrontRay_caustic_sign_flip (by norm_num) (by norm_num) (by norm_num) 0
      (fun j ↦ if j = 1 then 1 else 3) rfl rfl⟩

/-- Complete discretised heterogeneous 2D Green's function combining `sampledRayAbsorption`,
`sampledGeomAmplitude`, and `sampledRayPhase` along a linked ray. -/
noncomputable def sampledDiscretisedGreens2D (c α k : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ s₁ sₘ θ φ₀ : ℝ) (K : ℕ) : ℂ :=
  sampledGreens2D
    (fun _ ↦ sampledRayAbsorption α xRay s₀ sₘ θ * sampledGeomAmplitude c xRay s₁ sₘ θ)
    (fun _ ↦ sampledRayPhase k xRay s₀ sₘ θ φ₀ K) xRay sₘ θ
theorem sampledDiscretisedGreens2D_def (c α k : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    sampledDiscretisedGreens2D c α k xRay = fun s₀ s₁ sₘ θ φ₀ K ↦
      sampledGreens2D
        (fun _ ↦ sampledRayAbsorption α xRay s₀ sₘ θ * sampledGeomAmplitude c xRay s₁ sₘ θ)
        (fun _ ↦ sampledRayPhase k xRay s₀ sₘ θ φ₀ K) xRay sₘ θ := rfl

/-- Exact complex norm `‖sampledDiscretisedGreens2D‖ = A_abs * A_geom`. -/
theorem norm_sampledDiscretisedGreens2D (c α k : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ s₁ sₘ θ φ₀ : ℝ) (K : ℕ) :
    ‖sampledDiscretisedGreens2D c α k xRay s₀ s₁ sₘ θ φ₀ K‖ =
      sampledRayAbsorption α xRay s₀ sₘ θ * sampledGeomAmplitude c xRay s₁ sₘ θ := by
  rw [sampledDiscretisedGreens2D, norm_sampledGreens2D, abs_of_nonneg]
  exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

end RayJacobianAndSpreading

end Papers.arxiv_2105_14098
