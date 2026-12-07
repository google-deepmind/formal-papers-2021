module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiawei Li and Zhongmin Qian, "The vortex dynamics in incompressible viscous turbulent flows",
arXiv:2101.00375 (v1), https://arxiv.org/abs/2101.00375. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2101_00375.IsotropicEnsemble

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Isotropy Identities, Dissipation Rates, and Entropy Decay

Formalization of Section 3 (lines 345–410) of Jiawei Li and Zhongmin Qian, *"The vortex dynamics in
incompressible viscous turbulent flows"* (`arXiv:2101.00375v2`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of
`Papers.arxiv_2101_00375.IsotropicEnsemble`.

## Main declarations
* `mean_strainNormSq_eq_half_vorticity_sq`, `mean_trace_strain_cube_eq`,
  `mean_strainGradNormSq_eq_half_vorticityGradNormSq` — Theorem 1 isotropy identities.
* `timeDeriv_mean_vel_norm_sq`, `timeDeriv_mean_half_vel_norm_sq`,
  `periodicBox_sinShear_refutes_literal_energy_dissipation`,
  `timeDeriv_mean_strainNormSq_add` — kinetic energy and strain dissipation rates.
* `sub_taylorAdjoint_comp_vorticity_sq`, `grad_norm_sq_vorticity_le`,
  `sub_taylorAdjoint_regularized_vorticity_pow`, `sub_taylorAdjoint_sqrt_vorticity_sq_add_le`,
  `timeDeriv_mean_sqrt_vorticity_sq_add_le`, `entropyFunctional`, `sharpEntropyFunctional`,
  `entropyFunctional_antitone`, `sharpEntropyFunctional_antitone` — Theorem 2 entropy decay.

## Formalization Notes
* Section 3, line 364 writes $\frac{\partial}{\partial t}\langle |\bm{u}|^2 \rangle = -\nu \langle
  |\bm{\omega}|^2 \rangle$, omitting the factor of $2$ from Eq. (`eng-balance`). The exact
  dissipation rate of $\langle \|\bm{u}\|^2 \rangle$ is $-2\nu\langle \|\bm{\omega}\|^2 \rangle$
  (`timeDeriv_mean_vel_norm_sq`), while $-\nu\langle \|\bm{\omega}\|^2 \rangle$ is the rate for
  $\frac{1}{2}\langle \|\bm{u}\|^2 \rangle$ (`timeDeriv_mean_half_vel_norm_sq`); the periodic-box
  ensemble of `viscousSinShearVel3D 1` at $(x, t) = (0, 0)$ refutes the literal equation
  (`periodicBox_sinShear_refutes_literal_energy_dissipation`). In Theorem 2 (Eq. `enstropy`,
  line 376), exact cancellation requires coefficient $\frac{1}{2\sqrt{2}\nu}$
  (`sharpEntropyFunctional_antitone`), while $\frac{1}{\sqrt{2}\nu}$ also yields a nonincreasing
  functional for $\nu > 0$ (`entropyFunctional_antitone`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2101_00375

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace MeasureTheory PaperLib.PDE Set
  TauCeti.PDE
open scoped Gradient Laplacian Matrix RealInnerProductSpace Topology

/-! ### Internal vector-calculus, calculus, and integral helpers -/

private abbrev proj3 (i : Fin 3) : Vec3 →L[ℝ] ℝ := proj i

private lemma norm_sq_vec3_eq_sum (v : Vec3) : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

private lemma grad_apply_eq_fderiv_single (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  rw [show ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ by
    rw [PiLp.inner_apply, Finset.sum_eq_single i] <;> simp +contextual, inner_gradient_left]

private lemma coord_diffAt {w : Vec3 → Vec3} {x : Vec3} (hw : DifferentiableAt ℝ w x)
    (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ w y i) x := (proj3 i).differentiableAt.comp x hw

private lemma laplacian_eq_sum_fderiv_single {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x) :
    Δ φ x = ∑ j : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) x (single j 1) := by
  simpa using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (basisFun (Fin 3) ℝ)
    ((hφ.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)

private lemma integral_mul_le_sqrt_mul_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  let A := Real.sqrt (∫ ω, f ω ^ 2 ∂μ); let B := Real.sqrt (∫ ω, g ω ^ 2 ∂μ)
  have hA2 : A ^ 2 = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∫ ω, g ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hquad : 0 ≤ ∫ ω, ((B ^ 2 * f ω ^ 2 - 2 * A * B * (f ω * g ω)) + A ^ 2 * g ω ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ by
      change 0 ≤ (B ^ 2 * f ω ^ 2 - 2 * A * B * (f ω * g ω)) + A ^ 2 * g ω ^ 2
      nlinarith [sq_nonneg (B * f ω - A * g ω)]
  rw [integral_add (f := fun ω ↦ B ^ 2 * f ω ^ 2 - 2 * A * B * (f ω * g ω))
      (g := fun ω ↦ A ^ 2 * g ω ^ 2) ((hf2.const_mul (B ^ 2)).sub (hfg.const_mul (2 * A * B)))
      (hg2.const_mul (A ^ 2)),
    integral_sub (f := fun ω ↦ B ^ 2 * f ω ^ 2) (g := fun ω ↦ 2 * A * B * (f ω * g ω))
      (hf2.const_mul (B ^ 2)) (hfg.const_mul (2 * A * B)),
    integral_const_mul, integral_const_mul, integral_const_mul, ← hA2, ← hB2] at hquad
  have hz : ∀ {h : Ω → ℝ}, Integrable (fun ω ↦ h ω ^ 2) μ →
      Real.sqrt (∫ ω, h ω ^ 2 ∂μ) = 0 → ∀ᵐ ω ∂μ, h ω = 0 := @fun h hi h0 ↦
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi).mp
      (by rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), h0]; ring)).mono
      fun _ hω ↦ sq_eq_zero_iff.mp hω
  rcases eq_or_lt_of_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) with hAB | hAB
  · rcases mul_eq_zero.mp hAB.symm with h0 | h0 <;>
      [rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ((hz hf2 h0).mono fun _ h ↦ by simp [h]),
        integral_zero];
       rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ((hz hg2 h0).mono fun _ h ↦ by simp [h]),
        integral_zero]] <;> positivity
  · nlinarith

private lemma zero_le_sqrt_sq_add_sub_abs {r δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ Real.sqrt (r ^ 2 + δ) - |r| ∧ Real.sqrt (r ^ 2 + δ) - |r| ≤ Real.sqrt δ := by
  refine ⟨sub_nonneg.mpr (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)),
    sub_le_iff_le_add'.mpr ?_⟩
  rw [← Real.sqrt_sq (by positivity : 0 ≤ |r| + Real.sqrt δ)]; refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_abs r, Real.sq_sqrt hδ, abs_nonneg r, Real.sqrt_nonneg δ]

private lemma deriv_integral_eq_integral_deriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F F' : ℝ → Ω → ℝ} {t : ℝ} {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 t) (hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) μ)
    (hF_int : Integrable (F t) μ) (hF'_meas : AEStronglyMeasurable (F' t) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ r ∈ s, ‖F' r ω‖ ≤ bound ω) (h_bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ r ∈ s, HasDerivAt (fun τ ↦ F τ ω) (F' r ω) r) :
    HasDerivAt (fun r ↦ ∫ ω, F r ω ∂μ) (∫ ω, F' t ω ∂μ) t ∧
      deriv (fun r ↦ ∫ ω, F r ω ∂μ) t = ∫ ω, F' t ω ∂μ :=
  let h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound h_bound_int h_diff).2; ⟨h, h.deriv⟩

private lemma hasDerivAt_norm_sq_vec3 {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, f'⟫_ℝ) t := by
  rw [show (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ ∑ i : Fin 3, (f s i) ^ 2 from
    funext fun s ↦ norm_sq_vec3_eq_sum (f s), PiLp.inner_apply, Finset.mul_sum]
  simpa [RCLike.inner_apply, conj_trivial, pow_one, mul_assoc, mul_left_comm, mul_comm] using
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((proj3 i).hasFDerivAt.comp_hasDerivAt t hf).pow 2

private lemma hasDerivAt_fderiv_coord_single {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) (k i : Fin 3) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ u y s k) x (single i 1))
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t k) x (single i 1)) t := by
  let g : Vec3 × ℝ → ℝ := fun w ↦ Function.uncurry u w k
  let ei : Vec3 × ℝ := (single i 1, 0); let et : Vec3 × ℝ := (0, 1)
  have hg : ContDiffAt ℝ 2 g (x, t) := (proj3 k).contDiff.contDiffAt.comp (x, t) hu
  have hg_ev : ∀ᶠ w in 𝓝 (x, t), DifferentiableAt ℝ (Function.uncurry u) w :=
    (hu.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hfg' : DifferentiableAt ℝ (fderiv ℝ g) (x, t) :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have htime_eq : (fun s ↦ fderiv ℝ (fun y ↦ u y s k) x (single i 1)) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (x, s) ei :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hg_ev).mono fun s hs ↦ by
      have hfd := ((((proj3 k).differentiableAt.comp (x, s) hs).hasFDerivAt).comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)).fderiv
      exact congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single i 1)) hfd
  have hspace_eq : (fun y ↦ deriv (fun s ↦ u y s) t k) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ g (y, t) et :=
    ((continuousAt_id.prodMk continuousAt_const).eventually hg_ev).mono fun y hy ↦ by
      have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) et t :=
        (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
      have hu_y : HasDerivAt (fun s ↦ u y s) (fderiv ℝ (Function.uncurry u) (y, t) et) t :=
        hy.hasFDerivAt.comp_hasDerivAt t hcurve
      change (deriv (fun s ↦ u y s) t).ofLp k = fderiv ℝ g (y, t) et; rw [hu_y.deriv]
      exact ((proj3 k).hasFDerivAt.comp_hasDerivAt t hu_y).unique
        (((proj3 k).differentiableAt.comp (y, t) hy).hasFDerivAt.comp_hasDerivAt t hcurve)
  have hfd_et := ((hfg'.hasFDerivAt.clm_apply (hasFDerivAt_const et (x, t))).comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
  have hfd_et' : fderiv ℝ (fun y ↦ fderiv ℝ g (y, t) et) x (single i 1) =
      fderiv ℝ (fderiv ℝ g) (x, t) ei et :=
    (congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single i 1)) hfd_et).trans (by simp [ei])
  rw [hspace_eq.fderiv_eq, hfd_et', ← ContDiffAt.isSymmSndFDerivAt hg (by simp) et ei]
  exact (by simpa [ei, et, Function.comp_def] using
    ((hfg'.hasFDerivAt.clm_apply (hasFDerivAt_const ei (x, t))).comp t
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t)).hasDerivAt :
    HasDerivAt (fun s ↦ fderiv ℝ g (x, s) ei) (fderiv ℝ (fderiv ℝ g) (x, t) et ei)
      t).congr_of_eventuallyEq htime_eq

private lemma hasDerivAt_vecCurl {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun s ↦ vecCurl (fun y ↦ u y s) x)
      (vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x) t := by
  convert HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    ((hasDerivAt_fderiv_coord_single hu (curlIndexPair m).2 (curlIndexPair m).1).sub
      (hasDerivAt_fderiv_coord_single hu (curlIndexPair m).1 (curlIndexPair m).2)).smul_const
      (single m (1 : ℝ)) using 1 <;>
    [ext s m; ext m] <;> simp [Pi.single_apply, vecCurl_apply]

/-! ### 1. Theorem 1 — Isotropy identities (`mean s2`, `mean s3`, `grad-tr sw1-1`) -/

section Theorem1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Theorem 1, Eq. (`mean s2`), line 345.** $\langle |S|^2 \rangle = \frac{1}{2}\langle
\|\omega\|^2 \rangle$. -/
theorem mean_strainNormSq_eq_half_vorticity_sq {u : Vec3 → Ω → Vec3} {x : Vec3}
    (hu_cd : ∀ ω, ContDiff ℝ 2 (fun y ↦ u y ω)) (hdiv : ∀ ω y, spatialDiv (fun z ↦ u z ω) y = 0)
    (hS_int : Integrable (fun ω ↦ strainNormSq (fun y ↦ u y ω) x) μ)
    (hω_int : Integrable (fun ω ↦ ‖vecCurl (fun y ↦ u y ω) x‖ ^ 2) μ)
    (hconv_mean : ∫ ω, spatialDiv (spatialConvection (fun y ↦ u y ω) (fun y ↦ u y ω)) x ∂μ = 0) :
    ∫ ω, strainNormSq (fun y ↦ u y ω) x ∂μ =
      (1 / 2 : ℝ) * ∫ ω, ‖vecCurl (fun y ↦ u y ω) x‖ ^ 2 ∂μ := by
  have h := hconv_mean
  simp_rw [← fun ω ↦ trace_velGradMatrix_sq_eq_spatialDiv_convection (hu_cd ω) (hdiv ω) x,
    trace_velGradMatrix_sq_eq_strainNormSq_sub] at h
  rw [integral_sub hS_int (hω_int.const_mul (1 / 2 : ℝ)), integral_const_mul] at h; linarith

/-- **Theorem 1, Eq. (`mean s3`), line 348.** $\langle \mathrm{tr}(S^3) \rangle =
-\frac{3}{4}\langle \omega \cdot S\omega \rangle$. -/
theorem mean_trace_strain_cube_eq {u : Vec3 → Ω → Vec3} {x : Vec3}
    (hu_cd : ∀ ω, ContDiff ℝ 3 (fun y ↦ u y ω)) (hdiv : ∀ ω y, spatialDiv (fun z ↦ u z ω) y = 0)
    (hS3_int : Integrable (fun ω ↦ (strainMatrix (fun y ↦ u y ω) x ^ 3).trace) μ)
    (hvs_int : Integrable (fun ω ↦ vortexStretching (fun y ↦ u y ω) x) μ)
    (hdiv_mean : ∫ ω, spatialDiv (cubicConvectionFlux (fun z ↦ u z ω)) x ∂μ = 0) :
    ∫ ω, (strainMatrix (fun y ↦ u y ω) x ^ 3).trace ∂μ =
      -(3 / 4 : ℝ) * ∫ ω, vortexStretching (fun y ↦ u y ω) x ∂μ := by
  have h := hdiv_mean
  simp_rw [← fun ω ↦ trace_velGradMatrix_cube_eq_spatialDiv_three_halves (hu_cd ω) (hdiv ω) x,
    fun ω ↦ trace_velGradMatrix_cube_eq_trace_strain_cube_add (hdiv ω x)] at h
  rw [integral_add hS3_int (hvs_int.const_mul (3 / 4 : ℝ)), integral_const_mul] at h; linarith

/-- **Theorem 1, Eq. (`grad-tr sw1-1`), line 352.** $\langle |\nabla S|^2 \rangle =
\frac{1}{2}\langle |\nabla \omega|^2 \rangle$. -/
theorem mean_strainGradNormSq_eq_half_vorticityGradNormSq {u : Vec3 → Ω → Vec3} {x : Vec3}
    (hu_cd : ∀ ω, ContDiff ℝ 3 (fun y ↦ u y ω)) (hdiv : ∀ ω y, spatialDiv (fun z ↦ u z ω) y = 0)
    (hgradS_int : Integrable (fun ω ↦ strainGradNormSq (fun y ↦ u y ω) x) μ)
    (hgradω_int : Integrable (fun ω ↦ vecFieldGradNormSq (vecCurl (fun y ↦ u y ω)) x) μ)
    (hdiv_mean : ∫ ω, spatialDiv (viscStrainFlux (fun z ↦ u z ω)) x ∂μ = 0) :
    ∫ ω, strainGradNormSq (fun y ↦ u y ω) x ∂μ =
      (1 / 2 : ℝ) * ∫ ω, vecFieldGradNormSq (vecCurl (fun y ↦ u y ω)) x ∂μ := by
  have h := hdiv_mean
  simp_rw [← fun ω ↦
    strainGradNormSq_sub_half_vorticityGradNormSq_eq_spatialDiv (hu_cd ω) (hdiv ω) x] at h
  rw [integral_sub hgradS_int (hgradω_int.const_mul (1 / 2 : ℝ)), integral_const_mul] at h; linarith

theorem IsotropicFlowEnsemble.mean_strainNormSq_eq_half_vorticity_sq {ρ ν : ℝ} {I : Set ℝ}
    (E : IsotropicFlowEnsemble Ω μ ρ ν I) (x : Vec3) {t : ℝ} (ht : t ∈ I) :
    ∫ ω, strainNormSq (fun y ↦ E.u y t ω) x ∂μ =
      (1 / 2 : ℝ) * ∫ ω, ‖vecCurl (fun y ↦ E.u y t ω) x‖ ^ 2 ∂μ :=
  Papers.arxiv_2101_00375.mean_strainNormSq_eq_half_vorticity_sq
    (fun ω ↦ (E.contDiff_u_space t ht ω).of_le (by norm_num))
    (fun ω ↦ (E.isClassicalNS ω).spatialDiv_eq_zero ht) (E.integrable_observables x t ht).2.2.2.1
    (E.integrable_observables x t ht).2.2.1 (E.homogeneous_fluxes x t ht).1

theorem IsotropicFlowEnsemble.mean_trace_strain_cube_eq {ρ ν : ℝ} {I : Set ℝ}
    (E : IsotropicFlowEnsemble Ω μ ρ ν I) (x : Vec3) {t : ℝ} (ht : t ∈ I) :
    ∫ ω, (strainMatrix (fun y ↦ E.u y t ω) x ^ 3).trace ∂μ =
      -(3 / 4 : ℝ) * ∫ ω, vortexStretching (fun y ↦ E.u y t ω) x ∂μ :=
  Papers.arxiv_2101_00375.mean_trace_strain_cube_eq
    (E.contDiff_u_space t ht) (fun ω ↦ (E.isClassicalNS ω).spatialDiv_eq_zero ht)
    (E.integrable_observables x t ht).2.2.2.2.1 (E.integrable_observables x t ht).2.2.2.2.2.1
    (E.homogeneous_fluxes x t ht).2.1

theorem IsotropicFlowEnsemble.mean_strainGradNormSq_eq_half_vorticityGradNormSq {ρ ν : ℝ}
    {I : Set ℝ} (E : IsotropicFlowEnsemble Ω μ ρ ν I) (x : Vec3) {t : ℝ} (ht : t ∈ I) :
    ∫ ω, strainGradNormSq (fun y ↦ E.u y t ω) x ∂μ =
      (1 / 2 : ℝ) * ∫ ω, vecFieldGradNormSq (vecCurl (fun y ↦ E.u y t ω)) x ∂μ :=
  Papers.arxiv_2101_00375.mean_strainGradNormSq_eq_half_vorticityGradNormSq
    (E.contDiff_u_space t ht) (fun ω ↦ (E.isClassicalNS ω).spatialDiv_eq_zero ht)
    (E.integrable_observables x t ht).2.2.2.2.2.2.1
    (E.integrable_observables x t ht).2.2.2.2.2.2.2.1 (E.homogeneous_fluxes x t ht).2.2.1

end Theorem1

/-! ### 2. Kinetic energy and rate-of-strain dissipation identities (lines 364, 367) -/

section DissipationRates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integral_lincomb5 {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} {c₂ c₃ c₄ c₅ : ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) :
    ∫ ω, (f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₅ * f₅ ω) ∂μ =
      (∫ ω, f₁ ω ∂μ) + c₂ * (∫ ω, f₂ ω ∂μ) + c₃ * (∫ ω, f₃ ω ∂μ) +
        c₄ * (∫ ω, f₄ ω ∂μ) + c₅ * (∫ ω, f₅ ω ∂μ) := by
  have hi2 := h₁.add (h₂.const_mul c₂); have hi3 := hi2.add (h₃.const_mul c₃)
  rw [integral_add (f := fun ω ↦ f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω)
      (hi3.add (h₄.const_mul c₄)) (h₅.const_mul c₅),
    integral_add (f := fun ω ↦ f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) hi3 (h₄.const_mul c₄),
    integral_add (f := fun ω ↦ f₁ ω + c₂ * f₂ ω) hi2 (h₃.const_mul c₃),
    integral_add h₁ (h₂.const_mul c₂)]; simp only [integral_const_mul]

/-- **Repaired kinetic energy dissipation identity (line 364).**
$\frac{\partial}{\partial t}\langle \|u(x, t)\|^2 \rangle = -2\nu \langle \|\omega(x, t)\|^2
\rangle$. -/
theorem timeDeriv_mean_vel_norm_sq {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Ω → Vec3}
    {p : Vec3 → ℝ → Ω → ℝ}
    (hns : ∀ ω, IsClassicalNavierStokes3D ρ ν I (fun y s ↦ u y s ω) (fun y s ↦ p y s ω))
    {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hdt_int : deriv (fun s ↦ ∫ ω, ‖u x s ω‖ ^ 2 ∂μ) t = ∫ ω, deriv (fun s ↦ ‖u x s ω‖ ^ 2) t ∂μ)
    (hω_int : Integrable (fun ω ↦ ‖vecCurl (fun y ↦ u y t ω) x‖ ^ 2) μ)
    (hcross_int : Integrable (fun ω ↦
      spatialDiv (fun y ↦ crossProduct3D (u y t ω) (vecCurl (fun z ↦ u z t ω) y)) x) μ)
    (hlap_int : Integrable (fun ω ↦ Δ (fun y ↦ ‖u y t ω‖ ^ 2) x) μ)
    (hadv_int : Integrable (fun ω ↦ ⟪u x t ω, ∇ (fun y ↦ ‖u y t ω‖ ^ 2) x⟫_ℝ) μ)
    (hpu_int : Integrable (fun ω ↦ spatialDiv (fun y ↦ p y t ω • u y t ω) x) μ)
    (hcross_mean :
      ∫ ω, spatialDiv (fun y ↦ crossProduct3D (u y t ω) (vecCurl (fun z ↦ u z t ω) y)) x ∂μ = 0)
    (hlap_mean : ∫ ω, Δ (fun y ↦ ‖u y t ω‖ ^ 2) x ∂μ = 0)
    (hpu_mean : ∫ ω, spatialDiv (fun y ↦ p y t ω • u y t ω) x ∂μ = 0)
    (hu2u_mean : ∫ ω, spatialDiv (fun y ↦ ‖u y t ω‖ ^ 2 • u y t ω) x ∂μ = 0) :
    deriv (fun s ↦ ∫ ω, ‖u x s ω‖ ^ 2 ∂μ) t =
      -2 * ν * ∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ^ 2 ∂μ := by
  have hadj := meanTaylorAdjoint_eq_zero (ν := ν)
    (fun ω ↦ ((hns ω).contDiff_space ht).differentiable (by norm_num) x)
    (fun ω ↦ (((hns ω).contDiff_space ht).norm_sq ℝ).differentiable (by norm_num) x)
    (fun ω ↦ (hns ω).spatialDiv_eq_zero ht x) hlap_int hadv_int hlap_mean hu2u_mean
  rw [hdt_int]; simp_rw [fun ω ↦ show deriv (fun s ↦ ‖u x s ω‖ ^ 2) t =
    taylorAdjoint ν (fun y ↦ u y t ω) (fun y ↦ ‖u y t ω‖ ^ 2) x +
      (-2 * ν) * ‖vecCurl (fun y ↦ u y t ω) x‖ ^ 2 +
      (2 * ν) * spatialDiv (fun y ↦ crossProduct3D (u y t ω) (vecCurl (fun z ↦ u z t ω) y)) x +
      (-ν) * Δ (fun y ↦ ‖u y t ω‖ ^ 2) x + (-2 * ρ⁻¹) * spatialDiv (fun y ↦ p y t ω • u y t ω) x by
      linarith [vel_norm_sq_sub_taylorAdjoint_eq (hns ω) ht (x := x)]]
  rw [integral_lincomb5 (by simp_rw [taylorAdjoint_def]; exact (hlap_int.const_mul ν).sub hadv_int)
    hω_int hcross_int hlap_int hpu_int, hadj, hcross_mean, hlap_mean, hpu_mean]; ring

/-- **Mean kinetic energy dissipation rate $\frac{\partial}{\partial t}\langle \frac{1}{2}
\|u(x, t)\|^2 \rangle = -\nu \langle \|\omega(x, t)\|^2 \rangle$ (line 364).** -/
theorem timeDeriv_mean_half_vel_norm_sq {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Ω → Vec3}
    {p : Vec3 → ℝ → Ω → ℝ}
    (hns : ∀ ω, IsClassicalNavierStokes3D ρ ν I (fun y s ↦ u y s ω) (fun y s ↦ p y s ω))
    {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hdt_int : deriv (fun s ↦ ∫ ω, ‖u x s ω‖ ^ 2 ∂μ) t = ∫ ω, deriv (fun s ↦ ‖u x s ω‖ ^ 2) t ∂μ)
    (hω_int : Integrable (fun ω ↦ ‖vecCurl (fun y ↦ u y t ω) x‖ ^ 2) μ)
    (hcross_int : Integrable (fun ω ↦
      spatialDiv (fun y ↦ crossProduct3D (u y t ω) (vecCurl (fun z ↦ u z t ω) y)) x) μ)
    (hlap_int : Integrable (fun ω ↦ Δ (fun y ↦ ‖u y t ω‖ ^ 2) x) μ)
    (hadv_int : Integrable (fun ω ↦ ⟪u x t ω, ∇ (fun y ↦ ‖u y t ω‖ ^ 2) x⟫_ℝ) μ)
    (hpu_int : Integrable (fun ω ↦ spatialDiv (fun y ↦ p y t ω • u y t ω) x) μ)
    (hcross_mean :
      ∫ ω, spatialDiv (fun y ↦ crossProduct3D (u y t ω) (vecCurl (fun z ↦ u z t ω) y)) x ∂μ = 0)
    (hlap_mean : ∫ ω, Δ (fun y ↦ ‖u y t ω‖ ^ 2) x ∂μ = 0)
    (hpu_mean : ∫ ω, spatialDiv (fun y ↦ p y t ω • u y t ω) x ∂μ = 0)
    (hu2u_mean : ∫ ω, spatialDiv (fun y ↦ ‖u y t ω‖ ^ 2 • u y t ω) x ∂μ = 0) :
    deriv (fun s ↦ ∫ ω, (1 / 2 : ℝ) * ‖u x s ω‖ ^ 2 ∂μ) t =
      -ν * ∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ^ 2 ∂μ := by
  rw [show (fun s ↦ ∫ ω, (1 / 2 : ℝ) * ‖u x s ω‖ ^ 2 ∂μ) =
      fun s ↦ (1 / 2 : ℝ) * ∫ ω, ‖u x s ω‖ ^ 2 ∂μ from funext fun s ↦ integral_const_mul _ _,
    deriv_const_mul_field, timeDeriv_mean_vel_norm_sq hns ht hdt_int hω_int hcross_int hlap_int
      hadv_int hpu_int hcross_mean hlap_mean hpu_mean hu2u_mean]; ring

/-- **Rate-of-strain dissipation and vortex-stretching balance (line 367).**
$\frac{\partial}{\partial t}\langle |S(x, t)|^2 \rangle + \nu\langle |\nabla\omega(x, t)|^2
\rangle = \langle \omega(x, t) \cdot S(x, t)\omega(x, t) \rangle$. -/
theorem timeDeriv_mean_strainNormSq_add {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Ω → Vec3}
    {p : Vec3 → ℝ → Ω → ℝ}
    (hns : ∀ ω, IsClassicalNavierStokes3D ρ ν I (fun y s ↦ u y s ω) (fun y s ↦ p y s ω))
    {x : Vec3} {t : ℝ} (ht : t ∈ I) (hu_space : ∀ ω, ContDiff ℝ 3 (fun y ↦ u y t ω))
    (hp_space : ∀ ω, ContDiff ℝ 3 (fun y ↦ p y t ω))
    (hu_joint : ∀ ω, ContDiffAt ℝ 2 (Function.uncurry fun y s ↦ u y s ω) (x, t))
    (hdt_int : deriv (fun s ↦ ∫ ω, strainNormSq (fun y ↦ u y s ω) x ∂μ) t =
      ∫ ω, deriv (fun s ↦ strainNormSq (fun y ↦ u y s ω) x) t ∂μ)
    (hvs_int : Integrable (fun ω ↦ vortexStretching (fun y ↦ u y t ω) x) μ)
    (hgradω_int : Integrable (fun ω ↦ vecFieldGradNormSq (vecCurl (fun y ↦ u y t ω)) x) μ)
    (hp_div_int : Integrable (fun ω ↦
      spatialDiv (pressureStrainFlux (fun z ↦ u z t ω) (fun z ↦ p z t ω)) x) μ)
    (hu_div_int : Integrable (fun ω ↦ spatialDiv (strainConvectionFlux (fun z ↦ u z t ω)) x) μ)
    (hvisc_div_int : Integrable (fun ω ↦ spatialDiv (viscStrainFlux (fun z ↦ u z t ω)) x) μ)
    (hadj_lap_int : Integrable (fun ω ↦ Δ (fun y ↦ strainNormSq (fun z ↦ u z t ω) y) x) μ)
    (hadj_adv_int :
      Integrable (fun ω ↦ ⟪u x t ω, ∇ (fun y ↦ strainNormSq (fun z ↦ u z t ω) y) x⟫_ℝ) μ)
    (hp_div_mean :
      ∫ ω, spatialDiv (pressureStrainFlux (fun z ↦ u z t ω) (fun z ↦ p z t ω)) x ∂μ = 0)
    (hu_div_mean : ∫ ω, spatialDiv (strainConvectionFlux (fun z ↦ u z t ω)) x ∂μ = 0)
    (hvisc_div_mean : ∫ ω, spatialDiv (viscStrainFlux (fun z ↦ u z t ω)) x ∂μ = 0)
    (hadj_lap_mean : ∫ ω, Δ (fun y ↦ strainNormSq (fun z ↦ u z t ω) y) x ∂μ = 0)
    (hadj_div_mean :
      ∫ ω, spatialDiv (fun y ↦ strainNormSq (fun z ↦ u z t ω) y • u y t ω) x ∂μ = 0) :
    deriv (fun s ↦ ∫ ω, strainNormSq (fun y ↦ u y s ω) x ∂μ) t +
      ν * ∫ ω, vecFieldGradNormSq (vecCurl (fun y ↦ u y t ω)) x ∂μ =
    ∫ ω, vortexStretching (fun y ↦ u y t ω) x ∂μ := by
  have hadj := meanTaylorAdjoint_eq_zero (ν := ν)
    (fun ω ↦ ((hns ω).contDiff_space ht).differentiable (by norm_num) x)
    (fun ω ↦ (contDiff_strainNormSq (hu_space ω)).differentiable (by norm_num) x)
    (fun ω ↦ (hns ω).spatialDiv_eq_zero ht x) hadj_lap_int hadj_adv_int hadj_lap_mean hadj_div_mean
  rw [hdt_int]; simp_rw [fun ω ↦ show deriv (fun s ↦ strainNormSq (fun y ↦ u y s ω) x) t =
    taylorAdjoint ν (fun y ↦ u y t ω) (fun y ↦ strainNormSq (fun z ↦ u z t ω) y) x +
      1 * vortexStretching (fun y ↦ u y t ω) x +
      (-ν) * vecFieldGradNormSq (vecCurl (fun y ↦ u y t ω)) x +
      (-(2 * ρ⁻¹)) * spatialDiv (pressureStrainFlux (fun z ↦ u z t ω) (fun z ↦ p z t ω)) x +
      (-1) * (spatialDiv (strainConvectionFlux (fun z ↦ u z t ω)) x +
        2 * ν * spatialDiv (viscStrainFlux (fun z ↦ u z t ω)) x) by
      linarith [strainNormSq_sub_taylorAdjoint_eq_div
        (hns ω) ht (hu_space ω) (hp_space ω) (hu_joint ω)]]
  rw [integral_lincomb5 (f₅ := fun ω ↦ spatialDiv (strainConvectionFlux (fun z ↦ u z t ω)) x +
        2 * ν * spatialDiv (viscStrainFlux (fun z ↦ u z t ω)) x)
      (by simp_rw [taylorAdjoint_def]; exact (hadj_lap_int.const_mul ν).sub hadj_adv_int)
      hvs_int hgradω_int hp_div_int (hu_div_int.add (hvisc_div_int.const_mul (2 * ν))),
    integral_add hu_div_int (hvisc_div_int.const_mul (2 * ν)),
    integral_const_mul, hadj, hp_div_mean, hu_div_mean, hvisc_div_mean]; ring

theorem IsotropicFlowEnsemble.hasDerivAt_mean_vel_norm_sq {ρ ν : ℝ} {I : Set ℝ}
    (E : IsotropicFlowEnsemble Ω μ ρ ν I) (x : Vec3) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ ω, ‖E.u x s ω‖ ^ 2 ∂μ)
      (-2 * ν * ∫ ω, ‖vecCurl (fun y ↦ E.u y t ω) x‖ ^ 2 ∂μ) t := by
  obtain ⟨_, hdt_m, s₀, hs₀, bound, hbound_int, hbound⟩ := E.regular_timeDeriv_vel_sq x t ht
  obtain ⟨_, _, hω2, _, _, _, _, _, hcr, hlap, hadv, hpu, _⟩ := E.integrable_observables x t ht
  obtain ⟨_, _, _, hcrm, hlapm, hpum, hu2um⟩ := E.homogeneous_fluxes x t ht
  have hI_nhds : ∀ᶠ r in 𝓝 t, r ∈ I := IsOpen.mem_nhds E.isOpen_I ht
  obtain ⟨hhd, hderiv⟩ := deriv_integral_eq_integral_deriv (Filter.inter_mem hs₀ hI_nhds)
    (hI_nhds.mono fun r hr ↦ (E.regular_timeDeriv_vel_sq x r hr).1)
    (E.integrable_observables x t ht).1 hdt_m (hbound.mono fun ω hω r hr ↦ hω r hr.1) hbound_int
    (Filter.Eventually.of_forall fun ω r hr ↦ by
      have hd := hasDerivAt_norm_sq_vec3
        ((E.isClassicalNS ω).differentiableAt_time x hr.2).hasDerivAt
      rw [hd.deriv]; exact hd)
  rw [← hderiv] at hhd
  rwa [← timeDeriv_mean_vel_norm_sq E.isClassicalNS ht hderiv
    hω2 hcr hlap hadv hpu hcrm hlapm hpum hu2um]

/-- **Refutation of the literal energy dissipation equation $\frac{\partial}{\partial t}
\langle \|u\|^2 \rangle = -\nu \langle \|\omega\|^2 \rangle$ (line 364).** On the periodic-box
ensemble of `viscousSinShearVel3D 1` on $[0, 2\pi]^3$ with kinematic viscosity $\nu = 1$ at
$(x, t) = (0, 0)$, the mean enstrophy satisfies $\langle \|\omega(0, 0)\|^2 \rangle = \frac{1}{2}
> 0$, so $\frac{\partial}{\partial t}\langle \|u(0, 0)\|^2 \rangle = -2 \cdot 1 \cdot
\langle \|\omega(0, 0)\|^2 \rangle \ne -1 \cdot \langle \|\omega(0, 0)\|^2 \rangle$. -/
theorem periodicBox_sinShear_refutes_literal_energy_dissipation :
    ∃ (E : IsotropicFlowEnsemble Vec3 (periodicBoxMeasure (2 * Real.pi)) 1 1 Set.univ),
      deriv (fun s ↦ ∫ ω, ‖E.u 0 s ω‖ ^ 2 ∂periodicBoxMeasure (2 * Real.pi)) 0 ≠
        -(1 : ℝ) * ∫ ω, ‖vecCurl (fun y ↦ E.u y 0 ω) 0‖ ^ 2 ∂periodicBoxMeasure (2 * Real.pi) := by
  obtain ⟨E, hω_pos⟩ := exists_nontrivial_isotropicFlowEnsemble zero_lt_one
  refine ⟨E, ?_⟩
  rw [(E.hasDerivAt_mean_vel_norm_sq 0 (mem_univ 0)).deriv]
  linarith

end DissipationRates

/-! ### 3. Theorem 2 — Regularized vorticity evolution and entropy decay inequality -/

section Theorem2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ρ ν : ℝ} {I : Set ℝ}

/-- **Nonlinear transformation of $\|\omega\|^2$ under $\partial_t - L^\star$ (Eq. `phi eq1`,
line 384).** -/
theorem sub_taylorAdjoint_comp_vorticity_sq {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    {Ψ : ℝ → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ (‖vecCurl (fun y ↦ u y t) x‖ ^ 2)) :
    deriv (fun s ↦ Ψ (‖vecCurl (fun y ↦ u y s) x‖ ^ 2)) t -
      taylorAdjoint ν (fun y ↦ u y t) (fun y ↦ Ψ (‖vecCurl (fun z ↦ u z t) y‖ ^ 2)) x =
    2 * deriv Ψ (‖vecCurl (fun y ↦ u y t) x‖ ^ 2) * vortexStretching (fun y ↦ u y t) x -
      2 * ν * deriv Ψ (‖vecCurl (fun y ↦ u y t) x‖ ^ 2) *
        vecFieldGradNormSq (vecCurl (fun y ↦ u y t)) x -
      ν * deriv (deriv Ψ) (‖vecCurl (fun y ↦ u y t) x‖ ^ 2) *
        ‖∇ (fun y ↦ ‖vecCurl (fun z ↦ u z t) y‖ ^ 2) x‖ ^ 2 := by
  let g_s : ℝ → ℝ := fun s ↦ ‖vecCurl (fun y ↦ u y s) x‖ ^ 2
  let g : Vec3 → ℝ := fun y ↦ ‖vecCurl (fun z ↦ u z t) y‖ ^ 2
  have hg_cd : ContDiff ℝ 2 g := ((hu_space.vecCurl (by decide)).norm_sq ℝ)
  have hg_d : ∀ z, HasFDerivAt g (fderiv ℝ g z) z :=
    fun z ↦ (hg_cd.differentiable (by norm_num) z).hasFDerivAt
  have hchain : ∀ {φ : ℝ → ℝ}, ContDiffAt ℝ 2 φ (g x) →
      ⟪u x t, ∇ (fun y ↦ φ (g y)) x⟫_ℝ = deriv φ (g x) * ⟪u x t, ∇ g x⟫_ℝ ∧
      Δ (fun y ↦ φ (g y)) x = deriv (deriv φ) (g x) * ‖∇ g x‖ ^ 2 + deriv φ (g x) * Δ g x := by
    intro φ hφ; have hφ_ev : ∀ᶠ r in 𝓝 (g x), ContDiffAt ℝ 2 φ r := hφ.eventually (by simp)
    have hφ_d : ∀ {r}, ContDiffAt ℝ 2 φ r → HasDerivAt φ (deriv φ r) r :=
      fun hr ↦ (hr.differentiableAt (by norm_num)).hasDerivAt
    have hφ'_diff : DifferentiableAt ℝ (deriv φ) (g x) :=
      (((hφ.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const (1 : ℝ))).congr_of_eventuallyEq (hφ_ev.mono fun r hr ↦ by
          dsimp only; rw [(hφ_d hr).hasFDerivAt.fderiv]; simp)
    refine ⟨?_, ?_⟩
    · rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single]
      change fderiv ℝ (φ ∘ g) x (single j 1) * u x t j =
        deriv φ (g x) * (fderiv ℝ g x (single j 1) * u x t j)
      rw [((hφ_d hφ).comp_hasFDerivAt x (hg_d x)).fderiv]; simp; ring
    · rw [show (fun y ↦ φ (g y)) = φ ∘ g from rfl,
        laplacian_eq_sum_fderiv_single (hφ.comp x hg_cd.contDiffAt),
        laplacian_eq_sum_fderiv_single hg_cd.contDiffAt, norm_sq_vec3_eq_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev_j : (fun z ↦ fderiv ℝ (φ ∘ g) z (single j 1)) =ᶠ[𝓝 x]
          fun z ↦ deriv φ (g z) * fderiv ℝ g z (single j 1) :=
        (hg_cd.continuous.continuousAt.eventually hφ_ev).mono fun z hz ↦ by
          change fderiv ℝ (φ ∘ g) z (single j 1) = deriv φ (g z) * fderiv ℝ g z (single j 1)
          rw [((hφ_d hz).comp_hasFDerivAt z (hg_d z)).fderiv]; simp
      have hd1 : HasFDerivAt (fun z ↦ deriv φ (g z)) (deriv (deriv φ) (g x) • fderiv ℝ g x) x := by
        simpa [Function.comp_def] using hφ'_diff.hasDerivAt.comp_hasFDerivAt x (hg_d x)
      have hd2 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ g z (single j (1 : ℝ))) x :=
        ((hg_cd.fderiv_right (m := 1) (by decide)).clm_apply
          (contDiff_const : ContDiff ℝ 1 fun _ : Vec3 ↦ (single j (1 : ℝ) : Vec3))
          ).differentiable one_ne_zero x
      have hd_prod := (hd1.mul hd2.hasFDerivAt).fderiv
      change fderiv ℝ (fun z ↦ deriv φ (g z) * fderiv ℝ g z (single j 1)) x = _ at hd_prod
      rw [hev_j.fderiv_eq, hd_prod, grad_apply_eq_fderiv_single]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
  obtain ⟨hg_half, hl_half⟩ := hchain (contDiffAt_const.mul contDiffAt_id :
    ContDiffAt ℝ 2 (fun r : ℝ ↦ (1 / 2 : ℝ) * r) (g x))
  have hd_half : deriv (fun r : ℝ ↦ (1 / 2 : ℝ) * r) = fun _ ↦ (1 / 2 : ℝ) :=
    funext fun r ↦ by rw [deriv_const_mul_field, deriv_id'']; ring
  have hhalf := half_vorticity_norm_sq_sub_taylorAdjoint_eq hns ht hu_space hp_space hu_joint
  change deriv (fun s ↦ (1 / 2 : ℝ) * g_s s) t -
    taylorAdjoint ν (fun y ↦ u y t) (fun y ↦ (1 / 2 : ℝ) * g y) x = _ at hhalf
  rw [deriv_const_mul_field (1 / 2 : ℝ), taylorAdjoint_def, hl_half, hg_half, hd_half, deriv_const]
    at hhalf
  obtain ⟨hg_Ψ, hl_Ψ⟩ := hchain hΨ
  rw [show (fun s ↦ Ψ (‖vecCurl (fun y ↦ u y s) x‖ ^ 2)) = Ψ ∘ g_s from rfl,
    deriv_comp t (hΨ.differentiableAt (by norm_num))
      (hasDerivAt_norm_sq_vec3 (hasDerivAt_vecCurl hu_joint)).differentiableAt,
    taylorAdjoint_def, hl_Ψ, hg_Ψ]
  have hlin : deriv g_s t - (ν * Δ g x - ⟪u x t, ∇ g x⟫_ℝ) =
      2 * vortexStretching (fun y ↦ u y t) x -
        2 * ν * vecFieldGradNormSq (vecCurl (fun y ↦ u y t)) x := by linarith
  dsimp only [g] at hlin ⊢; linear_combination deriv Ψ (g x) * hlin

/-- **Pointwise gradient inequality for $\|\omega\|^2$ (line 389):**
$\|\nabla(\|\omega(x)\|^2)\|^2 \le 4\|\omega(x)\|^2 |\nabla\omega(x)|^2$. -/
theorem grad_norm_sq_vorticity_le {u : Vec3 → Vec3} (hu : ContDiff ℝ 2 u) (x : Vec3) :
    ‖∇ (fun y ↦ ‖vecCurl u y‖ ^ 2) x‖ ^ 2 ≤
      4 * ‖vecCurl u x‖ ^ 2 * vecFieldGradNormSq (vecCurl u) x := by
  let w := vecCurl u; have hw_cd : ContDiff ℝ 1 w := hu.vecCurl (by decide)
  rw [norm_sq_vec3_eq_sum, norm_sq_vec3_eq_sum, vecFieldGradNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hgk : ∇ (fun y ↦ ‖w y‖ ^ 2) x k =
      2 * ∑ i : Fin 3, w x i * fderiv ℝ (fun y ↦ w y i) x (single k 1) := by
    rw [grad_apply_eq_fderiv_single, show (fun y ↦ ‖w y‖ ^ 2) = fun y ↦ ∑ i : Fin 3, (w y i) ^ 2
        from funext fun y ↦ norm_sq_vec3_eq_sum (w y),
      (HasFDerivAt.fun_sum fun i _ ↦ by simpa [nsmul_eq_mul, mul_comm, mul_assoc] using
        ((coord_diffAt (hw_cd.differentiable one_ne_zero x) i).hasFDerivAt.pow 2)).fderiv,
      Finset.mul_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hgk, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ w x i) (fun i ↦ fderiv ℝ (fun y ↦ w y i) x (single k 1))) (by norm_num)

/-- **Regularized power evolution of $\|\omega\|^2 + \delta$ under $\partial_t - L^\star$
(Eq. `phi 2`, line 393).** -/
theorem sub_taylorAdjoint_regularized_vorticity_pow {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) (hν : 0 ≤ ν) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) {δ q : ℝ} (hδ : 0 < δ) (_hq : 1 ≤ q) :
    let wSq := fun y ↦ ‖vecCurl (fun z ↦ u z t) y‖ ^ 2
    let ψ' := (q / 2 : ℝ) * (wSq x + δ) ^ (q / 2 - 1 : ℝ)
    deriv (fun s ↦ (‖vecCurl (fun y ↦ u y s) x‖ ^ 2 + δ) ^ (q / 2 : ℝ)) t -
      taylorAdjoint ν (fun y ↦ u y t)
        (fun y ↦ (‖vecCurl (fun z ↦ u z t) y‖ ^ 2 + δ) ^ (q / 2 : ℝ)) x ≤
    -2 * ν * ψ' * ((q - 1) / 4) *
        (‖∇ (fun y ↦ ‖vecCurl (fun z ↦ u z t) y‖ ^ 2) x‖ ^ 2 / (wSq x + δ)) +
      2 * ψ' * vortexStretching (fun y ↦ u y t) x := by
  intro wSq ψ'; let Ψ : ℝ → ℝ := fun r ↦ (r + δ) ^ (q / 2 : ℝ)
  have hr₀_pos : 0 < wSq x + δ := by dsimp only [wSq]; positivity
  have hΨ_on : ContDiffOn ℝ ⊤ Ψ (Set.Ioi (-δ)) := ContDiffOn.rpow_const_of_ne
    (contDiff_id.add contDiff_const).contDiffOn
    fun r hr ↦ by simp only [Set.mem_Ioi] at hr; linarith
  have hΨ'_eq : ∀ᶠ r in 𝓝 (wSq x), deriv Ψ r = (q / 2 : ℝ) * (r + δ) ^ (q / 2 - 1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds
      (show wSq x ∈ Set.Ioi (-δ) by simp only [Set.mem_Ioi]; linarith)] with r hr
    simp only [Set.mem_Ioi] at hr; simpa [Ψ, one_mul] using
      (((hasDerivAt_id r).add_const δ).rpow_const (p := q / 2)
        (Or.inl (by dsimp only [id_eq]; linarith))).deriv
  have hΨ''_val : deriv (deriv Ψ) (wSq x) =
      (q / 2 : ℝ) * (q / 2 - 1 : ℝ) * ((wSq x + δ) ^ (q / 2 - 1 : ℝ) / (wSq x + δ)) := by
    have hhd := (((hasDerivAt_id (wSq x)).add_const δ).rpow_const (p := q / 2 - 1)
      (Or.inl hr₀_pos.ne')).const_mul (q / 2 : ℝ)
    dsimp only [id_eq] at hhd; rw [Filter.EventuallyEq.deriv_eq hΨ'_eq, hhd.deriv, one_mul,
      show (q / 2 - 1 - 1 : ℝ) = (q / 2 - 1 : ℝ) - 1 by ring, Real.rpow_sub hr₀_pos, Real.rpow_one]
    ring
  have hψ'_nonneg : 0 ≤ ψ' := mul_nonneg (by linarith) (Real.rpow_nonneg hr₀_pos.le _)
  have hgrad_le : ‖∇ wSq x‖ ^ 2 / (4 * (wSq x + δ)) ≤
      vecFieldGradNormSq (vecCurl (fun y ↦ u y t)) x := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * (wSq x + δ))]
    have hgn : 0 ≤ vecFieldGradNormSq (vecCurl (fun y ↦ u y t)) x := by
      rw [vecFieldGradNormSq_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [grad_norm_sq_vorticity_le (hu_space.of_le (by decide)) x]
  have hstep := sub_taylorAdjoint_comp_vorticity_sq hns ht hu_space hp_space hu_joint
    ((hΨ_on.of_le le_top).contDiffAt (isOpen_Ioi.mem_nhds (by simp only [Set.mem_Ioi]; linarith)))
  change deriv (fun s ↦ Ψ (‖vecCurl (fun y ↦ u y s) x‖ ^ 2)) t -
      taylorAdjoint ν (fun y ↦ u y t) (fun y ↦ Ψ (‖vecCurl (fun z ↦ u z t) y‖ ^ 2)) x ≤ _
  rw [hstep, hΨ'_eq.self_of_nhds, hΨ''_val]
  have hvisc_le : -2 * ν * ψ' * vecFieldGradNormSq (vecCurl (fun y ↦ u y t)) x ≤
      -2 * ν * ψ' * (‖∇ wSq x‖ ^ 2 / (4 * (wSq x + δ))) := by
    nlinarith [show 0 ≤ 2 * ν * ψ' by positivity]
  have halg : -2 * ν * ψ' * (‖∇ wSq x‖ ^ 2 / (4 * (wSq x + δ))) -
      ν * ((q / 2 : ℝ) * (q / 2 - 1 : ℝ) *
        ((wSq x + δ) ^ (q / 2 - 1 : ℝ) / (wSq x + δ))) * ‖∇ wSq x‖ ^ 2 =
      -2 * ν * ψ' * ((q - 1) / 4) * (‖∇ wSq x‖ ^ 2 / (wSq x + δ)) := by
    dsimp only [ψ']; field_simp [hr₀_pos.ne']; ring
  dsimp only [wSq, ψ'] at halg hvisc_le ⊢; linarith

/-- **Pointwise regularized vorticity-norm evolution inequality ($q = 1$, $\delta > 0$):**
$(\partial_t - L^\star)\sqrt{\|\omega(x, t)\|^2 + \delta} \le |S(x, t)| \|\omega(x, t)\|$. -/
theorem sub_taylorAdjoint_sqrt_vorticity_sq_add_le {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) (hν : 0 ≤ ν) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) {δ : ℝ} (hδ : 0 < δ) :
    deriv (fun s ↦ Real.sqrt (‖vecCurl (fun y ↦ u y s) x‖ ^ 2 + δ)) t -
      taylorAdjoint ν (fun y ↦ u y t)
        (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t) y‖ ^ 2 + δ)) x ≤
    Real.sqrt (strainNormSq (fun y ↦ u y t) x) * ‖vecCurl (fun y ↦ u y t) x‖ := by
  have hq1 := sub_taylorAdjoint_regularized_vorticity_pow
    hns hν ht hu_space hp_space hu_joint hδ (le_refl (1 : ℝ))
  dsimp only at hq1; simp only [sub_self, zero_div, mul_zero, zero_mul, zero_add] at hq1
  simp_rw [fun w : Vec3 ↦ Real.sqrt_eq_rpow (‖w‖ ^ 2 + δ)]
  let w := vecCurl (fun y ↦ u y t) x; let r := ‖w‖ ^ 2 + δ; have hr_pos : 0 < r := by positivity
  have hcoeff : 2 * ((1 / 2 : ℝ) * r ^ (1 / 2 - 1 : ℝ)) = (r ^ (1 / 2 : ℝ))⁻¹ := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hr_pos.le]; ring
  have hdiv_le : (r ^ (1 / 2 : ℝ))⁻¹ * ‖w‖ ^ 2 ≤ ‖w‖ := by
    rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
    have hnorm_le : ‖w‖ ≤ r ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [norm_nonneg w]
  calc deriv (fun s ↦ (‖vecCurl (fun y ↦ u y s) x‖ ^ 2 + δ) ^ (1 / 2 : ℝ)) t -
        taylorAdjoint ν (fun y ↦ u y t)
          (fun y ↦ (‖vecCurl (fun z ↦ u z t) y‖ ^ 2 + δ) ^ (1 / 2 : ℝ)) x
      ≤ (r ^ (1 / 2 : ℝ))⁻¹ * vortexStretching (fun y ↦ u y t) x := by rwa [← hcoeff]
    _ ≤ (r ^ (1 / 2 : ℝ))⁻¹ * (Real.sqrt (strainNormSq (fun y ↦ u y t) x) * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_vortexStretching_le _ x))
          (inv_nonneg.mpr (Real.rpow_nonneg hr_pos.le _))
    _ ≤ Real.sqrt (strainNormSq (fun y ↦ u y t) x) * ‖w‖ := by
        nlinarith [Real.sqrt_nonneg (strainNormSq (fun y ↦ u y t) x)]

/-- **Ensemble regularized enstrophy production bound (Eq. `phi 2-1-1`, line 402):**
$\frac{\partial}{\partial t}\int \sqrt{\|\omega(x, t)\|^2 + \delta}\,d\mu \le
\frac{1}{\sqrt{2}}\int \|\omega(x, t)\|^2\,d\mu$. -/
theorem timeDeriv_mean_sqrt_vorticity_sq_add_le {u : Vec3 → ℝ → Ω → Vec3} {p : Vec3 → ℝ → Ω → ℝ}
    (hns : ∀ ω, IsClassicalNavierStokes3D ρ ν I (fun y s ↦ u y s ω) (fun y s ↦ p y s ω))
    (hν : 0 ≤ ν) {x : Vec3} {t : ℝ} (ht : t ∈ I) (hu_space : ∀ ω, ContDiff ℝ 3 (fun y ↦ u y t ω))
    (hp_space : ∀ ω, ContDiff ℝ 2 (fun y ↦ p y t ω))
    (hu_joint : ∀ ω, ContDiffAt ℝ 2 (Function.uncurry fun y s ↦ u y s ω) (x, t))
    {δ : ℝ} (hδ : 0 < δ)
    (hdt_int : deriv (fun s ↦ ∫ ω, Real.sqrt (‖vecCurl (fun y ↦ u y s ω) x‖ ^ 2 + δ) ∂μ) t =
      ∫ ω, deriv (fun s ↦ Real.sqrt (‖vecCurl (fun y ↦ u y s ω) x‖ ^ 2 + δ)) t ∂μ)
    (hdt_ω_int :
      Integrable (fun ω ↦ deriv (fun s ↦ Real.sqrt (‖vecCurl (fun y ↦ u y s ω) x‖ ^ 2 + δ)) t) μ)
    (hS_int : Integrable (fun ω ↦ strainNormSq (fun y ↦ u y t ω) x) μ)
    (hω_int : Integrable (fun ω ↦ ‖vecCurl (fun y ↦ u y t ω) x‖ ^ 2) μ)
    (hprod_int : Integrable (fun ω ↦
      Real.sqrt (strainNormSq (fun y ↦ u y t ω) x) * ‖vecCurl (fun y ↦ u y t ω) x‖) μ)
    (hlap_int :
      Integrable (fun ω ↦ Δ (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ)) x) μ)
    (hadv_int : Integrable (fun ω ↦
      ⟪u x t ω, ∇ (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ)) x⟫_ℝ) μ)
    (hlap_mean : ∫ ω, Δ (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ)) x ∂μ = 0)
    (hdiv_mean : ∫ ω,
      spatialDiv (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ) • u y t ω) x ∂μ = 0)
    (hconv_mean :
      ∫ ω, spatialDiv (spatialConvection (fun y ↦ u y t ω) (fun y ↦ u y t ω)) x ∂μ = 0) :
    deriv (fun s ↦ ∫ ω, Real.sqrt (‖vecCurl (fun y ↦ u y s ω) x‖ ^ 2 + δ) ∂μ) t ≤
      (1 / Real.sqrt 2) * ∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ^ 2 ∂μ := by
  have hadj_mean := meanTaylorAdjoint_eq_zero (ν := ν)
    (fun ω ↦ ((hns ω).contDiff_space ht).differentiable (by norm_num) x)
    (fun ω ↦ (((hu_space ω).vecCurl (m := 2) (by decide)).norm_sq ℝ).add contDiff_const |>.sqrt
      (fun y ↦ by positivity) |>.differentiable (by norm_num) x)
    (fun ω ↦ (hns ω).spatialDiv_eq_zero ht x) hlap_int hadv_int hlap_mean hdiv_mean
  have hadj_int : Integrable (fun ω ↦ taylorAdjoint ν (fun y ↦ u y t ω)
      (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ)) x) μ := by
    simp_rw [taylorAdjoint_def]; exact (hlap_int.const_mul ν).sub hadv_int
  have hcs := integral_mul_le_sqrt_mul_sqrt
    (f := fun ω ↦ Real.sqrt (strainNormSq (fun y ↦ u y t ω) x))
    (g := fun ω ↦ ‖vecCurl (fun y ↦ u y t ω) x‖)
    (by simpa only [Real.sq_sqrt (strainNormSq_nonneg _ _)] using hS_int) hω_int hprod_int
  simp only [Real.sq_sqrt (strainNormSq_nonneg _ _)] at hcs
  have hmean_s2 := mean_strainNormSq_eq_half_vorticity_sq (fun ω ↦ (hu_space ω).of_le (by decide))
    (fun ω ↦ (hns ω).spatialDiv_eq_zero ht) hS_int hω_int hconv_mean
  let W := ∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ^ 2 ∂μ; rw [hdt_int]
  calc ∫ ω, deriv (fun s ↦ Real.sqrt (‖vecCurl (fun y ↦ u y s ω) x‖ ^ 2 + δ)) t ∂μ
      ≤ ∫ ω, (taylorAdjoint ν (fun y ↦ u y t ω)
            (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ)) x +
          Real.sqrt (strainNormSq (fun y ↦ u y t ω) x) * ‖vecCurl (fun y ↦ u y t ω) x‖) ∂μ :=
        integral_mono hdt_ω_int (hadj_int.add hprod_int) fun ω ↦ by
          linarith [sub_taylorAdjoint_sqrt_vorticity_sq_add_le
            (hns ω) hν ht (hu_space ω) (hp_space ω) (hu_joint ω) hδ]
    _ ≤ Real.sqrt ((1 / 2 : ℝ) * W) * Real.sqrt W := by
        rw [integral_add hadj_int hprod_int, hadj_mean, zero_add, ← hmean_s2]; exact hcs
    _ = (1 / Real.sqrt 2) * W := by
        rw [Real.sqrt_mul (by norm_num), mul_assoc,
          Real.mul_self_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), one_div, Real.sqrt_inv, one_div]

/-- Paper's enstrophy–energy entropy functional (Eq. `enstropy`, line 376). -/
def entropyFunctional (μ : Measure Ω) (ν : ℝ) (u : Vec3 → ℝ → Ω → Vec3) (x : Vec3) (t : ℝ) : ℝ :=
  (∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ∂μ) + (1 / (Real.sqrt 2 * ν)) * ∫ ω, ‖u x t ω‖ ^ 2 ∂μ
lemma entropyFunctional_def (μ : Measure Ω) (ν : ℝ) (u : Vec3 → ℝ → Ω → Vec3) (x : Vec3) (t : ℝ) :
    entropyFunctional μ ν u x t = (∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ∂μ) +
      (1 / (Real.sqrt 2 * ν)) * ∫ ω, ‖u x t ω‖ ^ 2 ∂μ := rfl
@[simp, grind =] lemma entropyFunctional_apply (μ : Measure Ω) (ν : ℝ) (u : Vec3 → ℝ → Ω → Vec3)
    (x : Vec3) (t : ℝ) : entropyFunctional μ ν u x t = (∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ∂μ) +
      (1 / (Real.sqrt 2 * ν)) * ∫ ω, ‖u x t ω‖ ^ 2 ∂μ := rfl

/-- Sharp enstrophy–energy entropy functional with exact dissipation coefficient
$\frac{1}{2\sqrt{2}\nu}$. -/
def sharpEntropyFunctional (μ : Measure Ω) (ν : ℝ) (u : Vec3 → ℝ → Ω → Vec3)
    (x : Vec3) (t : ℝ) : ℝ :=
  (∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ∂μ) + (1 / (2 * Real.sqrt 2 * ν)) * ∫ ω, ‖u x t ω‖ ^ 2 ∂μ
lemma sharpEntropyFunctional_def (μ : Measure Ω) (ν : ℝ) (u : Vec3 → ℝ → Ω → Vec3)
    (x : Vec3) (t : ℝ) : sharpEntropyFunctional μ ν u x t =
      (∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ∂μ) +
        (1 / (2 * Real.sqrt 2 * ν)) * ∫ ω, ‖u x t ω‖ ^ 2 ∂μ := rfl
@[simp, grind =] lemma sharpEntropyFunctional_apply (μ : Measure Ω) (ν : ℝ)
    (u : Vec3 → ℝ → Ω → Vec3) (x : Vec3) (t : ℝ) : sharpEntropyFunctional μ ν u x t =
      (∫ ω, ‖vecCurl (fun y ↦ u y t ω) x‖ ∂μ) +
        (1 / (2 * Real.sqrt 2 * ν)) * ∫ ω, ‖u x t ω‖ ^ 2 ∂μ := rfl

private lemma antitone_Icc_of_hasDerivAt {Φ Φ' : ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hΦ : ∀ s ∈ Set.Icc t₁ t₂, HasDerivAt Φ (Φ' s) s) (hnonpos : ∀ s ∈ Set.Ioo t₁ t₂, Φ' s ≤ 0) :
    Φ t₂ ≤ Φ t₁ :=
  antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂)
    (fun s hs ↦ (hΦ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hΦ s (Ioo_subset_Icc_self
      (interior_Icc (a := t₁) (b := t₂) ▸ hs))).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hΦ s (Ioo_subset_Icc_self hs)).deriv]; exact hnonpos s hs)
    (left_mem_Icc.mpr ht₁₂) (right_mem_Icc.mpr ht₁₂) ht₁₂

private lemma IsotropicFlowEnsemble.integrable_sqrt_vorticity_sq_add [IsProbabilityMeasure μ]
    (E : IsotropicFlowEnsemble Ω μ ρ ν I) (x : Vec3) {t : ℝ} (ht : t ∈ I) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ω ↦ Real.sqrt (‖vecCurl (fun y ↦ E.u y t ω) x‖ ^ 2 + δ)) μ := by
  refine Integrable.mono'
    ((E.integrable_observables x t ht).2.1.add (integrable_const (Real.sqrt δ)))
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (((E.regular_timeDeriv_vorticity x t ht).1.norm.pow 2).add aestronglyMeasurable_const))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsub := (zero_le_sqrt_sq_add_sub_abs (r := ‖vecCurl (fun y ↦ E.u y t ω) x‖) hδ.le).2
  rw [abs_of_nonneg (norm_nonneg _)] at hsub; dsimp only [Pi.add_apply]; linarith

private lemma IsotropicFlowEnsemble.hasDerivAt_mean_sqrt_vorticity_sq_add [IsProbabilityMeasure μ]
    (E : IsotropicFlowEnsemble Ω μ ρ ν I) (x : Vec3) {t : ℝ} (ht : t ∈ I) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun s ↦ ∫ ω, Real.sqrt (‖vecCurl (fun y ↦ E.u y s ω) x‖ ^ 2 + δ) ∂μ)
      (∫ ω, deriv (fun s ↦ Real.sqrt (‖vecCurl (fun y ↦ E.u y s ω) x‖ ^ 2 + δ)) t ∂μ) t ∧
    Integrable
      (fun ω ↦ deriv (fun s ↦ Real.sqrt (‖vecCurl (fun y ↦ E.u y s ω) x‖ ^ 2 + δ)) t) μ := by
  obtain ⟨hω_m, hdt_m, s₀, hs₀, bound, hbound_int, hbound⟩ := E.regular_timeDeriv_vorticity x t ht
  have hI_nhds : ∀ᶠ r in 𝓝 t, r ∈ I := IsOpen.mem_nhds E.isOpen_I ht
  let w (r : ℝ) (ω : Ω) := vecCurl (fun y ↦ E.u y r ω) x
  let dw (r : ℝ) (ω : Ω) := deriv (fun τ ↦ w τ ω) r
  let F (r : ℝ) (ω : Ω) := Real.sqrt (‖w r ω‖ ^ 2 + δ)
  let F' (r : ℝ) (ω : Ω) := deriv (fun τ ↦ F τ ω) r
  have hF_diff : ∀ (ω : Ω) {r : ℝ} (_ : r ∈ I), HasDerivAt (fun τ ↦ F τ ω)
      ((2 * ⟪w r ω, dw r ω⟫_ℝ) / (2 * F r ω)) r := fun ω r hr ↦ by
    have hω_hd := hasDerivAt_vecCurl (E.contDiff_u_joint x r hr ω)
    have hω_hd' : HasDerivAt (fun τ ↦ w τ ω) (dw r ω) r := by
      dsimp only [w, dw]; rwa [hω_hd.deriv]
    exact ((hasDerivAt_norm_sq_vec3 hω_hd').add_const δ).sqrt (by positivity)
  have hF'_eq : ∀ (ω : Ω) {r : ℝ} (_ : r ∈ I), F' r ω = ⟪w r ω, dw r ω⟫_ℝ / F r ω :=
    fun ω r hr ↦ by
      dsimp only [F']; rw [(hF_diff ω hr).deriv]
      field_simp [(by positivity : F r ω ≠ 0)]
  have hF'_meas : AEStronglyMeasurable (F' t) μ := by
    rw [show F' t = fun ω ↦ ⟪w t ω, dw t ω⟫_ℝ * (F t ω)⁻¹ from
      funext fun ω ↦ by rw [hF'_eq ω ht, div_eq_mul_inv]]
    exact (hω_m.inner hdt_m).mul ((Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hω_m.norm.pow 2).add aestronglyMeasurable_const)).aemeasurable.inv.aestronglyMeasurable)
  have h_bound' : ∀ᵐ ω ∂μ, ∀ r ∈ s₀ ∩ I, ‖F' r ω‖ ≤ bound ω := by
    filter_upwards [hbound] with ω hω r hr
    have hsqrt_ge : ‖w r ω‖ ≤ F r ω := by
      (conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]); exact Real.sqrt_le_sqrt (by linarith)
    rw [hF'_eq ω hr.2, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    calc |⟪w r ω, dw r ω⟫_ℝ| / F r ω ≤ (‖w r ω‖ * ‖dw r ω‖) / F r ω :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (Real.sqrt_nonneg _)
      _ ≤ (F r ω * ‖dw r ω‖) / F r ω :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_ge (norm_nonneg _))
            (Real.sqrt_nonneg _)
      _ = ‖dw r ω‖ := mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
      _ ≤ bound ω := hω r hr.1
  exact ⟨(deriv_integral_eq_integral_deriv (Filter.inter_mem hs₀ hI_nhds)
    (hI_nhds.mono fun r hr ↦ Real.continuous_sqrt.comp_aestronglyMeasurable
      (((E.regular_timeDeriv_vorticity x r hr).1.norm.pow 2).add aestronglyMeasurable_const))
    (E.integrable_sqrt_vorticity_sq_add x ht hδ) hF'_meas h_bound' hbound_int
    (Filter.Eventually.of_forall fun ω r hr ↦ by
      rw [hF'_eq ω hr.2]; convert hF_diff ω hr.2 using 1
      field_simp [(by positivity : F r ω ≠ 0)])).1,
    Integrable.mono' hbound_int hF'_meas (h_bound'.mono fun ω hω ↦ hω t ⟨mem_of_mem_nhds hs₀, ht⟩)⟩

/-- **Sharp enstrophy–energy entropy decay inequality (`sharpEntropyFunctional_antitone`).** -/
theorem IsotropicFlowEnsemble.sharpEntropyFunctional_antitone [IsProbabilityMeasure μ]
    (E : IsotropicFlowEnsemble Ω μ ρ ν I) (hν : 0 < ν) (x : Vec3)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (hI : Set.Icc t₁ t₂ ⊆ I) :
    sharpEntropyFunctional μ ν E.u x t₂ ≤ sharpEntropyFunctional μ ν E.u x t₁ := by
  let c : ℝ := 1 / (2 * Real.sqrt 2 * ν)
  have hreg_anti : ∀ {δ : ℝ} (_ : 0 < δ),
      (∫ ω, Real.sqrt (‖vecCurl (fun y ↦ E.u y t₂ ω) x‖ ^ 2 + δ) ∂μ) +
        c * ∫ ω, ‖E.u x t₂ ω‖ ^ 2 ∂μ ≤
      (∫ ω, Real.sqrt (‖vecCurl (fun y ↦ E.u y t₁ ω) x‖ ^ 2 + δ) ∂μ) +
        c * ∫ ω, ‖E.u x t₁ ω‖ ^ 2 ∂μ :=
    fun {δ} hδ ↦ antitone_Icc_of_hasDerivAt ht₁₂
      (fun s hs ↦ (E.hasDerivAt_mean_sqrt_vorticity_sq_add x (hI hs) hδ).1.add
        ((E.hasDerivAt_mean_vel_norm_sq x (hI hs)).const_mul c))
      (fun s hs ↦ by
        have hs_in := hI (Ioo_subset_Icc_self hs)
        obtain ⟨hω_hd_s, hdt_ω_int_s⟩ := E.hasDerivAt_mean_sqrt_vorticity_sq_add x hs_in hδ
        obtain ⟨_, _, hω2, hS, _, _, _, _, _, _, _, _, hprod⟩ := E.integrable_observables x s hs_in
        obtain ⟨hlap_r, hadv_r⟩ := E.integrable_reg_vorticity x s hs_in hδ
        obtain ⟨hlapm_r, hdivm_r⟩ := E.homogeneous_reg_vorticity x s hs_in hδ
        have hbound_s := timeDeriv_mean_sqrt_vorticity_sq_add_le E.isClassicalNS hν.le hs_in
          (E.contDiff_u_space s hs_in) (fun ω ↦ (E.contDiff_p_space s hs_in ω).of_le (by decide))
          (E.contDiff_u_joint x s hs_in) hδ hω_hd_s.deriv hdt_ω_int_s
          hS hω2 hprod hlap_r hadv_r hlapm_r hdivm_r (E.homogeneous_fluxes x s hs_in).1
        rw [hω_hd_s.deriv] at hbound_s
        have hcancel : (1 / Real.sqrt 2) * ∫ ω, ‖vecCurl (fun y ↦ E.u y s ω) x‖ ^ 2 ∂μ +
            c * (-2 * ν * ∫ ω, ‖vecCurl (fun y ↦ E.u y s ω) x‖ ^ 2 ∂μ) = 0 := by
          dsimp only [c]; field_simp [(by positivity : Real.sqrt 2 ≠ 0), hν.ne']; ring
        linarith)
  have happrox : ∀ (s : ℝ) (_ : s ∈ I) {δ : ℝ} (_ : 0 < δ),
      (∫ ω, ‖vecCurl (fun y ↦ E.u y s ω) x‖ ∂μ) ≤
        ∫ ω, Real.sqrt (‖vecCurl (fun y ↦ E.u y s ω) x‖ ^ 2 + δ) ∂μ ∧
      (∫ ω, Real.sqrt (‖vecCurl (fun y ↦ E.u y s ω) x‖ ^ 2 + δ) ∂μ) ≤
        (∫ ω, ‖vecCurl (fun y ↦ E.u y s ω) x‖ ∂μ) + Real.sqrt δ := fun s hs {δ} hδ ↦ by
    have hF_int := E.integrable_sqrt_vorticity_sq_add x hs hδ
    have hω_i := (E.integrable_observables x s hs).2.1
    refine ⟨integral_mono hω_i hF_int fun ω ↦ ?_, ?_⟩
    · have h1 := (zero_le_sqrt_sq_add_sub_abs (r := ‖vecCurl (fun y ↦ E.u y s ω) x‖) hδ.le).1
      rw [abs_of_nonneg (norm_nonneg _)] at h1; linarith
    · have hsub_le := integral_mono (hF_int.sub hω_i) (integrable_const (Real.sqrt δ)) fun ω ↦ by
        have h2 := (zero_le_sqrt_sq_add_sub_abs (r := ‖vecCurl (fun y ↦ E.u y s ω) x‖) hδ.le).2
        rwa [abs_of_nonneg (norm_nonneg _)] at h2
      dsimp only [Pi.sub_apply] at hsub_le
      rw [integral_sub hF_int hω_i, integral_const, probReal_univ, one_smul] at hsub_le; linarith
  by_contra hlt; push Not at hlt
  let ε := sharpEntropyFunctional μ ν E.u x t₂ - sharpEntropyFunctional μ ν E.u x t₁
  have hε : 0 < ε := sub_pos.mpr hlt; let δ := (ε / 2) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (half_pos hε)
  have hsqrt_δ : Real.sqrt δ = ε / 2 := Real.sqrt_sq (half_pos hε).le
  have h1 := (happrox t₂ (hI (right_mem_Icc.mpr ht₁₂)) hδ).1
  have h2 := (happrox t₁ (hI (left_mem_Icc.mpr ht₁₂)) hδ).2; have h3 := hreg_anti hδ
  have hε_eq : sharpEntropyFunctional μ ν E.u x t₂ - sharpEntropyFunctional μ ν E.u x t₁ = ε := rfl
  simp only [sharpEntropyFunctional_apply] at hε_eq; linarith

/-- **Theorem 2 — Monotonicity of the enstrophy–energy entropy functional (Eq. `enstropy`,
line 376).** -/
theorem IsotropicFlowEnsemble.entropyFunctional_antitone [IsProbabilityMeasure μ]
    (E : IsotropicFlowEnsemble Ω μ ρ ν I) (hν : 0 < ν) (x : Vec3)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (hI : Set.Icc t₁ t₂ ⊆ I) :
    entropyFunctional μ ν E.u x t₂ ≤ entropyFunctional μ ν E.u x t₁ := by
  have hsharp := E.sharpEntropyFunctional_antitone hν x ht₁₂ hI
  let c := 1 / (2 * Real.sqrt 2 * ν); have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hvel_anti : ∫ ω, ‖E.u x t₂ ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖E.u x t₁ ω‖ ^ 2 ∂μ :=
    antitone_Icc_of_hasDerivAt ht₁₂ (fun s hs ↦ E.hasDerivAt_mean_vel_norm_sq x (hI hs))
      (fun s _ ↦ by nlinarith [show 0 ≤ ∫ ω, ‖vecCurl (fun y ↦ E.u y s ω) x‖ ^ 2 ∂μ from
        integral_nonneg fun _ ↦ sq_nonneg _])
  have hdecomp : ∀ s : ℝ, entropyFunctional μ ν E.u x s =
      sharpEntropyFunctional μ ν E.u x s + c * ∫ ω, ‖E.u x s ω‖ ^ 2 ∂μ := fun s ↦ by
    simp only [entropyFunctional_apply, sharpEntropyFunctional_apply, c]
    field_simp [(by positivity : Real.sqrt 2 ≠ 0), hν.ne']; ring
  rw [hdecomp t₂, hdecomp t₁]; nlinarith

theorem sharpEntropyFunctional_antitone [IsProbabilityMeasure μ]
    (E : IsotropicFlowEnsemble Ω μ ρ ν I) (hν : 0 < ν) (x : Vec3)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (hI : Set.Icc t₁ t₂ ⊆ I) :
    sharpEntropyFunctional μ ν E.u x t₂ ≤ sharpEntropyFunctional μ ν E.u x t₁ :=
  E.sharpEntropyFunctional_antitone hν x ht₁₂ hI

theorem entropyFunctional_antitone [IsProbabilityMeasure μ]
    (E : IsotropicFlowEnsemble Ω μ ρ ν I) (hν : 0 < ν) (x : Vec3)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (hI : Set.Icc t₁ t₂ ⊆ I) :
    entropyFunctional μ ν E.u x t₂ ≤ entropyFunctional μ ν E.u x t₁ :=
  E.entropyFunctional_antitone hν x ht₁₂ hI

end Theorem2

end Papers.arxiv_2101_00375
end
