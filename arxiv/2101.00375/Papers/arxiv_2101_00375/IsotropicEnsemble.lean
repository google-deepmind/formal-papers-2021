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
public import Papers.arxiv_2101_00375.VorticityDynamics

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Ensemble Averaging, Statistical Homogeneity, and Periodic-Box Flow Ensembles

Formalization of the ensemble-averaging framework and periodic-box instantiation from Section 3
(lines 324–364) of Jiawei Li and Zhongmin Qian, *"The vortex dynamics in incompressible viscous
turbulent flows"* (`arXiv:2101.00375v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
* `cubicConvectionFlux`, `strainConvectionFlux`, `pressureStrainFlux`, `viscStrainFlux` —
  spatial divergence fluxes whose ensemble expectations vanish under statistical homogeneity.
* `meanTaylorAdjoint_eq_zero` — vanishing ensemble expectation of the adjoint Taylor operator.
* `IsotropicFlowEnsemble` — statistical homogeneity and expectation regularity bundle for 3D
  incompressible viscous flows.
* `periodicBox`, `periodicBoxMeasure`, `IsPeriodicVec3`, `IsPeriodicScalar`,
  `periodicBox_integral_spatialDiv_eq_zero`, `periodicBox_integral_spatialDiv_shift_eq_zero` —
  spatial `[0, L]^3` box averaging and periodic divergence vanishing via Fubini and FTC.
* `isClassicalNavierStokes3D_spatialShift`, `periodicBoxEnsemble`,
  `exists_nontrivial_isotropicFlowEnsemble` — canonical periodic-box instantiation and
  non-vacuity witness via `viscousSinShearVel3D`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2101_00375

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace MeasureTheory PaperLib.PDE Set
  TauCeti.PDE
open scoped Gradient Laplacian Matrix RealInnerProductSpace Topology

/-! ### Internal vector-calculus and calculus helpers -/

private abbrev proj3 (i : Fin 3) : Vec3 →L[ℝ] ℝ := proj i

private lemma norm_sq_vec3_eq_sum (v : Vec3) : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

private lemma grad_apply_eq_fderiv_single (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  rw [show ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ by
    rw [PiLp.inner_apply, Finset.sum_eq_single i] <;> simp +contextual, inner_gradient_left]

private lemma coord_diffAt {w : Vec3 → Vec3} {x : Vec3} (hw : DifferentiableAt ℝ w x)
    (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ w y i) x := (proj3 i).differentiableAt.comp x hw

/-- Regularity of spatial translates of $C^n$ maps on $\mathbb{R}^3$. -/
lemma contDiff_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : Vec3 → E} (hf : ContDiff ℝ n f) (ω : Vec3) :
    ContDiff ℝ n (fun y ↦ f (y + ω)) := hf.comp (contDiff_id.add contDiff_const)

private lemma continuous_shift {E : Type*} [TopologicalSpace E] {f : Vec3 → E}
    (hf : Continuous f) (x : Vec3) : Continuous (fun ω ↦ f (x + ω)) :=
  hf.comp (continuous_const.add continuous_id)

private lemma contDiff_coord_fderiv {m n : WithTop ℕ∞} {u : Vec3 → Vec3}
    (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n) (i j : Fin 3) :
    ContDiff ℝ m (fun x ↦ fderiv ℝ (fun y ↦ u y i) x (single j 1)) :=
  (((proj3 i).contDiff.comp hu).fderiv_right hmn).clm_apply contDiff_const

private lemma laplacian_eq_sum_fderiv_single {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x) :
    Δ φ x = ∑ j : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) x (single j 1) := by
  simpa using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (basisFun (Fin 3) ℝ)
    ((hφ.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)

private lemma laplacian_vec_coord {F : Vec3 → Vec3} {x : Vec3} (hF : ContDiff ℝ 2 F) (i : Fin 3) :
    Δ F x i = Δ (fun y ↦ F y i) x :=
  ((hF.contDiffAt (x := x)).laplacian_CLM_comp_left (l := proj3 i)).symm

private lemma spatialDiv_grad_eq_laplacian {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x) :
    spatialDiv (∇ φ) x = Δ φ x := by
  rw [spatialDiv_apply, laplacian_eq_sum_fderiv_single hφ]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun y ↦ ∇ φ y i) = fun y ↦ fderiv ℝ φ y (single i 1) from
      funext fun y ↦ grad_apply_eq_fderiv_single φ y i]

private lemma contDiff_spatialConvection {m n : WithTop ℕ∞} {a b : Vec3 → Vec3}
    (ha : ContDiff ℝ m a) (hb : ContDiff ℝ n b) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (spatialConvection a b) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
    ha.inner ℝ (((proj3 i).contDiff.comp hb).gradient_right hmn))

private lemma contDiff_spatialDiv {m n : WithTop ℕ∞} {u : Vec3 → Vec3}
    (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n) : ContDiff ℝ m (spatialDiv u) := by
  rw [show spatialDiv u = fun x ↦ ∑ i : Fin 3, fderiv ℝ (fun y ↦ u y i) x (single i 1) from
    funext fun x ↦ spatialDiv_apply u x]
  exact ContDiff.sum fun i _ ↦ contDiff_coord_fderiv hu hmn i i

/-- Regularity of `strainNormSq u` for $C^3$ velocity fields. -/
lemma contDiff_strainNormSq {u : Vec3 → Vec3} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 2 (strainNormSq u) := by
  rw [show strainNormSq u = fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, ((1 / 2 : ℝ) *
      (fderiv ℝ (fun y ↦ u y i) x (single j 1) + fderiv ℝ (fun y ↦ u y j) x (single i 1))) ^ 2 from
    funext fun x ↦ by simp only [strainNormSq_def, strainMatrix_apply, velGradMatrix_apply]]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (contDiff_const.mul
    ((contDiff_coord_fderiv hu (by decide) i j).add
      (contDiff_coord_fderiv hu (by decide) j i))).pow 2

private def gradCoordVec (u : Vec3 → Vec3) (k : Fin 3) (z : Vec3) : Vec3 :=
  WithLp.toLp 2 fun m ↦ fderiv ℝ (fun w ↦ u w m) z (single k 1)

private lemma contDiff_gradCoordVec {m n : WithTop ℕ∞} {u : Vec3 → Vec3}
    (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n) (k : Fin 3) : ContDiff ℝ m (gradCoordVec u k) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun r ↦ contDiff_coord_fderiv hu hmn r k)

private lemma contDiff_covDerivConvectionTrace {u : Vec3 → Vec3} (hu : ContDiff ℝ 4 u) :
    ContDiff ℝ 1 (covDerivConvectionTrace u) := by
  rw [show covDerivConvectionTrace u = fun x ↦ WithLp.toLp 2 fun i ↦ ∑ k : Fin 3,
      fderiv ℝ (fun y ↦ spatialConvection u (gradCoordVec u k) y i) x (single k 1) from
    funext fun x ↦ covDerivConvectionTrace_def u x]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ContDiff.sum fun k _ ↦ ?_)
  exact contDiff_coord_fderiv (contDiff_spatialConvection (hu.of_le (by decide))
    (contDiff_gradCoordVec hu (by decide : (3 : WithTop ℕ∞) + 1 ≤ 4) k)
    (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)) (by decide) i k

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

/-! ### 1. Ensemble averaging, `IsotropicFlowEnsemble`, and periodic boxes `[0, L]^3` -/

section EnsembleAveraging

/-- Cubic convective divergence flux $(u \cdot \nabla)((u \cdot \nabla)u) - \frac{3}{2}(\nabla \cdot
((u \cdot \nabla)u))u$. -/
abbrev cubicConvectionFlux (u : Vec3 → Vec3) (y : Vec3) : Vec3 :=
  spatialConvection u (spatialConvection u u) y -
    (3 / 2 : ℝ) • (spatialDiv (spatialConvection u u) y • u y)

/-- Strain-convection divergence flux $2(u \cdot \nabla)((u \cdot \nabla)u) - 3(\nabla \cdot
((u \cdot \nabla)u))u$. -/
abbrev strainConvectionFlux (u : Vec3 → Vec3) (y : Vec3) : Vec3 :=
  (2 : ℝ) • spatialConvection u (spatialConvection u u) y -
    (3 : ℝ) • (spatialDiv (spatialConvection u u) y • u y)

/-- Pressure-strain divergence flux $(u \cdot \nabla)\nabla p - (\Delta p)u$. -/
abbrev pressureStrainFlux (u : Vec3 → Vec3) (p : Vec3 → ℝ) (y : Vec3) : Vec3 :=
  spatialConvection u (∇ p) y - Δ p y • u y

/-- Viscous strain-vorticity divergence flux $\sum_k \partial_{x_k}((u \cdot \nabla)\partial_{x_k}u)
- (u \cdot \nabla)\Delta u$. -/
abbrev viscStrainFlux (u : Vec3 → Vec3) (y : Vec3) : Vec3 :=
  covDerivConvectionTrace u y - spatialConvection u (Δ u) y

/-- **Zero ensemble expectation of the adjoint Taylor diffusion operator (line 341).** -/
theorem meanTaylorAdjoint_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : ℝ} {u : Vec3 → Ω → Vec3} {f : Vec3 → Ω → ℝ} {x : Vec3}
    (hu_diff : ∀ ω, DifferentiableAt ℝ (fun y ↦ u y ω) x)
    (hf_diff : ∀ ω, DifferentiableAt ℝ (fun y ↦ f y ω) x)
    (hdiv : ∀ ω, spatialDiv (fun y ↦ u y ω) x = 0)
    (hlap_int : Integrable (fun ω ↦ Δ (fun y ↦ f y ω) x) μ)
    (hadv_int : Integrable (fun ω ↦ ⟪u x ω, ∇ (fun y ↦ f y ω) x⟫_ℝ) μ)
    (hlap_mean : ∫ ω, Δ (fun y ↦ f y ω) x ∂μ = 0)
    (hdiv_fu_mean : ∫ ω, spatialDiv (fun y ↦ f y ω • u y ω) x ∂μ = 0) :
    ∫ ω, taylorAdjoint ν (fun y ↦ u y ω) (fun y ↦ f y ω) x ∂μ = 0 := by
  have hpt : ∀ ω, taylorAdjoint ν (fun y ↦ u y ω) (fun y ↦ f y ω) x =
      ν * Δ (fun y ↦ f y ω) x - spatialDiv (fun y ↦ f y ω • u y ω) x :=
    fun ω ↦ taylorAdjoint_eq_laplacian_sub_spatialDiv (hu_diff ω) (hf_diff ω) (hdiv ω)
  have hdiv_int : Integrable (fun ω ↦ spatialDiv (fun y ↦ f y ω • u y ω) x) μ := by
    have hdiv_eq : ∀ ω, spatialDiv (fun y ↦ f y ω • u y ω) x = ⟪u x ω, ∇ (fun y ↦ f y ω) x⟫_ℝ :=
      fun ω ↦ by have h1 := hpt ω; rw [taylorAdjoint_def] at h1; linarith
    simpa only [hdiv_eq] using hadv_int
  simp_rw [hpt, integral_sub (hlap_int.const_mul ν) hdiv_int, integral_const_mul,
    hlap_mean, hdiv_fu_mean]; ring

/-- An ensemble of classical 3D incompressible viscous flows `(u, p)` on `(Ω, μ)` over an open
time interval `I ⊆ ℝ` satisfying statistical homogeneity / isotropy and expectation regularity. -/
@[ext]
structure IsotropicFlowEnsemble (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ ν : ℝ) (I : Set ℝ) where
  /-- Random velocity field $\bm{u}(\bm{x}, t, \omega) \in \mathbb{R}^3$. -/
  u : Vec3 → ℝ → Ω → Vec3
  /-- Random scalar pressure field $p(\bm{x}, t, \omega) \in \mathbb{R}$. -/
  p : Vec3 → ℝ → Ω → ℝ
  /-- Openness of the time interval $I \subseteq \mathbb{R}$. -/
  isOpen_I : IsOpen I
  /-- Each sample path $(u(\cdot, \cdot, \omega), p(\cdot, \cdot, \omega))$ is a classical 3D
  incompressible Navier–Stokes solution with density $\rho$ and viscosity $\nu$ on $I$. -/
  isClassicalNS : ∀ ω, IsClassicalNavierStokes3D ρ ν I (fun y t ↦ u y t ω) (fun y t ↦ p y t ω)
  /-- Spatial $C^3$ regularity of the velocity field on every time slice $t \in I$. -/
  contDiff_u_space : ∀ (t : ℝ) (_ : t ∈ I) (ω : Ω), ContDiff ℝ 3 (fun y ↦ u y t ω)
  /-- Spatial $C^3$ regularity of the pressure field on every time slice $t \in I$. -/
  contDiff_p_space : ∀ (t : ℝ) (_ : t ∈ I) (ω : Ω), ContDiff ℝ 3 (fun y ↦ p y t ω)
  /-- Joint space-time $C^2$ regularity of the velocity field at every $(x, t) \in \mathbb{R}^3
  \times I$. -/
  contDiff_u_joint : ∀ (x : Vec3) (t : ℝ) (_ : t ∈ I) (ω : Ω),
    ContDiffAt ℝ 2 (Function.uncurry fun y s ↦ u y s ω) (x, t)
  /-- Vanishing ensemble expectations of the spatial divergence fluxes arising in the energy,
  enstrophy, and strain evolution identities. -/
  homogeneous_fluxes : ∀ (x : Vec3) (t : ℝ) (_ : t ∈ I),
    (∫ ω, spatialDiv (spatialConvection (fun y ↦ u y t ω) (fun y ↦ u y t ω)) x ∂μ = 0) ∧
    (∫ ω, spatialDiv (cubicConvectionFlux (fun z ↦ u z t ω)) x ∂μ = 0) ∧
    (∫ ω, spatialDiv (viscStrainFlux (fun z ↦ u z t ω)) x ∂μ = 0) ∧
    (∫ ω, spatialDiv (fun y ↦ crossProduct3D (u y t ω) (vecCurl (fun z ↦ u z t ω) y)) x ∂μ = 0) ∧
    (∫ ω, Δ (fun y ↦ ‖u y t ω‖ ^ 2) x ∂μ = 0) ∧
    (∫ ω, spatialDiv (fun y ↦ p y t ω • u y t ω) x ∂μ = 0) ∧
    (∫ ω, spatialDiv (fun y ↦ ‖u y t ω‖ ^ 2 • u y t ω) x ∂μ = 0)
  /-- Vanishing ensemble expectations of the Laplacian and advective divergence fluxes for the
  regularized vorticity norm $\sqrt{\|\omega\|^2 + \delta}$ ($\delta > 0$). -/
  homogeneous_reg_vorticity : ∀ (x : Vec3) (t : ℝ) (_ : t ∈ I) {δ : ℝ} (_ : 0 < δ),
    (∫ ω, Δ (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ)) x ∂μ = 0) ∧
    (∫ ω, spatialDiv (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ) • u y t ω) x ∂μ = 0)
  /-- Bochner integrability of the pointwise kinetic energy, vorticity, strain, stretching, and
  divergence observables across the ensemble. -/
  integrable_observables : ∀ (x : Vec3) (t : ℝ) (_ : t ∈ I),
    Integrable (fun ω ↦ ‖u x t ω‖ ^ 2) μ ∧ Integrable (fun ω ↦ ‖vecCurl (fun y ↦ u y t ω) x‖) μ ∧
    Integrable (fun ω ↦ ‖vecCurl (fun y ↦ u y t ω) x‖ ^ 2) μ ∧
    Integrable (fun ω ↦ strainNormSq (fun y ↦ u y t ω) x) μ ∧
    Integrable (fun ω ↦ (strainMatrix (fun y ↦ u y t ω) x ^ 3).trace) μ ∧
    Integrable (fun ω ↦ vortexStretching (fun y ↦ u y t ω) x) μ ∧
    Integrable (fun ω ↦ strainGradNormSq (fun y ↦ u y t ω) x) μ ∧
    Integrable (fun ω ↦ vecFieldGradNormSq (vecCurl (fun y ↦ u y t ω)) x) μ ∧
    Integrable (fun ω ↦
      spatialDiv (fun y ↦ crossProduct3D (u y t ω) (vecCurl (fun z ↦ u z t ω) y)) x) μ ∧
    Integrable (fun ω ↦ Δ (fun y ↦ ‖u y t ω‖ ^ 2) x) μ ∧
    Integrable (fun ω ↦ ⟪u x t ω, ∇ (fun y ↦ ‖u y t ω‖ ^ 2) x⟫_ℝ) μ ∧
    Integrable (fun ω ↦ spatialDiv (fun y ↦ p y t ω • u y t ω) x) μ ∧
    Integrable (fun ω ↦
      Real.sqrt (strainNormSq (fun y ↦ u y t ω) x) * ‖vecCurl (fun y ↦ u y t ω) x‖) μ
  /-- Bochner integrability of the Laplacian and advective derivative of
  $\sqrt{\|\omega\|^2 + \delta}$ ($\delta > 0$). -/
  integrable_reg_vorticity : ∀ (x : Vec3) (t : ℝ) (_ : t ∈ I) {δ : ℝ} (_ : 0 < δ),
    Integrable (fun ω ↦ Δ (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ)) x) μ ∧
    Integrable (fun ω ↦
      ⟪u x t ω, ∇ (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u z t ω) y‖ ^ 2 + δ)) x⟫_ℝ) μ
  /-- Dominated-convergence measurability and local integrability bounds justifying
  differentiation under the expectation for $\|u(x, t)\|^2$. -/
  regular_timeDeriv_vel_sq : ∀ (x : Vec3) (t : ℝ) (_ : t ∈ I),
    AEStronglyMeasurable (fun ω ↦ ‖u x t ω‖ ^ 2) μ ∧
    AEStronglyMeasurable (fun ω ↦ deriv (fun s ↦ ‖u x s ω‖ ^ 2) t) μ ∧
    ∃ s ∈ 𝓝 t, ∃ bound : Ω → ℝ, Integrable bound μ ∧
      ∀ᵐ ω ∂μ, ∀ r ∈ s, ‖deriv (fun τ ↦ ‖u x τ ω‖ ^ 2) r‖ ≤ bound ω
  /-- Dominated-convergence measurability and local integrability bounds justifying
  differentiation under the expectation for $\omega(x, t)$. -/
  regular_timeDeriv_vorticity : ∀ (x : Vec3) (t : ℝ) (_ : t ∈ I),
    AEStronglyMeasurable (fun ω ↦ vecCurl (fun y ↦ u y t ω) x) μ ∧
    AEStronglyMeasurable (fun ω ↦ deriv (fun s ↦ vecCurl (fun y ↦ u y s ω) x) t) μ ∧
    ∃ s ∈ 𝓝 t, ∃ bound : Ω → ℝ, Integrable bound μ ∧
      ∀ᵐ ω ∂μ, ∀ r ∈ s, ‖deriv (fun τ ↦ vecCurl (fun y ↦ u y τ ω) x) r‖ ≤ bound ω

/-- Three-dimensional periodic box $[0, L]^3 \subset \mathbb{R}^3$ (`Vec3`). -/
def periodicBox (L : ℝ) : Set Vec3 :=
  {x : Vec3 | (x 0, x 1, x 2) ∈ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L}
lemma periodicBox_def (L : ℝ) : periodicBox L =
    {x : Vec3 | (x 0, x 1, x 2) ∈
      Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L} := rfl
@[simp, grind =] lemma mem_periodicBox_iff {L : ℝ} {x : Vec3} : x ∈ periodicBox L ↔
    x 0 ∈ Set.Icc (0 : ℝ) L ∧ x 1 ∈ Set.Icc (0 : ℝ) L ∧ x 2 ∈ Set.Icc (0 : ℝ) L := Iff.rfl

/-- Normalized Lebesgue probability measure $\frac{1}{L^3}\,\mathrm{Leb}|_{[0, L]^3}$. -/
def periodicBoxMeasure (L : ℝ) : Measure Vec3 :=
  (ENNReal.ofReal (L ^ 3))⁻¹ • volume.restrict (periodicBox L)
lemma periodicBoxMeasure_def (L : ℝ) :
    periodicBoxMeasure L = (ENNReal.ofReal (L ^ 3))⁻¹ • volume.restrict (periodicBox L) := rfl

/-- Spatial $L$-periodicity of a vector field $Z : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def IsPeriodicVec3 (L : ℝ) (Z : Vec3 → Vec3) : Prop :=
  ∀ (y : Vec3) (i : Fin 3), Z (y + L • single i 1) = Z y
lemma IsPeriodicVec3_def (L : ℝ) (Z : Vec3 → Vec3) :
    IsPeriodicVec3 L Z ↔ ∀ (y : Vec3) (i : Fin 3), Z (y + L • single i 1) = Z y := Iff.rfl

private def boxPi (L : ℝ) : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) L

private lemma preimage_ofLp_boxPi (L : ℝ) :
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' boxPi L = periodicBox L := by
  ext x; simp only [Set.mem_preimage, boxPi, Set.mem_pi, Set.mem_univ, forall_true_left,
    MeasurableEquiv.toLp_symm_apply, mem_periodicBox_iff, Fin.forall_fin_succ, Fin.isValue,
    IsEmpty.forall_iff, and_true]; rfl

theorem measurableSet_periodicBox (L : ℝ) : MeasurableSet (periodicBox L) :=
  (preimage_ofLp_boxPi L) ▸ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

theorem isCompact_periodicBox (L : ℝ) : IsCompact (periodicBox L) := by
  have hmap : periodicBox L = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) '' boxPi L := by
    ext x; simp only [Set.mem_image, boxPi, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_periodicBox_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true,
      MeasurableEquiv.toLp_apply]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, by ext i; rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [hmap]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ)

theorem volume_periodicBox {L : ℝ} (hL : 0 ≤ L) :
    volume (periodicBox L) = ENNReal.ofReal (L ^ 3) := by
  rw [← preimage_ofLp_boxPi L, boxPi,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) (boxPi L) = _
  rw [boxPi, Measure.pi_pi, Finset.prod_const, Finset.card_fin, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_pow hL]

theorem isProbabilityMeasure_periodicBoxMeasure {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (periodicBoxMeasure L) where
  measure_univ := by
    rw [periodicBoxMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      volume_periodicBox hL.le,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]

theorem integrable_of_continuous_periodicBoxMeasure {L : ℝ} (hL : 0 < L)
    {g : Vec3 → ℝ} (hg : Continuous g) : Integrable g (periodicBoxMeasure L) :=
  Integrable.smul_measure (hg.continuousOn.integrableOn_compact (isCompact_periodicBox L))
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')

private lemma ae_mem_periodicBox {L : ℝ} : ∀ᵐ ω ∂periodicBoxMeasure L, ω ∈ periodicBox L := by
  rw [ae_iff, periodicBoxMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_periodicBox L),
    show {a | a ∉ periodicBox L} ∩ periodicBox L = ∅ by ext x; simp, measure_empty, mul_zero]

/-- **Vanishing box-averaged spatial divergence on `[0, L]^3` via `intervalIntegral`.** -/
theorem periodicBox_integral_spatialDiv_eq_zero {L : ℝ} (hL : 0 < L) {Z : Vec3 → Vec3}
    (hZ_cd : ContDiff ℝ 1 Z) (hZ_per : IsPeriodicVec3 L Z) :
    ∫ ω, spatialDiv Z ω ∂periodicBoxMeasure L = 0 := by
  have hZ_diff := hZ_cd.differentiable one_ne_zero
  rw [periodicBoxMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (by positivity), ← preimage_ofLp_boxPi L,
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 3)).symm.setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
      (spatialDiv Z) ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' boxPi L)]
  change (L ^ 3)⁻¹ • ∫ y in boxPi L, spatialDiv Z (WithLp.toLp 2 y) = 0; simp_rw [spatialDiv_apply]
  let dZ (i : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
    fderiv ℝ (fun z ↦ Z z i) (WithLp.toLp 2 y) (single i 1)
  have hcont_i : ∀ i : Fin 3, Continuous (dZ i) := fun i ↦
    (contDiff_coord_fderiv (m := 0) hZ_cd (by decide) i i).continuous.comp
      (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ)
  have hint_pi : ∀ i : Fin 3, IntegrableOn (dZ i) (boxPi L) volume := fun i ↦
    (hcont_i i).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  suffices hterm : ∀ i : Fin 3, ∫ y in boxPi L, dZ i y = 0 by
    simp_rw [Fin.sum_univ_three]
    rw [integral_add (f := fun y ↦ dZ 0 y + dZ 1 y) ((hint_pi 0).add (hint_pi 1)) (hint_pi 2),
      integral_add (hint_pi 0) (hint_pi 1), hterm 0, hterm 1, hterm 2]; ring
  intro i; let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i
  let S2 := Set.Icc (0 : ℝ) L ×ˢ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) L)
  let F : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ dZ i (e.symm p)
  have he_symm_cont : Continuous e.symm := continuous_pi fun k ↦ Fin.succAboveCases i
    (by simpa [e] using continuous_fst)
    (fun j ↦ by simpa [e, Function.comp_def] using (continuous_apply j).comp continuous_snd) k
  have hint_prod : IntegrableOn F S2 (volume.prod (Measure.pi fun _ : Fin 2 ↦ volume)) :=
    ((hcont_i i).comp he_symm_cont).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  rw [show boxPi L = e ⁻¹' S2 by
      ext y; simp only [boxPi, S2, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_preimage,
        Set.mem_prod, e, MeasurableEquiv.piFinSuccAbove_apply]
      exact ⟨fun hy ↦ ⟨hy i, fun j ↦ hy (i.succAbove j)⟩,
        fun ⟨hy0, hyr⟩ k ↦ Fin.succAboveCases i hy0 hyr k⟩,
    show ∫ y in e ⁻¹' S2, dZ i y = ∫ p in S2, F p by
      convert (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).setIntegral_preimage_emb
        e.measurableEmbedding F S2 using 2; ext x; simp [F, e],
    show (∫ p in S2, F p) = ∫ p in S2, F p ∂volume.prod (Measure.pi fun _ : Fin 2 ↦ volume)
      from rfl, MeasureTheory.setIntegral_prod F hint_prod,
    MeasureTheory.integral_integral_swap (by rw [Measure.prod_restrict]; exact hint_prod)]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
  suffices hinner : ∀ y : Fin 2 → ℝ, ∫ s in (0 : ℝ)..L, F (s, y) = 0 by simp [hinner]
  intro y; let γ : ℝ → Vec3 := fun s ↦ WithLp.toLp 2 (Fin.insertNth i s y)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (single i 1) s := fun s ↦ by
    have hlin : (fun r : ℝ ↦ Fin.insertNth i r y) =
        fun r : ℝ ↦ Fin.insertNth i 0 y + r • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) :=
      funext fun r ↦ by ext k; refine Fin.succAboveCases i ?_ ?_ k <;> simp [Fin.succAbove_ne]
    have hd := ((hasDerivAt_id s).smul_const (Pi.single i (1 : ℝ) : Fin 3 → ℝ)).const_add
      (Fin.insertNth i 0 y); simp only [id_eq, one_smul, ← hlin] at hd
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.hasFDerivAt.comp_hasDerivAt s hd
  have hg_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ Z (γ r) i) (F (s, y)) s :=
    fun s ↦ (coord_diffAt (hZ_diff (γ s)) i).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have hγ_L : γ L = γ 0 + L • single i 1 := by
    ext k; refine Fin.succAboveCases i (by simp [γ]) (fun j ↦ by simp [γ, Fin.succAbove_ne]) k
  have hF_cont : Continuous fun s : ℝ ↦ F (s, y) :=
    ((hcont_i i).comp he_symm_cont).comp (continuous_id.prodMk continuous_const)
  have hF_int : IntervalIntegrable (deriv fun r ↦ Z (γ r) i) volume 0 L :=
    (show (fun s ↦ F (s, y)) = deriv (fun r ↦ Z (γ r) i) from
      funext fun s ↦ (hg_deriv s).deriv.symm) ▸ hF_cont.intervalIntegrable 0 L
  rw [show (fun s ↦ F (s, y)) = deriv (fun r ↦ Z (γ r) i) from
      funext fun s ↦ (hg_deriv s).deriv.symm,
    intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ (hg_deriv s).differentiableAt) hF_int,
    hγ_L, hZ_per (γ 0) i, sub_self]

/-- Shifted periodic-box divergence vanishing on `[0, L]^3`. -/
theorem periodicBox_integral_spatialDiv_shift_eq_zero {L : ℝ} (hL : 0 < L) {Z : Vec3 → Vec3}
    (hZ_cd : ContDiff ℝ 1 Z) (hZ_per : IsPeriodicVec3 L Z) (x : Vec3) :
    ∫ ω, spatialDiv (fun y ↦ Z (x + y)) ω ∂periodicBoxMeasure L = 0 :=
  periodicBox_integral_spatialDiv_eq_zero hL (hZ_cd.comp (contDiff_const.add contDiff_id))
    fun y i ↦ by
      rw [show x + (y + L • single i 1) = (x + y) + L • single i 1 by abel]; exact hZ_per _ i

/-- Coordinate-wise $L$-periodicity for scalar fields on $\mathbb{R}^3$. -/
abbrev IsPeriodicScalar (L : ℝ) (φ : Vec3 → ℝ) : Prop :=
  ∀ (y : Vec3) (i : Fin 3), φ (y + L • single i 1) = φ y

private lemma fderiv_shift_single {φ : Vec3 → ℝ} (hφ : Differentiable ℝ φ)
    (x ω : Vec3) (j : Fin 3) :
    fderiv ℝ (fun y ↦ φ (y + ω)) x (single j 1) = fderiv ℝ φ (x + ω) (single j 1) := by
  have hhd := ((hφ (x + ω)).hasFDerivAt).comp x ((hasFDerivAt_id x).add_const ω)
  simp only [Function.comp_def, id_eq] at hhd; rw [hhd.fderiv]; simp

private lemma spatialDiv_shift_eval (Z : Vec3 → Vec3) (hZ : Differentiable ℝ Z) (x ω : Vec3) :
    spatialDiv (fun y ↦ Z (y + ω)) x = spatialDiv Z (x + ω) := by
  rw [spatialDiv_apply, spatialDiv_apply]
  exact Finset.sum_congr rfl fun i _ ↦ fderiv_shift_single (fun z ↦ coord_diffAt (hZ z) i) x ω i

private lemma spatialConvection_shift {a b : Vec3 → Vec3} (hb : Differentiable ℝ b) (ω y : Vec3) :
    spatialConvection (fun z ↦ a (z + ω)) (fun z ↦ b (z + ω)) y =
      spatialConvection a b (y + ω) := by
  ext i; rw [spatialConvection_apply, spatialConvection_apply, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single,
    fderiv_shift_single (fun z ↦ coord_diffAt (hb z) i), mul_comm]

private lemma grad_shift {φ : Vec3 → ℝ} (hφ : Differentiable ℝ φ) (x ω : Vec3) :
    ∇ (fun y ↦ φ (y + ω)) x = ∇ φ (x + ω) := by
  ext i; rw [grad_apply_eq_fderiv_single, grad_apply_eq_fderiv_single, fderiv_shift_single hφ]

private lemma laplacian_shift {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x ω : Vec3) :
    Δ (fun y ↦ φ (y + ω)) x = Δ φ (x + ω) := by
  rw [← spatialDiv_grad_eq_laplacian (contDiff_shift hφ ω).contDiffAt,
    ← spatialDiv_grad_eq_laplacian hφ.contDiffAt,
    show ∇ (fun y ↦ φ (y + ω)) = fun y ↦ ∇ φ (y + ω) from
      funext fun y ↦ grad_shift (hφ.differentiable (by norm_num)) y ω,
    spatialDiv_shift_eval (∇ φ) ((hφ.gradient_right (by decide)).differentiable one_ne_zero) x ω]

private lemma fderiv_periodic_single {L : ℝ} {i : Fin 3} {φ : Vec3 → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ_per : ∀ z : Vec3, φ (z + L • single i 1) = φ z)
    (y : Vec3) (j : Fin 3) :
    fderiv ℝ φ (y + L • single i 1) (single j 1) = fderiv ℝ φ y (single j 1) := by
  rw [← fderiv_shift_single hφ_diff y (L • single i 1) j,
    show (fun z ↦ φ (z + L • single i 1)) = φ from funext hφ_per]

private lemma fderiv_periodic_vec {L : ℝ} {Z : Vec3 → Vec3}
    (hZ_diff : Differentiable ℝ Z) (hZ_per : IsPeriodicVec3 L Z) (y : Vec3) (i k j : Fin 3) :
    fderiv ℝ (fun z ↦ Z z k) (y + L • single i 1) (single j 1) =
      fderiv ℝ (fun z ↦ Z z k) y (single j 1) :=
  fderiv_periodic_single (fun z ↦ coord_diffAt (hZ_diff z) k)
    (fun z ↦ congr_arg (fun v : Vec3 ↦ v k) (hZ_per z i)) y j

/-- Periodicity of `vecCurl` for periodic $C^1$ vector fields. -/
lemma isPeriodicVec3_vecCurl {L : ℝ} {u : Vec3 → Vec3}
    (hu_cd : ContDiff ℝ 1 u) (hu_per : IsPeriodicVec3 L u) :
    IsPeriodicVec3 L (vecCurl u) := fun y i ↦ by
  have hd := fderiv_periodic_vec (hu_cd.differentiable one_ne_zero) hu_per y i
  ext m; rw [vecCurl_apply, vecCurl_apply, hd _ _, hd _ _]

/-- Periodicity of `spatialConvection` for periodic vector fields. -/
lemma isPeriodicVec3_spatialConvection {L : ℝ} {a b : Vec3 → Vec3}
    (ha_per : IsPeriodicVec3 L a) (hb_cd : ContDiff ℝ 1 b) (hb_per : IsPeriodicVec3 L b) :
    IsPeriodicVec3 L (spatialConvection a b) := fun y i ↦ by
  ext m; rw [spatialConvection_apply, spatialConvection_apply, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, ha_per y i,
    fderiv_periodic_vec (hb_cd.differentiable one_ne_zero) hb_per y i]

/-- Periodicity of `strainNormSq` for periodic $C^1$ velocity fields. -/
lemma isPeriodicScalar_strainNormSq {L : ℝ} {u : Vec3 → Vec3}
    (hu_cd : ContDiff ℝ 1 u) (hu_per : IsPeriodicVec3 L u) :
    IsPeriodicScalar L (strainNormSq u) := fun y i ↦ by
  simp only [strainNormSq_def, strainMatrix_apply, velGradMatrix_apply,
    fderiv_periodic_vec (hu_cd.differentiable one_ne_zero) hu_per y i]

private lemma isPeriodicVec3_covDerivConvectionTrace {L : ℝ} {u : Vec3 → Vec3}
    (hu_cd : ContDiff ℝ 3 u) (hu_per : IsPeriodicVec3 L u) :
    IsPeriodicVec3 L (covDerivConvectionTrace u) := fun y i ↦ by
  ext m; rw [covDerivConvectionTrace_apply, covDerivConvectionTrace_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd_k := contDiff_gradCoordVec hu_cd (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3) k
  exact fderiv_periodic_vec ((contDiff_spatialConvection (hu_cd.of_le (by decide)) hd_k
    (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero)
    (isPeriodicVec3_spatialConvection hu_per (hd_k.of_le (by decide)) fun w j ↦ by
      ext r; exact fderiv_periodic_vec (hu_cd.differentiable (by norm_num)) hu_per w j r k) y i m k

/-- Regularity of $\|v\|^2$ for $C^n$ vector fields on $\mathbb{R}^3$. -/
lemma contDiff_normSq_vec3 {n : WithTop ℕ∞} {v : Vec3 → Vec3} (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun y ↦ ‖v y‖ ^ 2) := by
  rw [show (fun y ↦ ‖v y‖ ^ 2) = fun y ↦ ∑ i : Fin 3, (v y i) ^ 2 from
    funext fun y ↦ norm_sq_vec3_eq_sum (v y)]
  exact ContDiff.sum fun i _ ↦ ((proj3 i).contDiff.comp hv).pow 2

/-- Regularity of the $(i, j)$ entry of `strainMatrix u`. -/
lemma contDiff_strainMatrix_entry {u : Vec3 → Vec3} {m n : WithTop ℕ∞}
    (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n) (i j : Fin 3) :
    ContDiff ℝ m (fun y ↦ strainMatrix u y i j) := by
  rw [show (fun y ↦ strainMatrix u y i j) = fun y ↦ (1 / 2 : ℝ) *
      (fderiv ℝ (fun z ↦ u z i) y (single j 1) + fderiv ℝ (fun z ↦ u z j) y (single i 1)) from
    funext fun y ↦ strainMatrix_apply u y i j]
  exact contDiff_const.mul
    ((contDiff_coord_fderiv hu hmn i j).add (contDiff_coord_fderiv hu hmn j i))

/-- Continuity of $\mathrm{tr}(S(u)^3)$ for $C^2$ velocity fields. -/
lemma contDiff_trace_strain_cube {u : Vec3 → Vec3} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 0 (fun y ↦ (strainMatrix u y ^ 3).trace) := by
  rw [show (fun y ↦ (strainMatrix u y ^ 3).trace) = fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      strainMatrix u y i j * strainMatrix u y j k * strainMatrix u y k i from funext fun y ↦ by
    rw [pow_three, ← sq, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  have hs := contDiff_strainMatrix_entry hu (by decide : (0 : WithTop ℕ∞) + 1 ≤ 2)
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
    ((hs i j).mul (hs j k)).mul (hs k i)

/-- Continuity of $|\nabla S(u)|^2$ for $C^3$ velocity fields. -/
lemma contDiff_strainGradNormSq {u : Vec3 → Vec3} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 0 (strainGradNormSq u) := by
  rw [show strainGradNormSq u = fun y ↦ ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      (fderiv ℝ (fun w ↦ strainMatrix u w i j) y (single k 1)) ^ 2 from
    funext fun y ↦ strainGradNormSq_def _ y]
  exact ContDiff.sum fun k _ ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (((contDiff_strainMatrix_entry hu (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3) i j).fderiv_right
      (m := 0) (by decide)).clm_apply contDiff_const).pow 2

/-- Continuity of $|\nabla(\nabla \times u)|^2$ for $C^3$ velocity fields. -/
lemma contDiff_vecCurlGradNormSq {u : Vec3 → Vec3} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 0 (vecFieldGradNormSq (vecCurl u)) := by
  rw [show vecFieldGradNormSq (vecCurl u) = fun y ↦ ∑ k : Fin 3, ∑ i : Fin 3,
      (fderiv ℝ (fun w ↦ vecCurl u w i) y (single k 1)) ^ 2 from
    funext fun y ↦ vecFieldGradNormSq_def _ y]
  exact ContDiff.sum fun k _ ↦ ContDiff.sum fun i _ ↦ (contDiff_coord_fderiv
    (hu.vecCurl (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)) (by decide) i k).pow 2

/-- Box-averaged divergence of a shifted $L$-periodic $C^1$ vector field vanishes. -/
lemma periodicBox_div_shift_zero {L : ℝ} (hL : 0 < L) {Z : Vec3 → Vec3}
    (hZ_cd : ContDiff ℝ 1 Z) (hZ_per : IsPeriodicVec3 L Z) (x : Vec3) :
    ∫ ω, spatialDiv (fun y ↦ Z (y + ω)) x ∂periodicBoxMeasure L = 0 := by
  have hd := hZ_cd.differentiable one_ne_zero
  simp_rw [fun ω ↦ show spatialDiv (fun y ↦ Z (y + ω)) x = spatialDiv (fun y ↦ Z (x + y)) ω by
    rw [spatialDiv_shift_eval Z hd x ω,
      show (fun y ↦ Z (x + y)) = fun y ↦ Z (y + x) from funext fun y ↦ by rw [add_comm],
      spatialDiv_shift_eval Z hd ω x, add_comm]]
  exact periodicBox_integral_spatialDiv_shift_eq_zero hL hZ_cd hZ_per x

/-- Box-averaged Laplacian and scalar-velocity flux divergence vanish for periodic fields. -/
lemma periodicBox_scalar_flux_zero {L : ℝ} (hL : 0 < L) {φ : Vec3 → ℝ}
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_per : IsPeriodicScalar L φ)
    {u : Vec3 → Vec3} (hu_cd : ContDiff ℝ 1 u) (hu_per : IsPeriodicVec3 L u) (x : Vec3) :
    (∫ ω, Δ (fun y ↦ φ (y + ω)) x ∂periodicBoxMeasure L = 0) ∧
    (∫ ω, spatialDiv (fun y ↦ φ (y + ω) • u (y + ω)) x ∂periodicBoxMeasure L = 0) := by
  refine ⟨?_, periodicBox_div_shift_zero hL ((hφ_cd.of_le (by decide)).smul hu_cd)
    (fun y i ↦ by
      change φ (y + L • single i 1) • u (y + L • single i 1) = φ y • u y
      rw [hφ_per y i, hu_per y i]) x⟩
  have hgd := (hφ_cd.gradient_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
    one_ne_zero
  simp_rw [fun ω ↦ show Δ (fun y ↦ φ (y + ω)) x = spatialDiv (fun y ↦ ∇ φ (y + ω)) x by
    rw [laplacian_shift hφ_cd x ω, ← spatialDiv_grad_eq_laplacian hφ_cd.contDiffAt,
      spatialDiv_shift_eval (∇ φ) hgd x ω]]
  exact periodicBox_div_shift_zero hL (hφ_cd.gradient_right (by decide)) (fun y i ↦ by
    ext m; rw [grad_apply_eq_fderiv_single, grad_apply_eq_fderiv_single]
    exact fderiv_periodic_single (hφ_cd.differentiable (by norm_num)) (fun z ↦ hφ_per z i) y m) x

/-- Box integrability of shifted continuous scalar observables. -/
lemma periodicBox_int_shift {L : ℝ} (hL : 0 < L) {φ : Vec3 → ℝ}
    (hφ : Continuous φ) (x : Vec3) : Integrable (fun ω ↦ φ (x + ω)) (periodicBoxMeasure L) :=
  integrable_of_continuous_periodicBoxMeasure hL (continuous_shift hφ x)

/-- Box integrability of the divergence of a shifted $C^1$ vector field. -/
lemma periodicBox_int_div_shift {L : ℝ} (hL : 0 < L) {Z : Vec3 → Vec3}
    (hZ_cd : ContDiff ℝ 1 Z) (x : Vec3) :
    Integrable (fun ω ↦ spatialDiv (fun y ↦ Z (y + ω)) x) (periodicBoxMeasure L) := by
  simp_rw [spatialDiv_shift_eval Z (hZ_cd.differentiable one_ne_zero) x]
  exact periodicBox_int_shift hL
    (contDiff_spatialDiv hZ_cd (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous x

/-- Box integrability of the Laplacian and advective derivative of a shifted $C^2$ scalar. -/
lemma periodicBox_int_scalar_ops {L : ℝ} (hL : 0 < L) {φ : Vec3 → ℝ}
    (hφ_cd : ContDiff ℝ 2 φ) {u : Vec3 → Vec3} (hu : Continuous u) (x : Vec3) :
    Integrable (fun ω ↦ Δ (fun y ↦ φ (y + ω)) x) (periodicBoxMeasure L) ∧
    Integrable (fun ω ↦ ⟪u (x + ω), ∇ (fun y ↦ φ (y + ω)) x⟫_ℝ) (periodicBoxMeasure L) := by
  simp_rw [laplacian_shift hφ_cd x, grad_shift (hφ_cd.differentiable (by norm_num)) x]
  exact ⟨periodicBox_int_shift hL (ContDiff.laplacian hφ_cd (m := 0) (by decide)).continuous x,
    periodicBox_int_shift hL
      (hu.inner (hφ_cd.gradient_right (by decide : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuous) x⟩

/-- Commutation of spatial translation with convection, curl, Laplacian, and $|S|^2$. -/
lemma periodicBox_shift_comm {u : Vec3 → Vec3} (hu : ContDiff ℝ 3 u) (ω y : Vec3) :
    spatialConvection (fun z ↦ u (z + ω)) (fun z ↦ u (z + ω)) y = spatialConvection u u (y + ω) ∧
    vecCurl (fun z ↦ u (z + ω)) y = vecCurl u (y + ω) ∧
    Δ (fun z ↦ u (z + ω)) y = Δ u (y + ω) ∧
    strainNormSq (fun z ↦ u (z + ω)) y = strainNormSq u (y + ω) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  refine ⟨spatialConvection_shift (a := u) (b := u) hu_diff ω y, ?_, ?_, ?_⟩
  · ext m; rw [vecCurl_apply, vecCurl_apply,
      fderiv_shift_single (fun z ↦ coord_diffAt (hu_diff z) _),
      fderiv_shift_single (fun z ↦ coord_diffAt (hu_diff z) _)]
  · have hu2 := hu.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
    ext i; rw [laplacian_vec_coord (contDiff_shift hu2 ω) i, laplacian_vec_coord hu2 i]
    exact laplacian_shift ((proj3 i).contDiff.comp hu2) y ω
  · simp only [strainNormSq_def, strainMatrix_apply, velGradMatrix_apply,
      fderiv_shift_single (fun z ↦ coord_diffAt (hu_diff z) _)]

/-- Translation invariance of classical 3D incompressible Navier–Stokes solutions. -/
theorem isClassicalNavierStokes3D_spatialShift {ρ ν : ℝ} {I : Set ℝ}
    {u₀ : Vec3 → ℝ → Vec3} {p₀ : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u₀ p₀)
    (hu_t : ∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u₀ y t))
    (hp_t : ∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ p₀ y t)) (ω : Vec3) :
    IsClassicalNavierStokes3D ρ ν I (fun y t ↦ u₀ (y + ω) t) (fun y t ↦ p₀ (y + ω) t) := by
  refine ⟨hns.1, fun t ht ↦ ⟨contDiff_shift ((hu_t t).of_le (by decide)) ω, fun y ↦ ?_,
    ((hp_t t).differentiable (by norm_num)).comp (differentiable_id.add_const ω)⟩,
    fun x t ht ↦ ⟨(hns.2.2 (x + ω) t ht).1, ?_⟩⟩
  · rw [spatialDiv_shift_eval (fun z ↦ u₀ z t) ((hu_t t).differentiable (by norm_num)) y ω,
      (hns.2.1 t ht).2.1 (y + ω)]
  · obtain ⟨hconv, _, hlap, _⟩ := periodicBox_shift_comm (hu_t t) ω x
    rw [hconv, hlap, grad_shift ((hp_t t).differentiable (by norm_num))]
    exact (hns.2.2 (x + ω) t ht).2

/-- Time derivative of a smooth space-time vector field via its joint Fréchet derivative. -/
lemma hasDerivAt_uncurry_snd {u₀ : Vec3 → ℝ → Vec3}
    (hu₀ : ContDiff ℝ ⊤ (Function.uncurry u₀)) (y : Vec3) (s : ℝ) :
    HasDerivAt (fun τ ↦ u₀ y τ)
      (fderiv ℝ (Function.uncurry u₀) (y, s) ((0 : Vec3), (1 : ℝ))) s := by
  simpa [Function.comp_def] using (hu₀.differentiable (by simp) (y, s)).hasFDerivAt.comp_hasDerivAt
    s (hasFDerivAt_prodMk_right (𝕜 := ℝ) y s).hasDerivAt

private lemma periodicBox_timeDeriv_bounds {L : ℝ} (hL : 0 < L) {u₀ : Vec3 → ℝ → Vec3}
    (hu₀_smooth : ContDiff ℝ ⊤ (Function.uncurry u₀)) (x : Vec3) (t : ℝ) :
    (∃ s ∈ 𝓝 t, ∃ bound : Vec3 → ℝ, Integrable bound (periodicBoxMeasure L) ∧
      ∀ᵐ ω ∂periodicBoxMeasure L, ∀ r ∈ s, ‖deriv (fun τ ↦ ‖u₀ (x + ω) τ‖ ^ 2) r‖ ≤ bound ω) ∧
    (∃ s ∈ 𝓝 t, ∃ bound : Vec3 → ℝ, Integrable bound (periodicBoxMeasure L) ∧
      ∀ᵐ ω ∂periodicBoxMeasure L, ∀ r ∈ s,
        ‖deriv (fun τ ↦ vecCurl (fun y ↦ u₀ (y + ω) τ) x) r‖ ≤ bound ω) := by
  have : IsProbabilityMeasure (periodicBoxMeasure L) := isProbabilityMeasure_periodicBoxMeasure hL
  let dt_u : Vec3 × ℝ → Vec3 := fun q ↦ fderiv ℝ (Function.uncurry u₀) q ((0 : Vec3), (1 : ℝ))
  have hdt_u_cd : ContDiff ℝ 2 dt_u :=
    (hu₀_smooth.fderiv_right (m := 2) le_top).clm_apply contDiff_const
  let sh : Vec3 × ℝ → Vec3 × ℝ := fun p ↦ (x + p.1, p.2)
  have hsh_cont : Continuous sh := (continuous_const.add continuous_fst).prodMk continuous_snd
  have hbox_bound : ∀ {g : Vec3 × ℝ → ℝ}, Continuous g →
      ∃ s ∈ 𝓝 t, ∃ bound : Vec3 → ℝ, Integrable bound (periodicBoxMeasure L) ∧
        ∀ᵐ ω ∂periodicBoxMeasure L, ∀ r ∈ s, g (ω, r) ≤ bound ω := @fun g hg ↦ by
    obtain ⟨p_max, _, hp_max⟩ := ((isCompact_periodicBox L).prod (isCompact_closedBall t 1)
      ).exists_isMaxOn ⟨((0 : Vec3), t), by simp [mem_periodicBox_iff, hL.le],
        Metric.mem_closedBall_self zero_le_one⟩ hg.continuousOn
    exact ⟨Metric.ball t 1, Metric.ball_mem_nhds t zero_lt_one, fun _ ↦ g p_max, integrable_const _,
      ae_mem_periodicBox.mono fun ω hω r hr ↦ hp_max ⟨hω, Metric.ball_subset_closedBall hr⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, bound, hint, hb⟩ := hbox_bound ((continuous_const.mul
      ((hu₀_smooth.continuous.comp hsh_cont).inner (hdt_u_cd.continuous.comp hsh_cont))).norm :
        Continuous fun p : Vec3 × ℝ ↦ ‖2 * ⟪u₀ (x + p.1) p.2, dt_u (x + p.1, p.2)⟫_ℝ‖)
    exact ⟨s, hs, bound, hint, hb.mono fun ω hω r hr ↦ by
      rw [(hasDerivAt_norm_sq_vec3 (hasDerivAt_uncurry_snd hu₀_smooth (x + ω) r)).deriv]
      exact hω r hr⟩
  · have hcomp_cd : ∀ (k i : Fin 3), ContDiff ℝ 1 (fun q : Vec3 × ℝ ↦
        fderiv ℝ (fun z ↦ dt_u (z, q.2) k) q.1 (single i 1)) := fun k i ↦ by
      rw [show (fun q : Vec3 × ℝ ↦ fderiv ℝ (fun z ↦ dt_u (z, q.2) k) q.1 (single i 1)) =
          fun q : Vec3 × ℝ ↦ fderiv ℝ (fun w : Vec3 × ℝ ↦ dt_u w k) q (single i 1, (0 : ℝ)) from
        funext fun q ↦ by
          have hhd := (((proj3 k).differentiableAt.comp q
            (hdt_u_cd.differentiable (by norm_num) q)).hasFDerivAt).comp q.1
            (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
          change fderiv ℝ ((⇑(proj3 k) ∘ dt_u) ∘ fun e ↦ (e, q.2)) q.1 (single i 1) = _
          rw [hhd.fderiv]; rfl]
      exact (((proj3 k).contDiff.comp hdt_u_cd).fderiv_right (m := 1) (by decide)).clm_apply
        contDiff_const
    obtain ⟨s, hs, bound, hint, hb⟩ := hbox_bound
      ((PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp (continuous_pi fun m : Fin 3 ↦
        ((hcomp_cd (curlIndexPair m).2 (curlIndexPair m).1).continuous.comp hsh_cont).sub
          ((hcomp_cd (curlIndexPair m).1 (curlIndexPair m).2).continuous.comp hsh_cont))).norm
    refine ⟨s, hs, bound, hint, hb.mono fun ω hω r hr ↦ ?_⟩
    rw [(hasDerivAt_vecCurl (u := fun y τ ↦ u₀ (y + ω) τ) (x := x) (t := r)
      (((hu₀_smooth.of_le le_top).comp
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffAt)).deriv,
      show vecCurl (fun y ↦ deriv (fun τ ↦ u₀ (y + ω) τ) r) x = WithLp.toLp 2 fun m : Fin 3 ↦
        fderiv ℝ (fun z ↦ dt_u (z, r) (curlIndexPair m).2) (x + ω) (single (curlIndexPair m).1 1)
        - fderiv ℝ (fun z ↦ dt_u (z, r) (curlIndexPair m).1) (x + ω)
            (single (curlIndexPair m).2 1) from by
        ext m; rw [vecCurl_apply]; simp_rw [fun y ↦ (hasDerivAt_uncurry_snd hu₀_smooth y r).deriv]
        have hd : Differentiable ℝ (fun z ↦ dt_u (z, r)) :=
          (hdt_u_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
        rw [fderiv_shift_single (fun z ↦ coord_diffAt (hd z) (curlIndexPair m).2) x ω _,
            fderiv_shift_single (fun z ↦ coord_diffAt (hd z) (curlIndexPair m).1) x ω _]]
    exact hω r hr

/-- Shift-equivariance, periodicity, and regularity of the conserved fluxes in Section 3. -/
lemma periodicBox_flux_props {L : ℝ} {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 4 u) (hu_per : IsPeriodicVec3 L u) :
    (∀ ω, cubicConvectionFlux (fun z ↦ u (z + ω)) = (fun y ↦ cubicConvectionFlux u (y + ω)) ∧
      viscStrainFlux (fun z ↦ u (z + ω)) = (fun y ↦ viscStrainFlux u (y + ω))) ∧
    (IsPeriodicVec3 L (cubicConvectionFlux u) ∧ IsPeriodicVec3 L (viscStrainFlux u)) ∧
    (ContDiff ℝ 1 (fun y ↦ crossProduct3D (u y) (vecCurl u y)) ∧
      ContDiff ℝ 1 (cubicConvectionFlux u) ∧ ContDiff ℝ 1 (viscStrainFlux u)) := by
  have hu3 := hu.of_le (by decide : (3 : WithTop ℕ∞) ≤ 4)
  have hu2 := hu.of_le (by decide : (2 : WithTop ℕ∞) ≤ 4)
  have hu1 := hu.of_le (by decide : (1 : WithTop ℕ∞) ≤ 4)
  have hconv2 := contDiff_spatialConvection hu2 hu3 (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hconv1 := contDiff_spatialConvection hu1 hu2 (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hconv_per := isPeriodicVec3_spatialConvection hu_per hu1 hu_per
  refine ⟨fun ω ↦ ⟨funext fun y ↦ ?_, funext fun y ↦ ?_⟩, ⟨fun y i ↦ ?_, fun y i ↦ ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [cubicConvectionFlux]
    rw [show spatialConvection (fun z ↦ u (z + ω)) (fun z ↦ u (z + ω)) =
          fun z ↦ spatialConvection u u (z + ω) from
        funext fun z ↦ (periodicBox_shift_comm hu3 ω z).1,
      spatialConvection_shift (hconv2.differentiable (by norm_num)) ω y,
      spatialDiv_shift_eval _ (hconv2.differentiable (by norm_num)) y ω]
  · dsimp only [viscStrainFlux]
    have hcov_sh : covDerivConvectionTrace (fun z ↦ u (z + ω)) y =
        covDerivConvectionTrace u (y + ω) := by
      have hu_diff := hu3.differentiable (by norm_num)
      ext i; rw [covDerivConvectionTrace_apply, covDerivConvectionTrace_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hd_k := contDiff_gradCoordVec hu3 (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3) k
      have hd_sh : gradCoordVec (fun w ↦ u (w + ω)) k = fun z ↦ gradCoordVec u k (z + ω) :=
        funext fun z ↦ by
          ext m; exact fderiv_shift_single (fun q ↦ coord_diffAt (hu_diff q) m) z ω k
      change fderiv ℝ (fun y ↦ spatialConvection (fun w ↦ u (w + ω))
          (gradCoordVec (fun w ↦ u (w + ω)) k) y i) y (single k 1) =
        fderiv ℝ (fun y ↦ spatialConvection u (gradCoordVec u k) y i) (y + ω) (single k 1)
      rw [hd_sh, show (fun z ↦ spatialConvection (fun w ↦ u (w + ω))
          (fun w ↦ gradCoordVec u k (w + ω)) z i) =
          fun z ↦ spatialConvection u (gradCoordVec u k) (z + ω) i from funext fun z ↦ by
            rw [spatialConvection_shift (a := u) (hd_k.differentiable (by norm_num)) ω z]]
      exact fderiv_shift_single (fun z ↦ coord_diffAt ((contDiff_spatialConvection (m := 1) (n := 2)
        (hu2.of_le (by decide)) hd_k (by decide)).differentiable one_ne_zero z) i) y ω k
    rw [show (Δ fun z ↦ u (z + ω)) = fun z ↦ Δ u (z + ω) from
        funext fun z ↦ (periodicBox_shift_comm hu3 ω z).2.2.1, hcov_sh, spatialConvection_shift
        ((ContDiff.laplacian hu3 (m := 1) (by decide)).differentiable one_ne_zero) ω y]
  · dsimp only [cubicConvectionFlux]
    rw [isPeriodicVec3_spatialConvection hu_per hconv1 hconv_per y i, hu_per y i,
      spatialDiv_apply, spatialDiv_apply, Finset.sum_congr rfl fun k _ ↦
        fderiv_periodic_vec (hconv1.differentiable one_ne_zero) hconv_per y i k k]
  · dsimp only [viscStrainFlux]
    have hlap_per : IsPeriodicVec3 L (Δ u) := fun w j ↦ by
      ext m; rw [laplacian_vec_coord hu2 m, laplacian_vec_coord hu2 m]
      have hls := laplacian_shift ((proj3 m).contDiff.comp hu2) w (L • single j 1)
      dsimp only [Function.comp_def] at hls
      rw [show (fun y ↦ (proj3 m) (u (y + L • single j 1))) = fun y ↦ (proj3 m) (u y) from
        funext fun z ↦ congr_arg (proj3 m) (hu_per z j)] at hls; exact hls.symm
    rw [isPeriodicVec3_covDerivConvectionTrace hu3 hu_per y i, isPeriodicVec3_spatialConvection
      hu_per ((ContDiff.laplacian hu3 (by decide : (1 : WithTop ℕ∞) + 2 ≤ 3)).of_le (by decide))
      hlap_per y i]
  · refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun m ↦ ?_)
    fin_cases m <;> exact
      (((proj3 _).contDiff.comp hu1).mul ((proj3 _).contDiff.comp (hu2.vecCurl (by decide)))).sub
      (((proj3 _).contDiff.comp hu1).mul ((proj3 _).contDiff.comp (hu2.vecCurl (by decide))))
  · exact (contDiff_spatialConvection hu1 hconv2 (by decide)).sub
      ((contDiff_const (c := (3 / 2 : ℝ))).smul ((contDiff_spatialDiv hconv2 (by decide)).smul hu1))
  · exact (contDiff_covDerivConvectionTrace hu).sub (contDiff_spatialConvection hu1
      (ContDiff.laplacian hu (m := 2) (by decide)) (by decide))

private lemma periodicBox_shift_strainMatrix {u : Vec3 → Vec3} (hu : ContDiff ℝ 2 u) (ω y : Vec3) :
    strainMatrix (fun z ↦ u (z + ω)) y = strainMatrix u (y + ω) := by
  ext a b; simp only [strainMatrix_apply, velGradMatrix_apply,
    fderiv_shift_single (fun q ↦ coord_diffAt (hu.differentiable (by norm_num) q) _)]

/-- Shift-equivariance of $|\nabla S|^2$ and $|\nabla\omega|^2$. -/
lemma periodicBox_shift_gradNormSq {u : Vec3 → Vec3} (hu : ContDiff ℝ 3 u) (ω x : Vec3) :
    strainGradNormSq (fun z ↦ u (z + ω)) x = strainGradNormSq u (x + ω) ∧
    vecFieldGradNormSq (vecCurl (fun z ↦ u (z + ω))) x =
      vecFieldGradNormSq (vecCurl u) (x + ω) := by
  have hu2 := hu.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hcurl2 : ContDiff ℝ 2 (vecCurl u) := hu.vecCurl (by decide); refine ⟨?_, ?_⟩
  · simp only [strainGradNormSq_def]; refine Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show (fun z ↦ strainMatrix (fun w ↦ u (w + ω)) z a b) = fun z ↦ strainMatrix u (z + ω) a b
        from funext fun z ↦ congr_fun₂ (periodicBox_shift_strainMatrix hu2 ω z) a b,
      fderiv_shift_single
        ((contDiff_strainMatrix_entry hu2 (by decide) a b).differentiable one_ne_zero)]
  · simp only [vecFieldGradNormSq_def]; refine Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun z ↦ vecCurl (fun w ↦ u (w + ω)) z i) = fun z ↦ vecCurl u (z + ω) i from
        funext fun z ↦ congr_arg (fun v : Vec3 ↦ v i) (periodicBox_shift_comm hu ω z).2.1,
      fderiv_shift_single (fun q ↦ coord_diffAt (hcurl2.differentiable (by norm_num) q) i)]

/-- **Canonical periodic-box `IsotropicFlowEnsemble` instantiation.** -/
def periodicBoxEnsemble {ρ ν L : ℝ} {I : Set ℝ} (hL : 0 < L) (hI : IsOpen I)
    {u₀ : Vec3 → ℝ → Vec3} {p₀ : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u₀ p₀)
    (hu₀_smooth : ContDiff ℝ ⊤ (Function.uncurry u₀))
    (hp₀_smooth : ContDiff ℝ ⊤ (Function.uncurry p₀))
    (hu₀_per : ∀ (t : ℝ) (_ : t ∈ I), IsPeriodicVec3 L (fun y ↦ u₀ y t))
    (hp₀_per : ∀ (t : ℝ) (_ : t ∈ I) (y : Vec3) (i : Fin 3), p₀ (y + L • single i 1) t = p₀ y t) :
    IsotropicFlowEnsemble Vec3 (periodicBoxMeasure L) ρ ν I := by
  have hu_t : ∀ t, ContDiff ℝ 4 (fun y ↦ u₀ y t) :=
    fun t ↦ (hu₀_smooth.of_le le_top).comp (contDiff_id.prodMk contDiff_const)
  have hp_t : ∀ t, ContDiff ℝ 3 (fun y ↦ p₀ y t) :=
    fun t ↦ (hp₀_smooth.of_le le_top).comp (contDiff_id.prodMk contDiff_const)
  have hu3 := fun t ↦ (hu_t t).of_le (by decide : (3 : WithTop ℕ∞) ≤ 4)
  have hu2 := fun t ↦ (hu_t t).of_le (by decide : (2 : WithTop ℕ∞) ≤ 4)
  have hu1 := fun t ↦ (hu_t t).of_le (by decide : (1 : WithTop ℕ∞) ≤ 4)
  have hcurl2 : ∀ t, ContDiff ℝ 2 (vecCurl (fun y ↦ u₀ y t)) :=
    fun t ↦ (hu3 t).vecCurl (by decide)
  have hS2 := fun t ↦ contDiff_strainNormSq (hu3 t)
  have hcurl_sqrt : ∀ (t : ℝ) {δ : ℝ} (_ : 0 < δ),
      ContDiff ℝ 2 (fun y ↦ Real.sqrt (‖vecCurl (fun z ↦ u₀ z t) y‖ ^ 2 + δ)) :=
    fun t {δ} _ ↦ ContDiff.sqrt ((contDiff_normSq_vec3 (hcurl2 t)).add contDiff_const)
      fun _ ↦ by positivity
  have hcs := fun t ω y ↦ (periodicBox_shift_comm (hu3 t) ω y).2.1
  have hcross_sh : ∀ t ω,
      (fun y ↦ crossProduct3D (u₀ (y + ω) t) (vecCurl (fun z ↦ u₀ (z + ω) t) y)) =
      fun y ↦ crossProduct3D (u₀ (y + ω) t) (vecCurl (fun z ↦ u₀ z t) (y + ω)) :=
    fun t ω ↦ funext fun y ↦ by rw [hcs t ω y]
  let hdiv0 := fun {Z} hcd hper x ↦ periodicBox_div_shift_zero hL (Z := Z) hcd hper x
  let hint_sh := fun {φ} hφ x ↦ periodicBox_int_shift hL (φ := φ) hφ x
  exact {
    u := fun x t ω ↦ u₀ (x + ω) t, p := fun x t ω ↦ p₀ (x + ω) t, isOpen_I := hI
    isClassicalNS :=
      isClassicalNavierStokes3D_spatialShift hns hu3 fun t ↦ (hp_t t).of_le (by decide)
    contDiff_u_space := fun t _ ↦ contDiff_shift (hu3 t)
    contDiff_p_space := fun t _ ↦ contDiff_shift (hp_t t)
    contDiff_u_joint := fun _ _ _ _ ↦ ((hu₀_smooth.of_le le_top).comp
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffAt
    homogeneous_fluxes := fun x t ht ↦ by
      obtain ⟨hsh, ⟨hp_c, hp_vs⟩, hc_cr, hc_c, hc_vs⟩ :=
        periodicBox_flux_props (hu_t t) (hu₀_per t ht)
      obtain ⟨hu2_lap, hu2_div⟩ := periodicBox_scalar_flux_zero hL (contDiff_normSq_vec3 (hu2 t))
        (fun y i ↦ congr_arg (fun v : Vec3 ↦ ‖v‖ ^ 2) (hu₀_per t ht y i)) (hu1 t) (hu₀_per t ht) x
      refine ⟨?_, ?_, ?_, ?_, hu2_lap, ?_, hu2_div⟩
      · simp_rw [fun ω ↦ funext fun y ↦ (periodicBox_shift_comm (hu3 t) ω y).1]
        exact hdiv0 (contDiff_spatialConvection (hu1 t) (hu2 t) (by decide))
          (isPeriodicVec3_spatialConvection (hu₀_per t ht) (hu1 t) (hu₀_per t ht)) x
      · simp_rw [fun ω ↦ (hsh ω).1]; exact hdiv0 hc_c hp_c x
      · simp_rw [fun ω ↦ (hsh ω).2]; exact hdiv0 hc_vs hp_vs x
      · simp_rw [hcross_sh t]; exact hdiv0 hc_cr (fun y i ↦ by
          have hup := hu₀_per t ht y i; dsimp only at hup ⊢
          rw [hup, isPeriodicVec3_vecCurl (hu1 t) (hu₀_per t ht) y i]) x
      · exact (periodicBox_scalar_flux_zero hL ((hp_t t).of_le (by decide))
          (hp₀_per t ht) (hu1 t) (hu₀_per t ht) x).2
    homogeneous_reg_vorticity := fun x t ht {δ} hδ ↦ by
      simp_rw [hcs t]; exact periodicBox_scalar_flux_zero hL (hcurl_sqrt t hδ)
        (fun y i ↦ by dsimp only; rw [isPeriodicVec3_vecCurl (hu1 t) (hu₀_per t ht) y i])
        (hu1 t) (hu₀_per t ht) x
    integrable_observables := fun x t ht ↦ by
      obtain ⟨_, _, hc_cr, _, _⟩ := periodicBox_flux_props (hu_t t) (hu₀_per t ht)
      obtain ⟨hu2_il, hu2_ia⟩ :=
        periodicBox_int_scalar_ops hL (contDiff_normSq_vec3 (hu2 t)) (hu1 t).continuous x
      refine ⟨hint_sh ((hu1 t).continuous.norm.pow 2) x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hu2_il, hu2_ia,
        periodicBox_int_div_shift hL (((hp_t t).of_le (by decide)).smul (hu1 t)) x, ?_⟩
      · simp_rw [hcs t _ x]; exact hint_sh (hcurl2 t).continuous.norm x
      · simp_rw [hcs t _ x]; exact hint_sh ((hcurl2 t).continuous.norm.pow 2) x
      · simp_rw [(periodicBox_shift_comm (hu3 t) _ x).2.2.2]; exact hint_sh (hS2 t).continuous x
      · simp_rw [periodicBox_shift_strainMatrix (hu2 t)]
        exact hint_sh (contDiff_trace_strain_cube (hu2 t)).continuous x
      · simp_rw [vortexStretching_eq_sum, hcs t _ x, periodicBox_shift_strainMatrix (hu2 t)]
        have hc0 := (hcurl2 t).of_le (by decide : (0 : WithTop ℕ∞) ≤ 2)
        have hs0 := contDiff_strainMatrix_entry (hu2 t) (by decide : (0 : WithTop ℕ∞) + 1 ≤ 2)
        exact hint_sh (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (((proj3 i).contDiff.comp hc0
          ).mul (hs0 i j)).mul ((proj3 j).contDiff.comp hc0)).continuous x
      · simp_rw [fun ω ↦ (periodicBox_shift_gradNormSq (hu3 t) ω x).1]
        exact hint_sh (contDiff_strainGradNormSq (hu3 t)).continuous x
      · simp_rw [fun ω ↦ (periodicBox_shift_gradNormSq (hu3 t) ω x).2]
        exact hint_sh (contDiff_vecCurlGradNormSq (hu3 t)).continuous x
      · simp_rw [hcross_sh t]; exact periodicBox_int_div_shift hL hc_cr x
      · simp_rw [(periodicBox_shift_comm (hu3 t) _ x).2.2.2, hcs t _ x]
        exact hint_sh ((hS2 t).continuous.sqrt.mul (hcurl2 t).continuous.norm) x
    integrable_reg_vorticity := fun x t _ {δ} hδ ↦ by
      simp_rw [hcs t]; exact periodicBox_int_scalar_ops hL (hcurl_sqrt t hδ) (hu1 t).continuous x
    regular_timeDeriv_vel_sq := fun x t _ ↦ by
      refine ⟨((continuous_shift (hu1 t).continuous x).norm.pow 2).aestronglyMeasurable, ?_,
        (periodicBox_timeDeriv_bounds hL hu₀_smooth x t).1⟩
      rw [show (fun ω : Vec3 ↦ deriv (fun s ↦ ‖u₀ (x + ω) s‖ ^ 2) t) = fun ω ↦ 2 * ⟪u₀ (x + ω) t,
          fderiv ℝ (Function.uncurry u₀) (x + ω, t) ((0 : Vec3), (1 : ℝ))⟫_ℝ from funext fun ω ↦
          (hasDerivAt_norm_sq_vec3 (hasDerivAt_uncurry_snd hu₀_smooth (x + ω) t)).deriv]
      exact (continuous_const.mul ((continuous_shift (hu1 t).continuous x).inner
        ((((hu₀_smooth.fderiv_right (m := 0) le_top).clm_apply contDiff_const).continuous).comp
          ((continuous_const.add continuous_id).prodMk continuous_const)))).aestronglyMeasurable
    regular_timeDeriv_vorticity := fun x t _ ↦ by
      let dt_u : Vec3 → Vec3 := fun z ↦ fderiv ℝ (Function.uncurry u₀) (z, t) ((0 : Vec3), (1 : ℝ))
      have hdt_u_cd : ContDiff ℝ 3 dt_u :=
        ((hu₀_smooth.fderiv_right (m := 3) le_top).clm_apply contDiff_const).comp
          (contDiff_id.prodMk contDiff_const)
      refine ⟨by simp_rw [hcs t _ x]; exact (continuous_shift (hcurl2 t).continuous x
        ).aestronglyMeasurable, ?_, (periodicBox_timeDeriv_bounds hL hu₀_smooth x t).2⟩
      rw [show (fun ω : Vec3 ↦ deriv (fun s ↦ vecCurl (fun y ↦ u₀ (y + ω) s) x) t) =
          fun ω ↦ vecCurl dt_u (x + ω) from funext fun ω ↦ by
        rw [(hasDerivAt_vecCurl (u := fun y s ↦ u₀ (y + ω) s) (x := x) (t := t)
          (((hu₀_smooth.of_le le_top).comp
            ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffAt)).deriv,
          show (fun y ↦ deriv (fun s ↦ u₀ (y + ω) s) t) = fun y ↦ dt_u (y + ω) from
            funext fun y ↦ (hasDerivAt_uncurry_snd hu₀_smooth (y + ω) t).deriv]
        exact (periodicBox_shift_comm hdt_u_cd ω x).2.1]
      exact (continuous_shift ((hdt_u_cd.vecCurl
        (by decide : (1 : WithTop ℕ∞) + 1 ≤ 3)).continuous) x).aestronglyMeasurable }

@[simp, grind =] lemma periodicBoxEnsemble_u {ρ ν L : ℝ} {I : Set ℝ} (hL : 0 < L) (hI : IsOpen I)
    {u₀ : Vec3 → ℝ → Vec3} {p₀ : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u₀ p₀)
    (hu₀_smooth : ContDiff ℝ ⊤ (Function.uncurry u₀))
    (hp₀_smooth : ContDiff ℝ ⊤ (Function.uncurry p₀))
    (hu₀_per : ∀ (t : ℝ) (_ : t ∈ I), IsPeriodicVec3 L (fun y ↦ u₀ y t))
    (hp₀_per : ∀ (t : ℝ) (_ : t ∈ I) (y : Vec3) (i : Fin 3), p₀ (y + L • single i 1) t = p₀ y t) :
    (periodicBoxEnsemble hL hI hns hu₀_smooth hp₀_smooth hu₀_per hp₀_per).u =
      fun x t ω ↦ u₀ (x + ω) t := rfl

/-- **Intended-domain joint non-vacuity witness.** For every kinematic viscosity $\nu > 0$, the
smooth $2\pi$-periodic viscous sinusoidal shear solution `(viscousSinShearVel3D ν, 0)` on
$\mathbb{R}^3 \times \mathbb{R}$ induces a nontrivial `IsotropicFlowEnsemble` on the periodic box
$[0, 2\pi]^3$ (`periodicBoxEnsemble`) with non-vanishing enstrophy. -/
theorem exists_nontrivial_isotropicFlowEnsemble {ν : ℝ} (_hν : 0 < ν) :
    ∃ (E : IsotropicFlowEnsemble Vec3 (periodicBoxMeasure (2 * Real.pi)) 1 ν Set.univ),
      0 < ∫ ω, ‖vecCurl (fun y ↦ E.u y 0 ω) 0‖ ^ 2 ∂periodicBoxMeasure (2 * Real.pi) := by
  let L := 2 * Real.pi; have hL : 0 < L := by { positivity }; let u₀ := viscousSinShearVel3D ν
  have hu₀_smooth : ContDiff ℝ ⊤ (Function.uncurry u₀) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_const
      · exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
          (Real.contDiff_sin.comp ((proj3 0).contDiff.comp contDiff_fst))
      · exact contDiff_const)
  set E := periodicBoxEnsemble hL isOpen_univ
    (isClassicalNavierStokes3D_viscousSinShearVel3D zero_lt_one ν Set.univ) hu₀_smooth
    (contDiff_const : ContDiff ℝ ⊤ (Function.uncurry fun (_ : Vec3) (_ : ℝ) ↦ (0 : ℝ)))
    (fun _ _ y i ↦ by
      ext m; fin_cases i <;> fin_cases m <;>
        simp [L, viscousSinShearVel3D_apply_zero, viscousSinShearVel3D_apply_one,
          viscousSinShearVel3D_apply_two, Real.sin_add_two_pi])
    (fun _ _ _ _ ↦ rfl)
  refine ⟨E, ?_⟩
  have hω_sq : ∀ ω : Vec3, ‖vecCurl (fun y ↦ E.u y 0 ω) 0‖ ^ 2 = Real.cos (ω 0) ^ 2 := fun ω ↦ by
    have hd_all : ∀ (m j : Fin 3), fderiv ℝ (fun y : Vec3 ↦ u₀ (y + ω) 0 m) 0 (single j 1) =
          if m = 1 ∧ j = 0 then Real.cos (ω 0) else 0 := fun m j ↦ by
      fin_cases m
      · simp [u₀, viscousSinShearVel3D_apply_zero]
      · have hhd := (Real.hasDerivAt_sin ((0 : Vec3).ofLp 0 + ω.ofLp 0)).comp_hasFDerivAt (0 : Vec3)
          ((proj3 0).hasFDerivAt.add_const (ω.ofLp 0))
        have hfun : (fun y : Vec3 ↦ u₀ (y + ω) 0 1) =
            fun y : Vec3 ↦ Real.sin (y.ofLp 0 + ω.ofLp 0) :=
          funext fun y ↦ by simp [u₀, viscousSinShearVel3D_apply_one]
        simp only [Fin.mk_one, Fin.isValue]; rw [hfun]
        refine (congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) hhd.fderiv).trans ?_
        fin_cases j <;> simp
      · simp [u₀, viscousSinShearVel3D_apply_two]
    have hcurl_val : vecCurl (fun y ↦ u₀ (y + ω) 0) 0 = WithLp.toLp 2 ![0, 0, Real.cos (ω 0)] := by
      ext m; fin_cases m <;>
        simp [vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two, hd_all]
    rw [show (fun y ↦ E.u y 0 ω) = fun y ↦ u₀ (y + ω) 0 from rfl, hcurl_val,
      norm_sq_vec3_eq_sum, Fin.sum_univ_three]; simp
  simp_rw [hω_sq]
  have : IsProbabilityMeasure (periodicBoxMeasure L) := isProbabilityMeasure_periodicBoxMeasure hL
  have hcont : Continuous (fun ω : Vec3 ↦ Real.cos (ω 0) ^ 2) :=
    (Real.continuous_cos.comp (proj3 0).continuous).pow 2
  by_contra hle; push Not at hle
  have hsupp := (ae_mem_periodicBox (L := L)).and ((integral_eq_zero_iff_of_nonneg
    (fun _ ↦ sq_nonneg _) (integrable_of_continuous_periodicBoxMeasure hL hcont)).mp
    (le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)))
  let U : Set Vec3 := {ω : Vec3 | Real.cos (ω 0) ^ 2 ≠ 0} ∩
    (Set.Ioo (0 : ℝ) L).preimage (fun ω : Vec3 ↦ ω 0) ∩
    (Set.Ioo (0 : ℝ) L).preimage (fun ω : Vec3 ↦ ω 1) ∩
    (Set.Ioo (0 : ℝ) L).preimage (fun ω : Vec3 ↦ ω 2)
  have hpos : 0 < periodicBoxMeasure L U := by
    rw [periodicBoxMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_periodicBox L),
      Set.inter_eq_left.mpr fun ω (h : ω ∈ U) ↦ mem_periodicBox_iff.mpr
        ⟨Ioo_subset_Icc_self h.1.1.2, Ioo_subset_Icc_self h.1.2, Ioo_subset_Icc_self h.2⟩]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (IsOpen.measure_pos volume ?_ ⟨WithLp.toLp 2 ![Real.pi, Real.pi, Real.pi], by
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp [L, Real.pi_pos, two_mul]⟩).ne'
    exact (((isOpen_ne.preimage hcont).inter (isOpen_Ioo.preimage (proj3 0).continuous)).inter
      (isOpen_Ioo.preimage (proj3 1).continuous)).inter (isOpen_Ioo.preimage (proj3 2).continuous)
  rw [ae_iff] at hsupp
  exact (ne_of_gt hpos) (le_antisymm ((measure_mono fun ω (h : ω ∈ U) ↦
    show ¬(ω ∈ periodicBox L ∧ Real.cos (ω 0) ^ 2 = 0) from fun hm ↦ h.1.1.1 hm.2).trans
      hsupp.le) bot_le)

end EnsembleAveraging

end Papers.arxiv_2101_00375
end
