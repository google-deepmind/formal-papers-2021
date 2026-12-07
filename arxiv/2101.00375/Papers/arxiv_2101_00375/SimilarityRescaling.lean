module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiawei Li and Zhongmin Qian, "The vortex dynamics in incompressible viscous turbulent flows",
arXiv:2101.00375 (v1), https://arxiv.org/abs/2101.00375. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2101_00375.FluidVariables

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Dimensionless Navier–Stokes Rescaling and Constant-Velocity Fundamental Solutions

Formalization of the dimensionless rescaling and constant-velocity fundamental solutions in
Section 4 of Jiawei Li and Zhongmin Qian, *"The vortex dynamics in incompressible viscous turbulent
flows"* (`arXiv:2101.00375v2`), proved under standard Lean axioms.

## Main declarations and source correspondence
* Section 4, lines 418–436, Eqs. (`sim01`), (`vort-norm1`), (`enstrop2`) —
  `reynoldsNumber`, `charTimeScale`, `dimlessVel`, `dimlessPress`, `vecCurl_dimlessVel_eq`,
  `strainMatrix_dimlessVel_eq`, `isClassicalNavierStokes3D_dimless`,
  `dimless_vorticity_equation`, `dimless_enstrophy_equation`.
* Section 4, lines 442–448 — `driftOneVec`, `constVelFundamentalSol`,
  `constVelFundamentalSol_pos`, `constVelFundamentalSol_factor`,
  `integral_constVelFundamentalSol_eq_one`, `constVelFundamentalSol_pde`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2101_00375

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace MeasureTheory Set
open PaperLib.PDE TauCeti.PDE
open scoped ContDiff Gradient Laplacian RealInnerProductSpace
open scoped Topology

/-! ### Private vector-calculus helpers -/

private lemma grad_apply_eq_fderiv_single (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have h : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma spatialConvection_coord_sum (a b : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    spatialConvection a b x i = ∑ j : Fin 3, a x j * fderiv ℝ (fun y ↦ b y i) x (single j 1) := by
  rw [spatialConvection_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, mul_comm]

private lemma laplacian_eq_sum_fderiv_single {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) :
    Δ φ x = ∑ j : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) x (single j 1) := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ j : Fin 3, b j = single j (1 : ℝ) := fun j ↦ by simp [b]
  simpa [hb] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma laplacian_vec_coord {F : Vec3 → Vec3} {x : Vec3} (hF : ContDiff ℝ 2 F) (i : Fin 3) :
    Δ F x i = Δ (fun y ↦ F y i) x :=
  ((hF.contDiffAt (x := x)).laplacian_CLM_comp_left (l := (proj i : Vec3 →L[ℝ] ℝ))).symm

private lemma norm_sq_vec3_eq_sum (v : Vec3) : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-! ### 1. Dimensionless Navier–Stokes rescaling -/

section DimensionlessRescaling

/-- Reynolds number $\mathrm{Re} = U L / \nu$ for typical velocity $U$, length scale $L$, and
kinematic viscosity $\nu$. -/
def reynoldsNumber (U L ν : ℝ) : ℝ := U * L / ν
lemma reynoldsNumber_def (U L ν : ℝ) : reynoldsNumber U L ν = U * L / ν := rfl
@[simp, grind =] lemma reynoldsNumber_apply (U L ν : ℝ) : reynoldsNumber U L ν = U * L / ν := rfl

/-- Characteristic convective time scale $\kappa = L / U$. -/
def charTimeScale (L U : ℝ) : ℝ := L / U
lemma charTimeScale_def (L U : ℝ) : charTimeScale L U = L / U := rfl
@[simp, grind =] lemma charTimeScale_apply (L U : ℝ) : charTimeScale L U = L / U := rfl

/-- Dimensionless rescaled velocity field
$\bm{\varphi}(\bm{x}, t) = U^{-1} \bm{u}(L\bm{x}, \kappa t)$ with $\kappa = L / U$. -/
def dimlessVel (U L : ℝ) (u : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  U⁻¹ • u (L • x) (charTimeScale L U * t)
lemma dimlessVel_def (U L : ℝ) (u : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    dimlessVel U L u x t = U⁻¹ • u (L • x) (charTimeScale L U * t) := rfl
@[simp, grind =] lemma dimlessVel_apply (U L : ℝ) (u : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    dimlessVel U L u x t = U⁻¹ • u (L • x) (charTimeScale L U * t) := rfl

/-- Dimensionless rescaled pressure field
$\tilde{p}(\bm{x}, t) = (\rho U^2)^{-1} p(L\bm{x}, \kappa t)$ with $\kappa = L / U$. -/
def dimlessPress (ρ U L : ℝ) (p : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) : ℝ :=
  (ρ * U ^ 2)⁻¹ * p (L • x) (charTimeScale L U * t)
lemma dimlessPress_def (ρ U L : ℝ) (p : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    dimlessPress ρ U L p x t = (ρ * U ^ 2)⁻¹ * p (L • x) (charTimeScale L U * t) := rfl
@[simp, grind =] lemma dimlessPress_apply (ρ U L : ℝ) (p : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    dimlessPress ρ U L p x t = (ρ * U ^ 2)⁻¹ * p (L • x) (charTimeScale L U * t) := rfl

private lemma fderiv_dimlessVel_coord {U L : ℝ} {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : DifferentiableAt ℝ (fun z ↦ u z (charTimeScale L U * t)) (L • x))
    (i j : Fin 3) :
    fderiv ℝ (fun y ↦ dimlessVel U L u y t i) x (single j 1) =
      (L / U) * fderiv ℝ (fun z ↦ u z (charTimeScale L U * t) i) (L • x) (single j 1) := by
  let s := charTimeScale L U * t
  have hcomp : (fun y : Vec3 ↦ u (L • y) s i) =
      (fun z : Vec3 ↦ u z s i) ∘ (fun y : Vec3 ↦ L • y) := rfl
  have hg : DifferentiableAt ℝ (fun z : Vec3 ↦ u z s i) (L • x) :=
    (proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp (L • x) hu
  have hlin : HasFDerivAt (fun y : Vec3 ↦ L • y) (L • ContinuousLinearMap.id ℝ Vec3) x :=
    (L • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
  have hhd : HasFDerivAt (fun y ↦ dimlessVel U L u y t i)
      (U⁻¹ • (fderiv ℝ (fun z ↦ u z s i) (L • x) ∘SL (L • ContinuousLinearMap.id ℝ Vec3))) x := by
    change HasFDerivAt (fun y ↦ U⁻¹ * ((fun z ↦ u z s i) ∘ fun y : Vec3 ↦ L • y) y) _ x
    exact (hg.hasFDerivAt.comp x hlin).const_mul U⁻¹
  rw [hhd.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul]
  ring

/-- **Dimensionless vorticity scaling.** For $\bm{\varphi}(\bm{x}, t) = U^{-1}\bm{u}(L\bm{x},
\kappa t)$, the dimensionless vorticity $\bm{\theta} = \nabla \times \bm{\varphi}$ satisfies
$\bm{\theta}(\bm{x}, t) = \frac{L}{U} \bm{\omega}(L\bm{x}, \kappa t)$. -/
theorem vecCurl_dimlessVel_eq {U L : ℝ} {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : DifferentiableAt ℝ (fun z ↦ u z (charTimeScale L U * t)) (L • x)) :
    vecCurl (fun y ↦ dimlessVel U L u y t) x =
      (L / U) • vecCurl (fun z ↦ u z (charTimeScale L U * t)) (L • x) := by
  ext m; simp only [vecCurl_apply, PiLp.smul_apply, smul_eq_mul, fderiv_dimlessVel_coord hu]; ring

/-- **Dimensionless rate-of-strain scaling.** For $\bm{\varphi}(\bm{x}, t) =
U^{-1}\bm{u}(L\bm{x}, \kappa t)$, the dimensionless strain tensor $\bm{\varGamma}$ satisfies
$\bm{\varGamma}(\bm{x}, t) = \frac{L}{U} \bm{S}(L\bm{x}, \kappa t)$. -/
theorem strainMatrix_dimlessVel_eq {U L : ℝ} {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : DifferentiableAt ℝ (fun z ↦ u z (charTimeScale L U * t)) (L • x)) :
    strainMatrix (fun y ↦ dimlessVel U L u y t) x =
      (L / U) • strainMatrix (fun z ↦ u z (charTimeScale L U * t)) (L • x) := by
  ext i j
  simp only [strainMatrix_apply, velGradMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    fderiv_dimlessVel_coord hu]
  ring

/-- **Dimensionless incompressible Navier–Stokes equation (Eq. (`sim01`)).** If $(u, p)$ solves
the 3D incompressible Navier–Stokes equations on $\mathbb{R}^3 \times \mathbb{R}$ with density
$\rho > 0$ and kinematic viscosity $\nu > 0$, then for $U > 0$ and $L > 0$, the rescaled pair
$(\bm{\varphi}, \tilde{p})$ solves the dimensionless 3D incompressible Navier–Stokes equations
with unit density $1$ and inverse Reynolds number $\mathrm{Re}^{-1} = \nu / (U L)$. -/
theorem isClassicalNavierStokes3D_dimless {ρ ν U L : ℝ}
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hU : 0 < U) (hL : 0 < L) (hν : 0 < ν)
    (hns : IsClassicalNavierStokes3D ρ ν Set.univ u p) :
    IsClassicalNavierStokes3D 1 (reynoldsNumber U L ν)⁻¹ Set.univ
      (dimlessVel U L u) (dimlessPress ρ U L p) := by
  have hρ : 0 < ρ := hns.pos_rho
  have hlin_cont : ContDiff ℝ 2 (fun y : Vec3 ↦ L • y) :=
    (L • ContinuousLinearMap.id ℝ Vec3).contDiff
  refine ⟨by norm_num, fun t _ ↦ ?_, fun x t _ ↦ ?_⟩
  · let s := charTimeScale L U * t
    have hu_s : ContDiff ℝ 2 (fun z ↦ u z s) := hns.contDiff_space (mem_univ s)
    have hp_s : Differentiable ℝ (fun z ↦ p z s) := hns.differentiable_pressure (mem_univ s)
    have hu_diff : Differentiable ℝ (fun z ↦ u z s) := hu_s.differentiable (by norm_num)
    refine ⟨(hu_s.comp hlin_cont).const_smul U⁻¹, fun x ↦ ?_, ?_⟩
    · rw [spatialDiv_apply]
      simp_rw [fderiv_dimlessVel_coord (hu_diff (L • x))]
      rw [← Finset.mul_sum, ← spatialDiv_apply, hns.spatialDiv_eq_zero (mem_univ s) (L • x),
        mul_zero]
    · exact (hp_s.comp ((L • ContinuousLinearMap.id ℝ Vec3).differentiable)).const_mul
        (ρ * U ^ 2)⁻¹
  · let tmap : ℝ → ℝ := fun r ↦ charTimeScale L U * r
    let s := tmap t
    have hu_s : ContDiff ℝ 2 (fun z ↦ u z s) := hns.contDiff_space (mem_univ s)
    have hu_diff : Differentiable ℝ (fun z ↦ u z s) := hu_s.differentiable (by norm_num)
    have hp_s : Differentiable ℝ (fun z ↦ p z s) := hns.differentiable_pressure (mem_univ s)
    have hdt_u : DifferentiableAt ℝ (fun r ↦ u (L • x) r) (tmap t) :=
      hns.differentiableAt_time (L • x) (mem_univ (tmap t))
    have htime_map : HasDerivAt tmap (charTimeScale L U) t := by
      simpa [tmap] using (hasDerivAt_id t).const_mul (charTimeScale L U)
    have hdt_φ : HasDerivAt (fun r ↦ dimlessVel U L u x r)
        ((L / U ^ 2) • deriv (fun r ↦ u (L • x) r) s) t := by
      have h1 : HasDerivAt (fun r ↦ U⁻¹ • ((fun r' ↦ u (L • x) r') ∘ tmap) r)
          (U⁻¹ • (charTimeScale L U • deriv (fun r ↦ u (L • x) r) (tmap t))) t :=
        (HasDerivAt.scomp t hdt_u.hasDerivAt htime_map).const_smul U⁻¹
      refine h1.congr_deriv ?_
      rw [smul_smul, charTimeScale_def]; dsimp only [s]; ring_nf
    have hconv : spatialConvection (fun y ↦ dimlessVel U L u y t)
        (fun y ↦ dimlessVel U L u y t) x =
        (L / U ^ 2) • spatialConvection (fun z ↦ u z s) (fun z ↦ u z s) (L • x) := by
      ext i
      rw [spatialConvection_coord_sum, PiLp.smul_apply, smul_eq_mul, spatialConvection_coord_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dimlessVel_apply, PiLp.smul_apply, smul_eq_mul, fderiv_dimlessVel_coord (hu_diff (L • x))]
      ring
    have hlap : Δ (fun y ↦ dimlessVel U L u y t) x =
        (L ^ 2 / U) • Δ (fun z ↦ u z s) (L • x) := by
      have hφ_cd : ContDiff ℝ 2 (fun y ↦ dimlessVel U L u y t) :=
        (hu_s.comp hlin_cont).const_smul U⁻¹
      ext i
      have hφ_i : ContDiffAt ℝ 2 (fun y ↦ dimlessVel U L u y t i) x :=
        ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hφ_cd).contDiffAt
      have hu_i : ContDiffAt ℝ 2 (fun z ↦ u z s i) (L • x) :=
        ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu_s).contDiffAt
      rw [laplacian_vec_coord hφ_cd i, laplacian_eq_sum_fderiv_single hφ_i, PiLp.smul_apply,
        smul_eq_mul, laplacian_vec_coord hu_s i, laplacian_eq_sum_fderiv_single hu_i,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfn_j : (fun y : Vec3 ↦ fderiv ℝ (fun w ↦ dimlessVel U L u w t i) y (single j 1)) =
          (L / U) • fun y ↦ fderiv ℝ (fun z ↦ u z s i) (L • y) (single j 1) :=
        funext fun y ↦ fderiv_dimlessVel_coord (hu_diff (L • y)) i j
      have hD_diff : DifferentiableAt ℝ
          (fun z ↦ fderiv ℝ (fun w ↦ u w s i) z (single j 1)) (L • x) :=
        ((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu_s).fderiv_right (m := 1)
          (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero (L • x)
      have hlin : HasFDerivAt (fun y : Vec3 ↦ L • y) (L • ContinuousLinearMap.id ℝ Vec3) x :=
        (L • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
      have hhd : HasFDerivAt
          (fun y : Vec3 ↦ fderiv ℝ (fun w ↦ dimlessVel U L u w t i) y (single j 1))
          ((L / U) • (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w s i) z (single j 1)) (L • x) ∘SL
            (L • ContinuousLinearMap.id ℝ Vec3))) x := by
        rw [hfn_j]
        change HasFDerivAt (fun y ↦ (L / U) * ((fun z ↦ fderiv ℝ (fun w ↦ u w s i) z (single j 1)) ∘
          fun y : Vec3 ↦ L • y) y) _ x
        exact (hD_diff.hasFDerivAt.comp x hlin).const_mul (L / U)
      rw [hhd.fderiv]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
        ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul]
      ring
    have hgrad_p : ∇ (fun y ↦ dimlessPress ρ U L p y t) x =
        ((ρ * U ^ 2)⁻¹ * L) • ∇ (fun z ↦ p z s) (L • x) := by
      ext i
      rw [PiLp.smul_apply, smul_eq_mul, grad_apply_eq_fderiv_single,
        grad_apply_eq_fderiv_single]
      have hlin : HasFDerivAt (fun y : Vec3 ↦ L • y) (L • ContinuousLinearMap.id ℝ Vec3) x :=
        (L • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
      have hhd : HasFDerivAt (fun y ↦ dimlessPress ρ U L p y t)
          ((ρ * U ^ 2)⁻¹ • (fderiv ℝ (fun z ↦ p z s) (L • x) ∘SL
            (L • ContinuousLinearMap.id ℝ Vec3))) x := by
        change HasFDerivAt (fun y ↦ (ρ * U ^ 2)⁻¹ * ((fun z ↦ p z s) ∘ fun y : Vec3 ↦ L • y) y) _ x
        exact ((hp_s (L • x)).hasFDerivAt.comp x hlin).const_mul (ρ * U ^ 2)⁻¹
      rw [hhd.fderiv]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
        ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul]
      ring
    refine ⟨hdt_φ.differentiableAt, ?_⟩
    rw [hdt_φ.deriv, hconv, hlap, hgrad_p, inv_one, one_smul, reynoldsNumber_def, smul_smul]
    have hcoeff_visc : (U * L / ν)⁻¹ * (L ^ 2 / U) = (L / U ^ 2) * ν := by
      field_simp [hU.ne', hL.ne', hν.ne']
    have hcoeff_press : (ρ * U ^ 2)⁻¹ * L = (L / U ^ 2) * ρ⁻¹ := by
      field_simp [hρ.ne', hU.ne', hL.ne']
    rw [hcoeff_visc, hcoeff_press, mul_smul, mul_smul, ← smul_add, ← smul_sub, ← smul_neg,
      hns.momentum_eq (L • x) (mem_univ s)]

/-- **Dimensionless vorticity equation (Eq. (`vort-norm1`)).** For $\bm{\theta} = \nabla \times
\bm{\varphi}$ and $\bm{\varGamma} = \frac{1}{2}(\nabla\bm{\varphi} + (\nabla\bm{\varphi})^T)$,
$(\partial_t + \bm{\varphi} \cdot \nabla - \mathrm{Re}^{-1} \Delta)\bm{\theta} =
\bm{\varGamma}\bm{\theta}$. -/
theorem dimless_vorticity_equation {ρ ν U L : ℝ}
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hU : 0 < U) (hL : 0 < L) (hν : 0 < ν)
    (hns : IsClassicalNavierStokes3D ρ ν Set.univ u p) {x : Vec3} {t : ℝ}
    (hu_space : ContDiff ℝ 3 (fun z ↦ u z (charTimeScale L U * t)))
    (hp_space : ContDiff ℝ 2 (fun z ↦ p z (charTimeScale L U * t)))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (L • x, charTimeScale L U * t)) :
    let φ := dimlessVel U L u
    let θ := fun y s ↦ vecCurl (fun z ↦ φ z s) y
    deriv (fun s ↦ θ x s) t +
      spatialConvection (fun y ↦ φ y t) (fun y ↦ θ y t) x -
      (reynoldsNumber U L ν)⁻¹ • Δ (fun y ↦ θ y t) x =
      matVec3 (strainMatrix (fun y ↦ φ y t) x) (θ x t) := by
  intro φ θ
  have hns' := isClassicalNavierStokes3D_dimless hU hL hν hns
  have hlin_space : ContDiff ℝ 3 (fun y : Vec3 ↦ L • y) :=
    (L • ContinuousLinearMap.id ℝ Vec3).contDiff
  have hlin_space2 : ContDiff ℝ 2 (fun y : Vec3 ↦ L • y) := hlin_space.of_le (by norm_num)
  have hφ_space : ContDiff ℝ 3 (fun y ↦ φ y t) :=
    (hu_space.comp hlin_space).const_smul U⁻¹
  have hp_space' : ContDiff ℝ 2 (fun y ↦ dimlessPress ρ U L p y t) :=
    contDiff_const.mul (hp_space.comp hlin_space2)
  have hmap_joint : ContDiff ℝ 2 (fun w : Vec3 × ℝ ↦ (L • w.1, charTimeScale L U * w.2)) :=
    ((L • ContinuousLinearMap.id ℝ Vec3).contDiff.comp contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd)
  have hφ_joint : ContDiffAt ℝ 2 (Function.uncurry φ) (x, t) := by
    have hcomp : Function.uncurry φ =
        fun w : Vec3 × ℝ ↦ U⁻¹ • Function.uncurry u (L • w.1, charTimeScale L U * w.2) := rfl
    rw [hcomp]
    exact (hu_joint.comp (x, t) hmap_joint.contDiffAt).const_smul U⁻¹
  have hvort := vorticity_equation_three hns' (mem_univ t) hφ_space hp_space' hφ_joint
  have hstretch : spatialConvection (fun y ↦ θ y t) (fun y ↦ φ y t) x =
      matVec3 (strainMatrix (fun y ↦ φ y t) x) (θ x t) := by
    rw [← matVec3_velGradMatrix_vecCurl]
    ext i
    rw [spatialConvection_coord_sum, matVec3_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [velGradMatrix_apply, mul_comm]
  ext i
  have hi := congr_arg (fun v : Vec3 ↦ v i) hvort
  have hsi := congr_arg (fun v : Vec3 ↦ v i) hstretch
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi hsi ⊢
  linarith

/-- **Dimensionless enstrophy equation (Eq. (`enstrop2`)).** For $\bm{\theta} = \nabla \times
\bm{\varphi}$ and $\bm{\varGamma} = \frac{1}{2}(\nabla\bm{\varphi} + (\nabla\bm{\varphi})^T)$,
$(\partial_t + \bm{\varphi} \cdot \nabla - \mathrm{Re}^{-1} \Delta)\frac{|\bm{\theta}|^2}{2} =
\bm{\theta} \cdot \bm{\varGamma}\bm{\theta} - \mathrm{Re}^{-1}|\nabla\bm{\theta}|^2$. -/
theorem dimless_enstrophy_equation {ρ ν U L : ℝ}
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hU : 0 < U) (hL : 0 < L) (hν : 0 < ν)
    (hns : IsClassicalNavierStokes3D ρ ν Set.univ u p) {x : Vec3} {t : ℝ}
    (hu_space : ContDiff ℝ 3 (fun z ↦ u z (charTimeScale L U * t)))
    (hp_space : ContDiff ℝ 2 (fun z ↦ p z (charTimeScale L U * t)))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (L • x, charTimeScale L U * t)) :
    let φ := dimlessVel U L u
    let θ := fun y s ↦ vecCurl (fun z ↦ φ z s) y
    deriv (fun s ↦ (1 / 2 : ℝ) * ‖θ x s‖ ^ 2) t +
      ⟪φ x t, ∇ (fun y ↦ (1 / 2 : ℝ) * ‖θ y t‖ ^ 2) x⟫_ℝ -
      (reynoldsNumber U L ν)⁻¹ * Δ (fun y ↦ (1 / 2 : ℝ) * ‖θ y t‖ ^ 2) x =
      vortexStretching (fun y ↦ φ y t) x -
        (reynoldsNumber U L ν)⁻¹ * vecFieldGradNormSq (fun y ↦ θ y t) x := by
  intro φ θ
  have hlin_space : ContDiff ℝ 3 (fun y : Vec3 ↦ L • y) :=
    (L • ContinuousLinearMap.id ℝ Vec3).contDiff
  have hφ_space : ContDiff ℝ 3 (fun y ↦ φ y t) :=
    (hu_space.comp hlin_space).const_smul U⁻¹
  have hθ_space : ContDiff ℝ 2 (fun y ↦ θ y t) := hφ_space.vecCurl (by norm_num)
  have hmap_joint : ContDiff ℝ 2 (fun w : Vec3 × ℝ ↦ (L • w.1, charTimeScale L U * w.2)) :=
    ((L • ContinuousLinearMap.id ℝ Vec3).contDiff.comp contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd)
  have hφ_joint : ContDiffAt ℝ 2 (Function.uncurry φ) (x, t) := by
    have hcomp : Function.uncurry φ =
        fun w : Vec3 × ℝ ↦ U⁻¹ • Function.uncurry u (L • w.1, charTimeScale L U * w.2) := rfl
    rw [hcomp]
    exact (hu_joint.comp (x, t) hmap_joint.contDiffAt).const_smul U⁻¹
  have hθ_time : DifferentiableAt ℝ (fun s ↦ θ x s) t := by
    have hslice : ∀ k i : Fin 3, DifferentiableAt ℝ
        (fun s ↦ fderiv ℝ (fun y ↦ φ y s k) x (single i 1)) t := fun k i ↦ by
      let g : Vec3 × ℝ → ℝ := fun w ↦ Function.uncurry φ w k
      have hg : ContDiffAt ℝ 2 g (x, t) :=
        (proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (x, t) hφ_joint
      have hg_ev : ∀ᶠ w in 𝓝 (x, t), DifferentiableAt ℝ (Function.uncurry φ) w :=
        (hφ_joint.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
      have hgs_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g (x, s) :=
        ((continuousAt_const.prodMk continuousAt_id).eventually hg_ev).mono fun s hs ↦
          (proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp (x, s) hs
      have hfg' : DifferentiableAt ℝ (fderiv ℝ g) (x, t) :=
        (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hev : (fun s ↦ fderiv ℝ (fun y ↦ φ y s k) x (single i 1)) =ᶠ[𝓝 t]
          fun s ↦ fderiv ℝ g (x, s) (single i 1, 0) :=
        hgs_ev.mono fun s hs ↦ by
          have hc := hs.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
          have hfn : g ∘ (fun y : Vec3 ↦ (y, s)) = fun y : Vec3 ↦ φ y s k := rfl
          rw [hfn] at hc; dsimp only; rw [hc.fderiv]; rfl
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ (x, s)) t :=
        (differentiableAt_const x).prodMk differentiableAt_id
      exact (hfg'.clm_apply (differentiableAt_const _)).comp t h2
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.differentiableAt.comp t
      (differentiableAt_pi.mpr fun m ↦ ?_)
    exact (hslice (curlIndexPair m).2 (curlIndexPair m).1).sub
      (hslice (curlIndexPair m).1 (curlIndexPair m).2)
  have hdt : deriv (fun s ↦ (1 / 2 : ℝ) * ‖θ x s‖ ^ 2) t =
      ⟪θ x t, deriv (fun s ↦ θ x s) t⟫_ℝ := by
    have hd := (hθ_time.hasDerivAt.norm_sq).const_mul (1 / 2 : ℝ)
    rw [hd.deriv, real_inner_comm]; ring
  have hgrad_norm : ⟪φ x t, ∇ (fun y ↦ (1 / 2 : ℝ) * ‖θ y t‖ ^ 2) x⟫_ℝ =
      ⟪θ x t, spatialConvection (fun y ↦ φ y t) (fun y ↦ θ y t) x⟫_ℝ := by
    have hnorm_fn : (fun y ↦ (1 / 2 : ℝ) * ‖θ y t‖ ^ 2) =
        fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, (θ y t i) ^ 2 :=
      funext fun y ↦ by rw [norm_sq_vec3_eq_sum]
    have hθ_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ θ y t i) x := fun i ↦
      (proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x (hθ_space.differentiable (by norm_num) x)
    have hhd := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hθ_d i).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, hnorm_fn,
      hhd.fderiv, spatialConvection_coord_sum]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlap_norm : Δ (fun y ↦ (1 / 2 : ℝ) * ‖θ y t‖ ^ 2) x =
      vecFieldGradNormSq (fun y ↦ θ y t) x + ⟪θ x t, Δ (fun y ↦ θ y t) x⟫_ℝ := by
    have hmul : Δ (fun y ↦ (1 / 2 : ℝ) * ‖θ y t‖ ^ 2) x =
        (1 / 2 : ℝ) * Δ (fun y ↦ ‖θ y t‖ ^ 2) x := by
      rw [contDiffAt_const.laplacian_fun_mul (hθ_space.norm_sq ℝ).contDiffAt,
        show ∇ (fun _ : Vec3 ↦ (1 / 2 : ℝ)) x = 0 by simp [gradient],
        show Δ (fun _ : Vec3 ↦ (1 / 2 : ℝ)) x = 0 by
          rw [TauCeti.laplacian_eq_traceL, fderiv_fun_const]; simp,
        inner_zero_left, mul_zero, add_zero, mul_zero, add_zero]
    let b := basisFun (Fin 3) ℝ
    rw [hmul, (hθ_space.contDiffAt (x := x)).laplacian_norm_sq b]
    have hsum_eq : (∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ θ y t) x (b i)‖ ^ 2) =
        vecFieldGradNormSq (fun y ↦ θ y t) x := by
      rw [vecFieldGradNormSq_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show b k = single k (1 : ℝ) by simp [b], norm_sq_vec3_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfi : fderiv ℝ (fun y ↦ θ y t i) x (single k 1) =
          (fderiv ℝ (fun y ↦ θ y t) x (single k 1)) i := by
        have hcomp : (fun y ↦ θ y t i) = (proj i : Vec3 →L[ℝ] ℝ) ∘ (fun y ↦ θ y t) := rfl
        rw [hcomp, fderiv_comp x (proj i : Vec3 →L[ℝ] ℝ).differentiableAt
          (hθ_space.differentiable (by norm_num) x), (proj i : Vec3 →L[ℝ] ℝ).fderiv]; rfl
      rw [hfi]
    rw [hsum_eq, real_inner_comm]; ring
  have hvort := dimless_vorticity_equation hU hL hν hns hu_space hp_space hu_joint
  have hinner := congr_arg (fun v : Vec3 ↦ ⟪θ x t, v⟫_ℝ) hvort
  dsimp only at hinner
  rw [inner_sub_right, inner_add_right, inner_smul_right, ← vortexStretching_apply] at hinner
  rw [hdt, hgrad_norm, hlap_norm]
  linarith

end DimensionlessRescaling

/-! ### 2. Constant-velocity fundamental solutions $\Gamma_\pm$ -/

section ConstantVelocityFundamentalSolution

/-- Constant unit-component drift vector $(1, 1, 1) \in \mathbb{R}^3$. -/
def driftOneVec : Vec3 := WithLp.toLp 2 ![1, 1, 1]
lemma driftOneVec_def : driftOneVec = WithLp.toLp 2 ![1, 1, 1] := rfl
@[simp, grind =] lemma driftOneVec_apply (i : Fin 3) : driftOneVec i = 1 := by
  fin_cases i <;> rfl

/-- Fundamental solution $\Gamma_\pm(\xi, t, x) = \sigma^3 (2\pi t)^{-3/2}
\exp\left(-\frac{|\sigma(x - \xi) \mp \sigma t (1, 1, 1)|^2}{2t}\right)$ associated with the
constant-velocity operator $\frac{1}{\mathrm{Re}}\Delta \pm \nabla$, where $\sigma =
\sqrt{\mathrm{Re}/2}$ and `sign` encodes $\pm 1$. -/
def constVelFundamentalSol (sign σ : ℝ) (ξ : Vec3) (t : ℝ) (x : Vec3) : ℝ :=
  σ ^ 3 * (1 / (2 * Real.pi * t)) ^ ((3 : ℝ) / 2) *
    Real.exp (-‖σ • (x - ξ) - (sign * σ * t) • driftOneVec‖ ^ 2 / (2 * t))
lemma constVelFundamentalSol_def (sign σ : ℝ) (ξ : Vec3) (t : ℝ) (x : Vec3) :
    constVelFundamentalSol sign σ ξ t x =
      σ ^ 3 * (1 / (2 * Real.pi * t)) ^ ((3 : ℝ) / 2) *
        Real.exp (-‖σ • (x - ξ) - (sign * σ * t) • driftOneVec‖ ^ 2 / (2 * t)) := rfl
@[simp, grind =] lemma constVelFundamentalSol_apply (sign σ : ℝ) (ξ : Vec3) (t : ℝ) (x : Vec3) :
    constVelFundamentalSol sign σ ξ t x =
      σ ^ 3 * (1 / (2 * Real.pi * t)) ^ ((3 : ℝ) / 2) *
        Real.exp (-‖σ • (x - ξ) - (sign * σ * t) • driftOneVec‖ ^ 2 / (2 * t)) := rfl

/-- Strict positivity $\Gamma_\pm(\xi, t, x) > 0$ for $\sigma > 0$ and $t > 0$. -/
theorem constVelFundamentalSol_pos {sign σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (ξ x : Vec3) :
    0 < constVelFundamentalSol sign σ ξ t x := by
  rw [constVelFundamentalSol_def]
  have hpi : 0 < 1 / (2 * Real.pi * t) := by positivity
  exact mul_pos (mul_pos (pow_pos hσ 3) (Real.rpow_pos_of_pos hpi _)) (Real.exp_pos _)

/-- Three-dimensional coordinate-product factorization of $\Gamma_\pm(\xi, t, x)$ for $t > 0$. -/
theorem constVelFundamentalSol_factor {sign σ t : ℝ} (ht : 0 < t) (ξ x : Vec3) :
    constVelFundamentalSol sign σ ξ t x =
      ∏ i : Fin 3, (σ * Real.sqrt (1 / (2 * Real.pi * t)) *
        Real.exp (-(σ * (x i - ξ i) - sign * σ * t) ^ 2 / (2 * t))) := by
  have ha : 0 ≤ 1 / (2 * Real.pi * t) := by positivity
  have hrpow : (1 / (2 * Real.pi * t)) ^ ((3 : ℝ) / 2) =
      (Real.sqrt (1 / (2 * Real.pi * t))) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hnorm : ‖σ • (x - ξ) - (sign * σ * t) • driftOneVec‖ ^ 2 =
      ∑ i : Fin 3, (σ * (x i - ξ i) - sign * σ * t) ^ 2 := by
    rw [norm_sq_vec3_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [driftOneVec_apply, smul_eq_mul]
  rw [constVelFundamentalSol_def, hrpow, hnorm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  congr 2
  simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]

/-- Unit 3D spatial Gaussian integral $\int_{\mathbb{R}^3} \Gamma_\pm(\xi, t, x)\,dx = 1$ for
$\sigma > 0$ and $t > 0$. -/
theorem integral_constVelFundamentalSol_eq_one {sign σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (ξ : Vec3) :
    ∫ x : Vec3, constVelFundamentalSol sign σ ξ t x = 1 := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  rw [← hmp.integral_comp' (fun x : Vec3 ↦ constVelFundamentalSol sign σ ξ t x)]
  simp_rw [constVelFundamentalSol_factor ht]
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : Fin 3) (y : ℝ) ↦
    σ * Real.sqrt (1 / (2 * Real.pi * t)) *
      Real.exp (-(σ * (y - ξ i) - sign * σ * t) ^ 2 / (2 * t)))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [integral_const_mul]
  have hshift : (∫ y : ℝ, Real.exp (-(σ * (y - ξ i) - sign * σ * t) ^ 2 / (2 * t))) =
      ∫ z : ℝ, Real.exp (-(σ ^ 2 / (2 * t)) * z ^ 2) := by
    have heq : (fun y : ℝ ↦ Real.exp (-(σ * (y - ξ i) - sign * σ * t) ^ 2 / (2 * t))) =
        fun y : ℝ ↦ Real.exp (-(σ ^ 2 / (2 * t)) * (y - (ξ i + sign * t)) ^ 2) :=
      funext fun y ↦ by congr 1; ring
    rw [heq, integral_sub_right_eq_self
      (fun z : ℝ ↦ Real.exp (-(σ ^ 2 / (2 * t)) * z ^ 2)) (ξ i + sign * t)]
  rw [hshift, integral_gaussian (σ ^ 2 / (2 * t))]
  have h1 : Real.sqrt (1 / (2 * Real.pi * t)) = (Real.sqrt (2 * Real.pi * t))⁻¹ := by
    rw [one_div, Real.sqrt_inv]
  have h2 : Real.sqrt (Real.pi / (σ ^ 2 / (2 * t))) = Real.sqrt (2 * Real.pi * t) / σ := by
    have hdiv : Real.pi / (σ ^ 2 / (2 * t)) = (2 * Real.pi * t) / σ ^ 2 := by
      field_simp [hσ.ne', ht.ne']
    rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
  rw [h1, h2]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * t)).ne']

private def heatKernel1D (sign σ ξ₀ s z : ℝ) : ℝ :=
  σ * Real.sqrt (1 / (2 * Real.pi * s)) *
    Real.exp (-(σ * (z - ξ₀) - sign * σ * s) ^ 2 / (2 * s))

private lemma heatKernel1D_pde {sign σ ξ₀ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (z : ℝ) :
    deriv (fun s ↦ heatKernel1D sign σ ξ₀ s z) t +
      sign * deriv (fun y ↦ heatKernel1D sign σ ξ₀ t y) z -
      (2 * σ ^ 2)⁻¹ * deriv (deriv (fun y ↦ heatKernel1D sign σ ξ₀ t y)) z = 0 := by
  let c : ℝ := σ * (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  let w : ℝ → ℝ → ℝ := fun y s ↦ σ * (y - ξ₀) - sign * σ * s
  have hform : ∀ (y : ℝ) {s : ℝ}, 0 < s →
      heatKernel1D sign σ ξ₀ s y = c * s ^ (-(1 / 2 : ℝ)) * Real.exp (-w y s ^ 2 / (2 * s)) := by
    intro y s hs
    simp only [heatKernel1D, c, w]
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity),
      Real.mul_rpow (by positivity) hs.le, mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_neg hs.le]
    ring
  have hdt : deriv (fun s ↦ heatKernel1D sign σ ξ₀ s z) t =
      heatKernel1D sign σ ξ₀ t z *
        (-(1 / (2 * t)) + w z t ^ 2 / (2 * t ^ 2) + (sign * σ / t) * w z t) := by
    have hev : (fun s ↦ heatKernel1D sign σ ξ₀ s z) =ᶠ[𝓝 t]
        fun s ↦ c * s ^ (-(1 / 2 : ℝ)) * Real.exp (-w z s ^ 2 / (2 * s)) :=
      (eventually_gt_nhds ht).mono fun s hs ↦ hform z hs
    have hwd : HasDerivAt (fun s ↦ w z s) (-sign * σ) t := by
      simpa [w] using ((hasDerivAt_id t).const_mul (sign * σ)).const_sub (σ * (z - ξ₀))
    have hnum : HasDerivAt (fun s ↦ -w z s ^ 2) (-(2 * w z t * (-sign * σ))) t := by
      simpa using (hwd.pow 2).fun_neg
    have hden : HasDerivAt (fun s ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hpow_d : HasDerivAt (fun s ↦ c * s ^ (-(1 / 2 : ℝ)))
        (c * ((-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1))) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul c)
    have hd := hpow_d.fun_mul (hnum.fun_div hden (by positivity)).exp
    rw [hev.deriv_eq, hd.deriv, hform z ht]
    have ht_pow : t ^ (-(1 / 2 : ℝ) - 1) = t ^ (-(1 / 2 : ℝ)) * t⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
    rw [ht_pow]; field_simp [ht.ne']; ring
  have hdx1 : ∀ y : ℝ, deriv (fun r ↦ heatKernel1D sign σ ξ₀ t r) y =
      (c * t ^ (-(1 / 2 : ℝ))) * (-(σ / t) * w y t) * Real.exp (-w y t ^ 2 / (2 * t)) := by
    intro y
    have hfn : (fun r ↦ heatKernel1D sign σ ξ₀ t r) =
        fun r ↦ (c * t ^ (-(1 / 2 : ℝ))) * Real.exp (-w r t ^ 2 / (2 * t)) :=
      funext fun r ↦ hform r ht
    have hwd : HasDerivAt (fun r ↦ w r t) σ y := by
      simpa [w] using (((hasDerivAt_id y).sub_const ξ₀).const_mul σ).sub_const (sign * σ * t)
    have hq : HasDerivAt (fun r ↦ -w r t ^ 2 / (2 * t)) (-(σ / t) * w y t) y := by
      convert (hwd.pow 2).fun_neg.div_const (2 * t) using 1
      field_simp [ht.ne']; ring
    rw [hfn, (hq.exp.const_mul (c * t ^ (-(1 / 2 : ℝ)))).deriv]; ring
  have hdx2 : deriv (deriv (fun y ↦ heatKernel1D sign σ ξ₀ t y)) z =
      heatKernel1D sign σ ξ₀ t z * (-σ ^ 2 / t + (σ / t * w z t) ^ 2) := by
    have hfn : deriv (fun y ↦ heatKernel1D sign σ ξ₀ t y) =
        fun y ↦ ((c * t ^ (-(1 / 2 : ℝ))) * (-(σ / t) * w y t)) *
          Real.exp (-w y t ^ 2 / (2 * t)) := funext hdx1
    have hwd : HasDerivAt (fun y ↦ w y t) σ z := by
      simpa [w] using (((hasDerivAt_id z).sub_const ξ₀).const_mul σ).sub_const (sign * σ * t)
    have hq : HasDerivAt (fun y ↦ -w y t ^ 2 / (2 * t)) (-(σ / t) * w z t) z := by
      convert (hwd.pow 2).fun_neg.div_const (2 * t) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hd := ((hwd.const_mul (-(σ / t))).const_mul (c * t ^ (-(1 / 2 : ℝ)))).fun_mul hq.exp
    rw [hfn, hd.deriv, hform z ht]; field_simp [ht.ne']
  rw [hdt, hdx1 z, hdx2, hform z ht]
  field_simp [hσ.ne', ht.ne']; ring

/-- **Advection–diffusion PDE for $\Gamma_\pm$.** For $\sigma > 0$, $t > 0$, and $\mathrm{sign}
\in \mathbb{R}$ (in particular $\mathrm{sign} = \pm 1$), $\Gamma_\pm(\xi, t, x)$ satisfies
$\partial_t \Gamma_\pm + \mathrm{sign}\,(1, 1, 1) \cdot \nabla_x \Gamma_\pm -
(2\sigma^2)^{-1} \Delta_x \Gamma_\pm = 0$. -/
theorem constVelFundamentalSol_pde {sign σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (ξ x : Vec3) :
    deriv (fun s ↦ constVelFundamentalSol sign σ ξ s x) t +
      sign * ⟪driftOneVec,
        ∇ (fun y ↦ constVelFundamentalSol sign σ ξ t y) x⟫_ℝ -
      (2 * σ ^ 2)⁻¹ * Δ (fun y ↦ constVelFundamentalSol sign σ ξ t y) x = 0 := by
  let g : Fin 3 → ℝ → ℝ → ℝ := fun i y s ↦ heatKernel1D sign σ (ξ i) s y
  have hprod : ∀ (y : Vec3) {s : ℝ}, 0 < s →
      constVelFundamentalSol sign σ ξ s y = g 0 (y 0) s * g 1 (y 1) s * g 2 (y 2) s :=
    fun y {s} hs ↦ (constVelFundamentalSol_factor hs ξ y).trans (Fin.prod_univ_three _)
  have hdiff_s : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ g i (x i) s) t := fun i ↦ by
    have hev : (fun s ↦ g i (x i) s) =ᶠ[𝓝 t] fun s ↦
        σ * (1 / (2 * Real.pi * s)) ^ (1 / 2 : ℝ) *
          Real.exp (-(σ * (x i - ξ i) - sign * σ * s) ^ 2 / (2 * s)) :=
      (eventually_gt_nhds ht).mono fun s _ ↦ by simp [g, heatKernel1D, Real.sqrt_eq_rpow]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ 1 / (2 * Real.pi * s)) t :=
      (differentiableAt_const (1 : ℝ)).div ((differentiableAt_const _).mul differentiableAt_id)
        (by positivity)
    have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ -(σ * (x i - ξ i) - sign * σ * s) ^ 2 / (2 * s)) t :=
      (((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).pow
        2).neg.div ((differentiableAt_const _).mul differentiableAt_id) (by positivity)
    exact ((differentiableAt_const σ).mul (h1.rpow_const (Or.inl (by positivity)))).mul h2.exp
  have hcd_y : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun z ↦ g i z t) := fun i ↦
    contDiff_const.mul
      ((((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const).pow
        2).neg.div_const _).exp
  have hdt : deriv (fun s ↦ constVelFundamentalSol sign σ ξ s x) t =
      deriv (fun s ↦ g 0 (x 0) s) t * g 1 (x 1) t * g 2 (x 2) t +
      g 0 (x 0) t * deriv (fun s ↦ g 1 (x 1) s) t * g 2 (x 2) t +
      g 0 (x 0) t * g 1 (x 1) t * deriv (fun s ↦ g 2 (x 2) s) t := by
    have hev : (fun s ↦ constVelFundamentalSol sign σ ξ s x) =ᶠ[𝓝 t]
        fun s ↦ g 0 (x 0) s * g 1 (x 1) s * g 2 (x 2) s :=
      (eventually_gt_nhds ht).mono fun s hs ↦ hprod x hs
    have hd : HasDerivAt (fun s ↦ g 0 (x 0) s * g 1 (x 1) s * g 2 (x 2) s) _ t :=
      (((hdiff_s 0).hasDerivAt.mul (hdiff_s 1).hasDerivAt).mul (hdiff_s 2).hasDerivAt)
    rw [hev.deriv_eq, hd.deriv]; simp only [Pi.mul_apply]; ring
  have hchain_i : ∀ (i : Fin 3) (φ : ℝ → ℝ) (y : Vec3), ContDiff ℝ ⊤ φ →
      HasFDerivAt (fun z : Vec3 ↦ φ (z i)) (deriv φ (y i) • (proj i : Vec3 →L[ℝ] ℝ)) y := by
    intro i φ y hφ
    have h1 : HasFDerivAt φ
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (y i))) (y i) :=
      (hφ.differentiable (by simp) (y i)).hasDerivAt.hasFDerivAt
    have hcomp : (fun z : Vec3 ↦ φ (z i)) = φ ∘ (proj i : Vec3 →L[ℝ] ℝ) := rfl
    rw [hcomp]
    refine (h1.comp y (proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
    ext v; simp [mul_comm]
  have hf_hd : ∀ (i : Fin 3) (y : Vec3),
      HasFDerivAt (fun z : Vec3 ↦ g i (z i) t)
        (deriv (fun r ↦ g i r t) (y i) • (proj i : Vec3 →L[ℝ] ℝ)) y :=
    fun i y ↦ hchain_i i (fun r ↦ g i r t) y (hcd_y i)
  have hgrad_v : ∀ (y v : Vec3),
      fderiv ℝ (fun z ↦ constVelFundamentalSol sign σ ξ t z) y v =
        deriv (fun r ↦ g 0 r t) (y 0) * v 0 * g 1 (y 1) t * g 2 (y 2) t +
        g 0 (y 0) t * (deriv (fun r ↦ g 1 r t) (y 1) * v 1) * g 2 (y 2) t +
        g 0 (y 0) t * g 1 (y 1) t * (deriv (fun r ↦ g 2 r t) (y 2) * v 2) := by
    intro y v
    have hfn : (fun z ↦ constVelFundamentalSol sign σ ξ t z) =
        fun z ↦ g 0 (z 0) t * g 1 (z 1) t * g 2 (z 2) t := funext fun z ↦ hprod z ht
    have hfd : HasFDerivAt (fun z ↦ g 0 (z 0) t * g 1 (z 1) t * g 2 (z 2) t) _ y :=
      (((hf_hd 0 y).mul (hf_hd 1 y)).mul (hf_hd 2 y))
    rw [hfn, hfd.fderiv]
    simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
  have hgrad : ⟪driftOneVec, ∇ (fun y ↦ constVelFundamentalSol sign σ ξ t y) x⟫_ℝ =
      deriv (fun r ↦ g 0 r t) (x 0) * g 1 (x 1) t * g 2 (x 2) t +
      g 0 (x 0) t * deriv (fun r ↦ g 1 r t) (x 1) * g 2 (x 2) t +
      g 0 (x 0) t * g 1 (x 1) t * deriv (fun r ↦ g 2 r t) (x 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [driftOneVec_apply, RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single,
      hgrad_v, PiLp.single_apply]
    norm_num
  have hlap : Δ (fun y ↦ constVelFundamentalSol sign σ ξ t y) x =
      deriv (deriv (fun r ↦ g 0 r t)) (x 0) * g 1 (x 1) t * g 2 (x 2) t +
      g 0 (x 0) t * deriv (deriv (fun r ↦ g 1 r t)) (x 1) * g 2 (x 2) t +
      g 0 (x 0) t * g 1 (x 1) t * deriv (deriv (fun r ↦ g 2 r t)) (x 2) := by
    have hg_cd : ContDiff ℝ 2 (fun y ↦ constVelFundamentalSol sign σ ξ t y) := by
      have hfn : (fun y ↦ constVelFundamentalSol sign σ ξ t y) =
          fun y ↦ g 0 (y 0) t * g 1 (y 1) t * g 2 (y 2) t := funext fun y ↦ hprod y ht
      rw [hfn]
      exact ((((hcd_y 0).comp (proj 0 : Vec3 →L[ℝ] ℝ).contDiff).mul
        ((hcd_y 1).comp (proj 1 : Vec3 →L[ℝ] ℝ).contDiff)).mul
        ((hcd_y 2).comp (proj 2 : Vec3 →L[ℝ] ℝ).contDiff)).of_le le_top
    have hd_hd : ∀ (i : Fin 3) (y : Vec3),
        HasFDerivAt (fun z : Vec3 ↦ deriv (fun r ↦ g i r t) (z i))
          (deriv (deriv (fun r ↦ g i r t)) (y i) • (proj i : Vec3 →L[ℝ] ℝ)) y :=
      fun i y ↦ hchain_i i (deriv (fun r ↦ g i r t)) y
        (((hcd_y i).fderiv_right (m := ⊤) le_top).clm_apply contDiff_const)
    have h0 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ constVelFundamentalSol sign σ ξ t z) y
        (single 0 1)) x (single 0 1) =
        deriv (deriv (fun r ↦ g 0 r t)) (x 0) * g 1 (x 1) t * g 2 (x 2) t := by
      have h1 : (fun y ↦ fderiv ℝ (fun z ↦ constVelFundamentalSol sign σ ξ t z) y (single 0 1)) =
          fun y ↦ deriv (fun r ↦ g 0 r t) (y 0) * g 1 (y 1) t * g 2 (y 2) t := by
        ext y; rw [hgrad_v]; simp
      have hfd : HasFDerivAt
          (fun y ↦ deriv (fun r ↦ g 0 r t) (y 0) * g 1 (y 1) t * g 2 (y 2) t) _ x :=
        (((hd_hd 0 x).mul (hf_hd 1 x)).mul (hf_hd 2 x))
      rw [h1, hfd.fderiv]
      simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
      norm_num; ring
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ constVelFundamentalSol sign σ ξ t z) y
        (single 1 1)) x (single 1 1) =
        g 0 (x 0) t * deriv (deriv (fun r ↦ g 1 r t)) (x 1) * g 2 (x 2) t := by
      have hfn1 : (fun y ↦ fderiv ℝ (fun z ↦ constVelFundamentalSol sign σ ξ t z) y (single 1 1)) =
          fun y ↦ g 0 (y 0) t * deriv (fun r ↦ g 1 r t) (y 1) * g 2 (y 2) t := by
        ext y; rw [hgrad_v]; simp
      have hfd : HasFDerivAt
          (fun y ↦ g 0 (y 0) t * deriv (fun r ↦ g 1 r t) (y 1) * g 2 (y 2) t) _ x :=
        (((hf_hd 0 x).mul (hd_hd 1 x)).mul (hf_hd 2 x))
      rw [hfn1, hfd.fderiv]
      simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
      norm_num; ring
    have h2 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ constVelFundamentalSol sign σ ξ t z) y
        (single 2 1)) x (single 2 1) =
        g 0 (x 0) t * g 1 (x 1) t * deriv (deriv (fun r ↦ g 2 r t)) (x 2) := by
      have hfn2 : (fun y ↦ fderiv ℝ (fun z ↦ constVelFundamentalSol sign σ ξ t z) y (single 2 1)) =
          fun y ↦ g 0 (y 0) t * g 1 (y 1) t * deriv (fun r ↦ g 2 r t) (y 2) := by
        ext y; rw [hgrad_v]; simp
      have hfd : HasFDerivAt
          (fun y ↦ g 0 (y 0) t * g 1 (y 1) t * deriv (fun r ↦ g 2 r t) (y 2)) _ x :=
        (((hf_hd 0 x).mul (hf_hd 1 x)).mul (hd_hd 2 x))
      rw [hfn2, hfd.fderiv]
      simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
      norm_num
    rw [laplacian_eq_sum_fderiv_single hg_cd.contDiffAt, Fin.sum_univ_three, h0, h1, h2]
  rw [hdt, hgrad, hlap]
  have hp0 := heatKernel1D_pde (sign := sign) (ξ₀ := ξ 0) hσ ht (x 0)
  have hp1 := heatKernel1D_pde (sign := sign) (ξ₀ := ξ 1) hσ ht (x 1)
  have hp2 := heatKernel1D_pde (sign := sign) (ξ₀ := ξ 2) hσ ht (x 2)
  calc _ = (deriv (fun s ↦ g 0 (x 0) s) t + sign * deriv (fun r ↦ g 0 r t) (x 0) -
          (2 * σ ^ 2)⁻¹ * deriv (deriv (fun r ↦ g 0 r t)) (x 0)) * g 1 (x 1) t * g 2 (x 2) t +
        g 0 (x 0) t * (deriv (fun s ↦ g 1 (x 1) s) t + sign * deriv (fun r ↦ g 1 r t) (x 1) -
          (2 * σ ^ 2)⁻¹ * deriv (deriv (fun r ↦ g 1 r t)) (x 1)) * g 2 (x 2) t +
        g 0 (x 0) t * g 1 (x 1) t * (deriv (fun s ↦ g 2 (x 2) s) t +
          sign * deriv (fun r ↦ g 2 r t) (x 2) -
          (2 * σ ^ 2)⁻¹ * deriv (deriv (fun r ↦ g 2 r t)) (x 2)) := by ring
    _ = 0 := by rw [hp0, hp1, hp2]; ring

end ConstantVelocityFundamentalSolution

end Papers.arxiv_2101_00375
end
