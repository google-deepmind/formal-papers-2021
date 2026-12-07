module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bruna, M. Burger, A. Esposito, S. M.
   Schulz, "Phase Separation in Systems of Interacting Active Brownian Particles",
   arXiv:2110.07054 (v4), https://arxiv.org/abs/2110.07054. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07054.HardSphereAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Macroscopic Moment Hierarchy and Non-Closure for Model 3

This module derives the macroscopic moment equations for the spatial density `ρ` and polarisation
`p` from `unrescaledModel3RHS`, and proves the explicit moment-hierarchy non-closure theorem via
`C^∞` strictly positive densities sharing `(ρ, p)` with distinct second-moment tensors `P` for
*Phase Separation in Systems of Interacting Active Brownian Particles* (`arXiv:2110.07054v4`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.integral_unrescaledModel3RHS`: macroscopic equation for the spatial
  density `ρ`.
* `Papers.arxiv_2110_07054.integral_unrescaledModel3RHS_mul_orientationVec`: macroscopic equation
  for the polarisation `p`.
* `Papers.arxiv_2110_07054.moment_hierarchy_non_closure`: explicit `C^∞` positive counterexample
  demonstrating non-closure of the `(ρ, p)` moment hierarchy.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`, Section 2.3):
  `\label{model4_rho}`, and the moment non-closure remark.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter Gradient InnerProductSpace MeasureTheory Real Set Topology
open TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Moment hierarchy (`ρ`, `p`, `P`) and non-closure of Model 3 -/

private def model3AdvFlux (φ : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) : Vec2 :=
  (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2 + (φ * f η) • polarisation f η.1

private def model3DiffFlux (φ : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) : Vec2 :=
  (1 - φ * spaceDensity f η.1) • phaseGradX f η +
    (3 * φ * f η) • spatialGrad (spaceDensity f) η.1

private lemma model3Flux_reg (φ : ℝ) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    (∀ i : Fin 2, Continuous fun η : PhaseTorus ↦ (model3AdvFlux φ f η).ofLp i) ∧
    (∀ (i : Fin 2) (θ : AngleCircle),
      ContDiff ℝ 1 (torusLift fun y ↦ (model3AdvFlux φ f (y, θ)).ofLp i)) ∧
    (∀ i : Fin 2, Continuous fun η : PhaseTorus ↦
      torusPartDeriv (fun y ↦ (model3AdvFlux φ f (y, η.2)).ofLp i) i η.1) ∧
    (∀ i : Fin 2, Continuous fun η : PhaseTorus ↦ (model3DiffFlux φ f η).ofLp i) ∧
    (∀ (i : Fin 2) (θ : AngleCircle),
      ContDiff ℝ 1 (torusLift fun y ↦ (model3DiffFlux φ f (y, θ)).ofLp i)) ∧
    (∀ i : Fin 2, Continuous fun η : PhaseTorus ↦
      torusPartDeriv (fun y ↦ (model3DiffFlux φ f (y, η.2)).ofLp i) i η.1) := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hf_c := hf1.continuous
  have hρ_cd1 : ContDiff ℝ 1 (torusLift (spaceDensity f)) :=
    (isSmoothSpatial_iff 1 _).mp ((isSmoothSpatial_two_spaceDensity hf).of_le one_le_two)
  have hρ_c := continuous_of_contDiff_torusLift hρ_cd1
  have hgρ_cd := fun i ↦ contDiff_torusLift_grad_rho hf i
  have hgρ_c := fun i ↦ continuous_of_contDiff_torusLift (hgρ_cd i)
  have hgρ'_c := fun i ↦ continuous_torusPartDeriv (hgρ_cd i) i
  have hp_cd := fun i ↦ contDiff_torusLift_polarisation_coord (n := 1) hf1 i
  have hp_c := fun i ↦ continuous_of_contDiff_torusLift (hp_cd i)
  have hp'_c := fun i ↦ continuous_torusPartDeriv (hp_cd i) i
  have hgf_c := fun i ↦ continuous_phaseGradX_coord hf1 i
  have h1m : ContDiff ℝ 1 (torusLift fun y ↦ 1 - φ * spaceDensity f y) :=
    torusLift_contDiff_sub (torusLift_contDiff_const 1) (torusLift_contDiff_const_mul φ hρ_cd1)
  have h1m_d : ∀ (i : Fin 2) (y : SpatialTorus),
      torusPartDeriv (fun z ↦ 1 - φ * spaceDensity f z) i y =
        -φ * (spatialGrad (spaceDensity f) y).ofLp i := fun i y ↦ by
    rw [torusPartDeriv_sub_eq (torusLift_contDiff_const 1) (torusLift_contDiff_const_mul φ hρ_cd1),
      torusPartDeriv_apply (g := fun _ ↦ 1), deriv_const', torusPartDeriv_const_mul_eq,
      spatialGrad_apply_coord]; ring
  refine ⟨fun i ↦ ?_, fun i θ ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i θ ↦ ?_, fun i ↦ ?_⟩
  · rw [show (fun η : PhaseTorus ↦ (model3AdvFlux φ f η).ofLp i) = fun η ↦
        f η * (1 - φ * spaceDensity f η.1) * (orientationVec η.2).ofLp i +
          φ * f η * (polarisation f η.1).ofLp i from funext fun _ ↦ by simp [model3AdvFlux]]
    exact ((hf_c.mul (continuous_const.sub (continuous_const.mul (hρ_c.comp continuous_fst)))).mul
      ((continuous_orientationVec_coord i).comp continuous_snd)).add
      ((continuous_const.mul hf_c).mul ((hp_c i).comp continuous_fst))
  · rw [show (fun y ↦ (model3AdvFlux φ f (y, θ)).ofLp i) = fun y ↦
        (f (y, θ) * (1 - φ * spaceDensity f y)) * (orientationVec θ).ofLp i +
          (φ * f (y, θ)) * (polarisation f y).ofLp i from funext fun _ ↦ by simp [model3AdvFlux]]
    exact torusLift_contDiff_add
      (torusLift_contDiff_mul (torusLift_contDiff_mul (contDiff_torusLift_slice hf1 θ) h1m)
        (torusLift_contDiff_const _))
      (torusLift_contDiff_mul (torusLift_contDiff_const_mul φ (contDiff_torusLift_slice hf1 θ))
        (hp_cd i))
  · rw [show (fun η : PhaseTorus ↦
          torusPartDeriv (fun y ↦ (model3AdvFlux φ f (y, η.2)).ofLp i) i η.1) = fun η ↦
        ((phaseGradX f η).ofLp i * (1 - φ * spaceDensity f η.1) +
          f η * (-φ * (spatialGrad (spaceDensity f) η.1).ofLp i)) * (orientationVec η.2).ofLp i +
        (φ * (phaseGradX f η).ofLp i * (polarisation f η.1).ofLp i +
          (φ * f η) * torusPartDeriv (fun y ↦ (polarisation f y).ofLp i) i η.1) from by
      ext η; have hs := contDiff_torusLift_slice hf1 η.2
      rw [show (fun y : SpatialTorus ↦ (model3AdvFlux φ f (y, η.2)).ofLp i) = fun y ↦
          (f (y, η.2) * (1 - φ * spaceDensity f y)) * (orientationVec η.2).ofLp i +
            (φ * f (y, η.2)) * (polarisation f y).ofLp i from
          funext fun _ ↦ by simp [model3AdvFlux],
        torusPartDeriv_add_eq
          (torusLift_contDiff_mul (torusLift_contDiff_mul hs h1m) (torusLift_contDiff_const _))
          (torusLift_contDiff_mul (torusLift_contDiff_const_mul φ hs) (hp_cd i)),
        torusPartDeriv_mul_const_eq, torusPartDeriv_mul hs h1m, h1m_d,
        ← phaseGradX_apply_coord f η i,
        torusPartDeriv_mul (torusLift_contDiff_const_mul φ hs) (hp_cd i),
        torusPartDeriv_const_mul_eq, ← phaseGradX_apply_coord f η i]]
    exact ((((hgf_c i).mul (continuous_const.sub (continuous_const.mul
      (hρ_c.comp continuous_fst)))).add
      (hf_c.mul (continuous_const.mul ((hgρ_c i).comp continuous_fst)))).mul
      ((continuous_orientationVec_coord i).comp continuous_snd)).add
      (((continuous_const.mul (hgf_c i)).mul ((hp_c i).comp continuous_fst)).add
        ((continuous_const.mul hf_c).mul ((hp'_c i).comp continuous_fst)))
  · rw [show (fun η : PhaseTorus ↦ (model3DiffFlux φ f η).ofLp i) = fun η ↦
        (1 - φ * spaceDensity f η.1) * (phaseGradX f η).ofLp i +
          (3 * φ * f η) * (spatialGrad (spaceDensity f) η.1).ofLp i from
      funext fun _ ↦ by simp [model3DiffFlux]]
    exact ((continuous_const.sub (continuous_const.mul (hρ_c.comp continuous_fst))).mul
      (hgf_c i)).add ((continuous_const.mul hf_c).mul ((hgρ_c i).comp continuous_fst))
  · rw [show (fun y ↦ (model3DiffFlux φ f (y, θ)).ofLp i) = fun y ↦
        (1 - φ * spaceDensity f y) * (phaseGradX f (y, θ)).ofLp i +
          (3 * φ * f (y, θ)) * (spatialGrad (spaceDensity f) y).ofLp i from
      funext fun _ ↦ by simp [model3DiffFlux]]
    exact torusLift_contDiff_add
      (torusLift_contDiff_mul h1m (contDiff_torusLift_grad_slice hf θ i))
      (torusLift_contDiff_mul
        (torusLift_contDiff_const_mul (3 * φ) (contDiff_torusLift_slice hf1 θ)) (hgρ_cd i))
  · rw [show (fun η : PhaseTorus ↦
          torusPartDeriv (fun y ↦ (model3DiffFlux φ f (y, η.2)).ofLp i) i η.1) = fun η ↦
        ((-φ * (spatialGrad (spaceDensity f) η.1).ofLp i) * (phaseGradX f η).ofLp i +
          (1 - φ * spaceDensity f η.1) *
            torusPartDeriv (fun y ↦ (phaseGradX f (y, η.2)).ofLp i) i η.1) +
        ((3 * φ * (phaseGradX f η).ofLp i) * (spatialGrad (spaceDensity f) η.1).ofLp i +
          (3 * φ * f η) *
            torusPartDeriv (fun y ↦ (spatialGrad (spaceDensity f) y).ofLp i) i η.1)
      from by
      ext η
      have h3f := torusLift_contDiff_const_mul (3 * φ) (contDiff_torusLift_slice hf1 η.2)
      have hgf := contDiff_torusLift_grad_slice hf η.2 i
      rw [show (fun y : SpatialTorus ↦ (model3DiffFlux φ f (y, η.2)).ofLp i) = fun y ↦
          (1 - φ * spaceDensity f y) * (phaseGradX f (y, η.2)).ofLp i +
            (3 * φ * f (y, η.2)) * (spatialGrad (spaceDensity f) y).ofLp i from
          funext fun _ ↦ by simp [model3DiffFlux],
        torusPartDeriv_add_eq (torusLift_contDiff_mul h1m hgf)
          (torusLift_contDiff_mul h3f (hgρ_cd i)),
        torusPartDeriv_mul h1m hgf, h1m_d, torusPartDeriv_mul h3f (hgρ_cd i),
        torusPartDeriv_const_mul_eq, ← phaseGradX_apply_coord f η i]]
    exact (((continuous_const.mul ((hgρ_c i).comp continuous_fst)).mul (hgf_c i)).add
      ((continuous_const.sub (continuous_const.mul (hρ_c.comp continuous_fst))).mul
        (continuous_torusPartDeriv_phaseGradX_diag hf i))).add
      (((continuous_const.mul (hgf_c i)).mul ((hgρ_c i).comp continuous_fst)).add
        ((continuous_const.mul hf_c).mul ((hgρ'_c i).comp continuous_fst)))

private lemma integral_phaseDivX_mul_angle_eq_spatialDiv {F : PhaseTorus → Vec2}
    (hF_cont : ∀ i : Fin 2, Continuous fun p : PhaseTorus ↦ (F p).ofLp i)
    (hF_sm : ∀ (i : Fin 2) (θ : AngleCircle),
      ContDiff ℝ 1 (torusLift fun y ↦ (F (y, θ)).ofLp i))
    (hF'_cont : ∀ i : Fin 2, Continuous fun p : PhaseTorus ↦
      torusPartDeriv (fun y ↦ (F (y, p.2)).ofLp i) i p.1)
    {c : AngleCircle → ℝ} (hc : Continuous c) (x : SpatialTorus) :
    (∫ θ : AngleCircle, phaseDivX F (x, θ) * c θ) =
      spatialDiv (fun y ↦ WithLp.toLp 2 fun i ↦
        ∫ θ : AngleCircle, c θ * (F (y, θ)).ofLp i) x := by
  let G : PhaseTorus → Vec2 := fun η ↦ c η.2 • F η
  have hG_cont : ∀ i : Fin 2, Continuous fun p : PhaseTorus ↦ (G p).ofLp i := fun i ↦
    (hc.comp continuous_snd).mul (hF_cont i)
  have hG_sm : ∀ (i : Fin 2) (θ : AngleCircle),
      ContDiff ℝ 1 (torusLift fun y ↦ (G (y, θ)).ofLp i) :=
    fun i θ ↦ torusLift_contDiff_const_mul (c θ) (hF_sm i θ)
  have hG'_cont : ∀ i : Fin 2, Continuous fun p : PhaseTorus ↦
      torusPartDeriv (fun y ↦ (G (y, p.2)).ofLp i) i p.1 := fun i ↦ by
    rw [show (fun p : PhaseTorus ↦ torusPartDeriv (fun y ↦ (G (y, p.2)).ofLp i) i p.1) =
        fun p ↦ c p.2 * torusPartDeriv (fun y ↦ (F (y, p.2)).ofLp i) i p.1 from
      funext fun p ↦ torusPartDeriv_const_mul_eq (c p.2) (fun y ↦ (F (y, p.2)).ofLp i) i p.1]
    exact (hc.comp continuous_snd).mul (hF'_cont i)
  rw [show (fun θ : AngleCircle ↦ phaseDivX F (x, θ) * c θ) = fun θ ↦ phaseDivX G (x, θ) from
    funext fun θ ↦ by
      simp_rw [phaseDivX_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change torusPartDeriv (fun y ↦ (F (y, θ)).ofLp i) i x * c θ =
        torusPartDeriv (fun y ↦ c θ * (F (y, θ)).ofLp i) i x
      rw [torusPartDeriv_const_mul_eq, mul_comm]]
  simp_rw [phaseDivX_apply, spatialDiv_apply]
  have hi : ∀ i : Fin 2, Integrable (fun θ : AngleCircle ↦
      torusPartDeriv (fun y ↦ (G (y, θ)).ofLp i) i x) := fun i ↦
    integrable_angle ((hG'_cont i).comp ((continuous_const (y := x)).prodMk continuous_id))
  rw [integral_finsetSum Finset.univ fun i _ ↦ hi i]
  exact Finset.sum_congr rfl fun i _ ↦
    (torusPartDeriv_integral_angleCircle (hG_cont i) (hG_sm i) (hG'_cont i) x).symm

private lemma contDiff_phaseDerivTheta_angle {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (x : SpatialTorus) :
    ContDiff ℝ 1 fun s : ℝ ↦ phaseDerivTheta f (x, (s : AngleCircle)) := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  have hf2' : ContDiff ℝ 2 (phaseLift f) := (isSmoothPhase_iff 2 f).mp hf
  rw [show (fun s : ℝ ↦
        phaseDerivTheta f ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle))) =
      fun s : ℝ ↦ fderiv ℝ (phaseLift f) (y, s) (0, 1) from funext fun s ↦ by
    rw [phaseDerivTheta_apply, addCircleDeriv_coe, show (fun r : ℝ ↦
        f ((fun j ↦ (y j : UnitAddCircle)), (r : AngleCircle))) =
        phaseLift f ∘ fun r : ℝ ↦ (y, r) from funext fun r ↦ by simp [phaseLift_apply]]
    exact (((hf2'.differentiable two_ne_zero (y, s)).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))).deriv]
  have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (phaseLift f) := hf2'
  exact ((hf'.fderiv_right le_rfl).comp (contDiff_const.prodMk contDiff_id)).clm_apply
    contDiff_const

private lemma continuous_phaseLaplacianTheta_slice {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (x : SpatialTorus) : Continuous fun θ : AngleCircle ↦ phaseLaplacianTheta f (x, θ) := by
  rw [show (fun θ : AngleCircle ↦ phaseLaplacianTheta f (x, θ)) =
      addCircleDeriv (fun θ ↦ phaseDerivTheta f (x, θ)) from
    funext fun θ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply]]
  exact continuous_addCircleDeriv (contDiff_phaseDerivTheta_angle hf x)

private lemma integral_unrescaledModel3RHS_mul (v₀ DT DR φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) {c : AngleCircle → ℝ} (hc : Continuous c) (x : SpatialTorus) :
    (∫ θ : AngleCircle, unrescaledModel3RHS v₀ DT DR φ f (x, θ) * c θ) =
      -v₀ * spatialDiv (fun y ↦ WithLp.toLp 2 fun j ↦
          ∫ θ : AngleCircle, c θ * (model3AdvFlux φ f (y, θ)).ofLp j) x +
        DT * spatialDiv (fun y ↦ WithLp.toLp 2 fun j ↦
          ∫ θ : AngleCircle, c θ * (model3DiffFlux φ f (y, θ)).ofLp j) x +
        DR * ∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ) * c θ := by
  obtain ⟨hFadv_c, hFadv_sm, hFadv'_c, hFdiff_c, hFdiff_sm, hFdiff'_c⟩ := model3Flux_reg φ hf
  have hi1 : Integrable fun θ : AngleCircle ↦
      -v₀ * (phaseDivX (model3AdvFlux φ f) (x, θ) * c θ) :=
    Integrable.const_mul (by
      simp_rw [phaseDivX_apply, Finset.sum_mul]
      exact integrable_finsetSum _ fun j _ ↦ integrable_angle
        (((hFadv'_c j).comp ((continuous_const (y := x)).prodMk continuous_id)).mul hc)) (-v₀)
  have hi2 : Integrable fun θ : AngleCircle ↦
      DT * (phaseDivX (model3DiffFlux φ f) (x, θ) * c θ) :=
    Integrable.const_mul (by
      simp_rw [phaseDivX_apply, Finset.sum_mul]
      exact integrable_finsetSum _ fun j _ ↦ integrable_angle
        (((hFdiff'_c j).comp ((continuous_const (y := x)).prodMk continuous_id)).mul hc)) DT
  have hi3 : Integrable fun θ : AngleCircle ↦ DR * (phaseLaplacianTheta f (x, θ) * c θ) :=
    integrable_angle (((continuous_phaseLaplacianTheta_slice hf x).mul hc).const_mul DR)
  have hexp : (∫ θ : AngleCircle, unrescaledModel3RHS v₀ DT DR φ f (x, θ) * c θ) =
      ∫ θ : AngleCircle,
        -v₀ * (phaseDivX (model3AdvFlux φ f) (x, θ) * c θ) +
          DT * (phaseDivX (model3DiffFlux φ f) (x, θ) * c θ) +
          DR * (phaseLaplacianTheta f (x, θ) * c θ) :=
    integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [unrescaledModel3RHS_apply]
      change (-v₀ * phaseDivX (model3AdvFlux φ f) (x, θ) +
        DT * phaseDivX (model3DiffFlux φ f) (x, θ) +
        DR * phaseLaplacianTheta f (x, θ)) * c θ = _; ring)
  rw [hexp,
    integral_add (f := fun θ ↦
        -v₀ * (phaseDivX (model3AdvFlux φ f) (x, θ) * c θ) +
          DT * (phaseDivX (model3DiffFlux φ f) (x, θ) * c θ))
      (g := fun θ ↦ DR * (phaseLaplacianTheta f (x, θ) * c θ)) (hi1.add hi2) hi3,
    integral_add (f := fun θ ↦ -v₀ * (phaseDivX (model3AdvFlux φ f) (x, θ) * c θ))
      (g := fun θ ↦ DT * (phaseDivX (model3DiffFlux φ f) (x, θ) * c θ)) hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_phaseDivX_mul_angle_eq_spatialDiv hFadv_c hFadv_sm hFadv'_c hc x,
    integral_phaseDivX_mul_angle_eq_spatialDiv hFdiff_c hFdiff_sm hFdiff'_c hc x]

/-- Moment equation for the spatial density `ρ`: for `IsSmoothPhase 2 f`,
`∫_0^{2π} unrescaledModel3RHS v₀ DT DR φ f (x, θ) dθ =
  -v₀ ∇ · p + D_T ∇ · [(1 + 2 φ ρ) ∇ρ]`. -/
theorem integral_unrescaledModel3RHS (v₀ DT DR φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (x : SpatialTorus) :
    (∫ θ : AngleCircle, unrescaledModel3RHS v₀ DT DR φ f (x, θ)) =
      -v₀ * spatialDiv (polarisation f) x +
        DT * spatialDiv (fun y ↦ (1 + 2 * φ * spaceDensity f y) •
          spatialGrad (spaceDensity f) y) x := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hfc : ∀ y, Continuous fun θ : AngleCircle ↦ f (y, θ) := fun y ↦
    hf1.continuous.comp ((continuous_const (y := y)).prodMk continuous_id)
  have h1 : (∫ θ : AngleCircle, unrescaledModel3RHS v₀ DT DR φ f (x, θ)) =
      ∫ θ : AngleCircle, unrescaledModel3RHS v₀ DT DR φ f (x, θ) * 1 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_one _).symm)
  have hlap : (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ) * 1) = 0 := by
    rw [show (fun θ ↦ phaseLaplacianTheta f (x, θ) * 1) =
        addCircleDeriv (fun θ ↦ phaseDerivTheta f (x, θ)) from
      funext fun θ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply, mul_one]]
    exact integral_addCircleDeriv_eq_zero (contDiff_phaseDerivTheta_angle hf x)
  have hFadv : (fun y ↦ WithLp.toLp 2 fun i ↦
        ∫ θ : AngleCircle, (1 : ℝ) * (model3AdvFlux φ f (y, θ)).ofLp i) = polarisation f := by
    ext y i
    change (∫ θ : AngleCircle, (1 : ℝ) * (model3AdvFlux φ f (y, θ)).ofLp i) =
      (polarisation f y).ofLp i
    have hsplit : (fun θ : AngleCircle ↦ (1 : ℝ) * (model3AdvFlux φ f (y, θ)).ofLp i) =
        fun θ ↦ (1 - φ * spaceDensity f y) * (f (y, θ) * (orientationVec θ).ofLp i) +
          (φ * (polarisation f y).ofLp i) * f (y, θ) := funext fun θ ↦ by
      simp only [one_mul, model3AdvFlux, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsplit,
      integral_add₂_angle
        (g₁ := fun θ ↦ (1 - φ * spaceDensity f y) * (f (y, θ) * (orientationVec θ).ofLp i))
        (g₂ := fun θ ↦ (φ * (polarisation f y).ofLp i) * f (y, θ))
        (((hfc y).mul (continuous_orientationVec_coord i)).const_mul _) ((hfc y).const_mul _),
      integral_const_mul, integral_const_mul, ← polarisation_apply_coord, ← spaceDensity_apply]
    ring
  have hFdiff : (fun y ↦ WithLp.toLp 2 fun i ↦
        ∫ θ : AngleCircle, (1 : ℝ) * (model3DiffFlux φ f (y, θ)).ofLp i) =
      fun y ↦ (1 + 2 * φ * spaceDensity f y) • spatialGrad (spaceDensity f) y := by
    ext y i
    change (∫ θ : AngleCircle, (1 : ℝ) * (model3DiffFlux φ f (y, θ)).ofLp i) =
      ((1 + 2 * φ * spaceDensity f y) • spatialGrad (spaceDensity f) y).ofLp i
    have hgc : Continuous fun θ : AngleCircle ↦ (phaseGradX f (y, θ)).ofLp i :=
      (continuous_phaseGradX_coord hf1 i).comp ((continuous_const (y := y)).prodMk continuous_id)
    have hsplit : (fun θ : AngleCircle ↦ (1 : ℝ) * (model3DiffFlux φ f (y, θ)).ofLp i) =
        fun θ ↦ (1 - φ * spaceDensity f y) * (phaseGradX f (y, θ)).ofLp i +
          (3 * φ * (spatialGrad (spaceDensity f) y).ofLp i) * f (y, θ) := funext fun θ ↦ by
      simp only [one_mul, model3DiffFlux, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hgrad_rho : (spatialGrad (spaceDensity f) y).ofLp i =
        ∫ θ : AngleCircle, (phaseGradX f (y, θ)).ofLp i := by
      rw [spatialGrad_apply_coord, show spaceDensity f = fun z ↦ ∫ θ : AngleCircle, f (z, θ) from
          funext fun z ↦ spaceDensity_apply f z,
        torusPartDeriv_integral_angleCircle hf1.continuous (fun θ ↦ contDiff_torusLift_slice hf1 θ)
          (by
            rw [show (fun p : SpatialTorus × AngleCircle ↦
                torusPartDeriv (fun z ↦ f (z, p.2)) i p.1) = fun p ↦ (phaseGradX f p).ofLp i from
              funext fun p ↦ by rw [phaseGradX_apply_coord]]
            exact continuous_phaseGradX_coord hf1 i) y]
      simp_rw [phaseGradX_apply_coord]
    rw [hsplit,
      integral_add₂_angle
        (g₁ := fun θ ↦ (1 - φ * spaceDensity f y) * (phaseGradX f (y, θ)).ofLp i)
        (g₂ := fun θ ↦ (3 * φ * (spatialGrad (spaceDensity f) y).ofLp i) * f (y, θ))
        (hgc.const_mul _) ((hfc y).const_mul _),
      integral_const_mul, integral_const_mul, ← hgrad_rho,
      ← spaceDensity_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [h1, integral_unrescaledModel3RHS_mul v₀ DT DR φ hf (continuous_const (y := (1 : ℝ))) x,
    hlap, hFadv, hFdiff]; ring

/-- Moment equation for the polarisation `p`: for `i : Fin 2` and `IsSmoothPhase 2 f`,
`∫_0^{2π} unrescaledModel3RHS v₀ DT DR φ f (x, θ) e_i(θ) dθ` equals
`-v₀ ∇ · ((1 - φ ρ) P_{i·} + φ p_i p) + D_T ∇ · ((1 - φ ρ) ∇ p_i + 3 φ p_i ∇ ρ) - D_R p_i`. -/
theorem integral_unrescaledModel3RHS_mul_orientationVec (v₀ DT DR φ : ℝ)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (x : SpatialTorus) (i : Fin 2) :
    (∫ θ : AngleCircle,
        unrescaledModel3RHS v₀ DT DR φ f (x, θ) * (orientationVec θ).ofLp i) =
      -v₀ * spatialDiv (fun y ↦ WithLp.toLp 2 fun j ↦
          (1 - φ * spaceDensity f y) * orientationalSecondMoment f y i j +
            φ * (polarisation f y).ofLp i * (polarisation f y).ofLp j) x +
        DT * spatialDiv (fun y ↦ WithLp.toLp 2 fun j ↦
          (1 - φ * spaceDensity f y) * torusPartDeriv (fun z ↦ (polarisation f z).ofLp i) j y +
            3 * φ * (polarisation f y).ofLp i * (spatialGrad (spaceDensity f) y).ofLp j) x -
        DR * (polarisation f x).ofLp i := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hf_cont := hf1.continuous
  have he_i : Continuous fun θ : AngleCircle ↦ (orientationVec θ).ofLp i :=
    continuous_orientationVec_coord i
  have hlap : (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ) * (orientationVec θ).ofLp i) =
      -(polarisation f x).ofLp i := by
    have hde_1 : ContDiff ℝ 1 fun s : ℝ ↦
        addCircleDeriv (fun ψ : AngleCircle ↦ (orientationVec ψ).ofLp i) (s : AngleCircle) := by
      rw [show (fun s : ℝ ↦
          addCircleDeriv (fun ψ : AngleCircle ↦ (orientationVec ψ).ofLp i) (s : AngleCircle)) =
          deriv fun s : ℝ ↦ (orientationVec (s : AngleCircle)).ofLp i from
        funext (addCircleDeriv_coe _)]
      exact (contDiff_orientationVec_coe (n := (2 : WithTop ℕ∞)) i).deriv' (n := 1)
    have h1 : (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ) * (orientationVec θ).ofLp i) =
        ∫ θ : AngleCircle,
          (orientationVec θ).ofLp i * addCircleDeriv (fun ψ ↦ phaseDerivTheta f (x, ψ)) θ :=
      integral_congr_ae (Eventually.of_forall fun θ ↦ by
        simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply]; ring)
    have hneg : (∫ θ : AngleCircle,
          addCircleDeriv (fun ψ ↦ (orientationVec ψ).ofLp i) θ * phaseDerivTheta f (x, θ)) =
        -∫ θ : AngleCircle,
          addCircleDeriv (addCircleDeriv (fun ψ ↦ (orientationVec ψ).ofLp i)) θ * f (x, θ) := by
      rw [show (fun θ : AngleCircle ↦
          addCircleDeriv (fun ψ ↦ (orientationVec ψ).ofLp i) θ * phaseDerivTheta f (x, θ)) =
          fun θ ↦ addCircleDeriv (fun ψ ↦ (orientationVec ψ).ofLp i) θ *
            addCircleDeriv (fun ψ ↦ f (x, ψ)) θ from funext fun θ ↦ by
          simp only [phaseDerivTheta_apply],
        integral_mul_addCircleDeriv hde_1 ((hf.angleSlice x).of_le one_le_two)]
    rw [h1, integral_mul_addCircleDeriv (contDiff_orientationVec_coe i)
        (contDiff_phaseDerivTheta_angle hf x), hneg, neg_neg, polarisation_apply_coord,
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [addCircleDeriv_two_orientationVec i θ]; ring
  have hGadv : (fun y ↦ WithLp.toLp 2 fun j ↦
        ∫ θ : AngleCircle, (orientationVec θ).ofLp i * (model3AdvFlux φ f (y, θ)).ofLp j) =
      fun y ↦ WithLp.toLp 2 fun j ↦
        (1 - φ * spaceDensity f y) * orientationalSecondMoment f y i j +
          φ * (polarisation f y).ofLp i * (polarisation f y).ofLp j := by
    ext y j
    change (∫ θ : AngleCircle,
        (orientationVec θ).ofLp i * (model3AdvFlux φ f (y, θ)).ofLp j) =
      (1 - φ * spaceDensity f y) * orientationalSecondMoment f y i j +
        φ * (polarisation f y).ofLp i * (polarisation f y).ofLp j
    have hfc := hf_cont.comp ((continuous_const (y := y)).prodMk continuous_id)
    have hsplit : (fun θ : AngleCircle ↦
          (orientationVec θ).ofLp i * (model3AdvFlux φ f (y, θ)).ofLp j) =
        fun θ ↦ (1 - φ * spaceDensity f y) *
          (f (y, θ) * (orientationVec θ).ofLp i * (orientationVec θ).ofLp j) +
          (φ * (polarisation f y).ofLp j) * (f (y, θ) * (orientationVec θ).ofLp i) :=
      funext fun θ ↦ by
        simp only [model3AdvFlux, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsplit,
      integral_add₂_angle
        (g₁ := fun θ ↦ (1 - φ * spaceDensity f y) *
          (f (y, θ) * (orientationVec θ).ofLp i * (orientationVec θ).ofLp j))
        (g₂ := fun θ ↦ (φ * (polarisation f y).ofLp j) * (f (y, θ) * (orientationVec θ).ofLp i))
        (((hfc.mul he_i).mul (continuous_orientationVec_coord j)).const_mul _)
        ((hfc.mul he_i).const_mul _),
      integral_const_mul, integral_const_mul, ← orientationalSecondMoment_apply,
      ← polarisation_apply_coord]; ring
  have hGdiff : (fun y ↦ WithLp.toLp 2 fun j ↦
        ∫ θ : AngleCircle, (orientationVec θ).ofLp i * (model3DiffFlux φ f (y, θ)).ofLp j) =
      fun y ↦ WithLp.toLp 2 fun j ↦
        (1 - φ * spaceDensity f y) * torusPartDeriv (fun z ↦ (polarisation f z).ofLp i) j y +
          3 * φ * (polarisation f y).ofLp i * (spatialGrad (spaceDensity f) y).ofLp j := by
    ext y j
    change (∫ θ : AngleCircle,
        (orientationVec θ).ofLp i * (model3DiffFlux φ f (y, θ)).ofLp j) =
      (1 - φ * spaceDensity f y) * torusPartDeriv (fun z ↦ (polarisation f z).ofLp i) j y +
        3 * φ * (polarisation f y).ofLp i * (spatialGrad (spaceDensity f) y).ofLp j
    have hfc := hf_cont.comp ((continuous_const (y := y)).prodMk continuous_id)
    have hgc := (continuous_phaseGradX_coord hf1 j).comp
      ((continuous_const (y := y)).prodMk continuous_id)
    have hcomm_p : torusPartDeriv (fun z ↦ (polarisation f z).ofLp i) j y =
        ∫ θ : AngleCircle, (phaseGradX f (y, θ)).ofLp j * (orientationVec θ).ofLp i := by
      have hc'_prod : Continuous fun p : SpatialTorus × AngleCircle ↦
          torusPartDeriv (fun z ↦ f (z, p.2) * (orientationVec p.2).ofLp i) j p.1 := by
        rw [show (fun p : SpatialTorus × AngleCircle ↦
              torusPartDeriv (fun z ↦ f (z, p.2) * (orientationVec p.2).ofLp i) j p.1) =
            fun p ↦ (phaseGradX f p).ofLp j * (orientationVec p.2).ofLp i from funext fun p ↦ by
          rw [torusPartDeriv_mul_const_eq, ← phaseGradX_apply_coord]]
        exact (continuous_phaseGradX_coord hf1 j).mul (he_i.comp continuous_snd)
      rw [show (fun z : SpatialTorus ↦ (polarisation f z).ofLp i) =
          fun z ↦ ∫ θ : AngleCircle, f (z, θ) * (orientationVec θ).ofLp i from
        funext fun z ↦ polarisation_apply_coord f z i,
        torusPartDeriv_integral_angleCircle (hf_cont.mul (he_i.comp continuous_snd))
          (fun θ ↦ torusLift_contDiff_mul (contDiff_torusLift_slice hf1 θ)
            (torusLift_contDiff_const _)) hc'_prod y]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [torusPartDeriv_mul_const_eq, ← phaseGradX_apply_coord f (y, θ) j]
    have hsplit : (fun θ : AngleCircle ↦
          (orientationVec θ).ofLp i * (model3DiffFlux φ f (y, θ)).ofLp j) =
        fun θ ↦ (1 - φ * spaceDensity f y) *
          ((phaseGradX f (y, θ)).ofLp j * (orientationVec θ).ofLp i) +
          (3 * φ * (spatialGrad (spaceDensity f) y).ofLp j) *
            (f (y, θ) * (orientationVec θ).ofLp i) := funext fun θ ↦ by
      simp only [model3DiffFlux, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsplit,
      integral_add₂_angle
        (g₁ := fun θ ↦ (1 - φ * spaceDensity f y) *
          ((phaseGradX f (y, θ)).ofLp j * (orientationVec θ).ofLp i))
        (g₂ := fun θ ↦ (3 * φ * (spatialGrad (spaceDensity f) y).ofLp j) *
          (f (y, θ) * (orientationVec θ).ofLp i))
        ((hgc.mul he_i).const_mul _) ((hfc.mul he_i).const_mul _),
      integral_const_mul, integral_const_mul, ← hcomm_p, ← polarisation_apply_coord]; ring
  rw [integral_unrescaledModel3RHS_mul v₀ DT DR φ hf he_i x, hlap, hGadv, hGdiff]; ring

private lemma intervalIntegral_cos_mul_two_pi (k : ℕ) (hk : k ≠ 0) :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * s)) = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t) / k) (Real.cos ((k : ℝ) * s)) s := fun s _ ↦
    ((Real.hasDerivAt_sin ((k : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (k : ℝ))).div_const
      (k : ℝ) |>.congr_deriv (by field_simp [Nat.cast_ne_zero.mpr hk])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [show Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 from by
    simpa [zero_add] using Real.sin_add_nat_mul_two_pi 0 k]

private lemma intervalIntegrable_const_mul_cos (c : ℝ) (k : ℕ) :
    IntervalIntegrable (fun s : ℝ ↦ c * Real.cos ((k : ℝ) * s)) volume 0 (2 * Real.pi) :=
  (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- Moment non-closure of Model 3: there exist two `C^∞` strictly positive densities
`f₁, f₂ : PhaseTorus → ℝ` with identical spatial density (`ρ ≡ 1`) and identical polarisation
(`p ≡ 0`) everywhere on `SpatialTorus`, whose orientational second-moment tensors `P` differ
everywhere on `SpatialTorus`. -/
theorem moment_hierarchy_non_closure :
    ∃ f₁ f₂ : PhaseTorus → ℝ,
      IsSmoothPhase ⊤ f₁ ∧ IsSmoothPhase ⊤ f₂ ∧
      (∀ ξ, 0 < f₁ ξ) ∧ (∀ ξ, 0 < f₂ ξ) ∧
      (∀ x, spaceDensity f₁ x = 1 ∧ spaceDensity f₂ x = 1) ∧
      (∀ x, polarisation f₁ x = 0 ∧ polarisation f₂ x = 0) ∧
      (∀ x, orientationalSecondMoment f₁ x ≠ orientationalSecondMoment f₂ x) := by
  let f₁ : PhaseTorus → ℝ := homogeneousState 1
  let f₂ : PhaseTorus → ℝ := fun ξ ↦
    (1 + (1 / 2 : ℝ) * (2 * (orientationVec ξ.2).ofLp 0 ^ 2 - 1)) / (2 * Real.pi)
  refine ⟨f₁, f₂, isSmoothPhase_homogeneousState ⊤ 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSmoothPhase_iff, show phaseLift f₂ = fun q : (Fin 2 → ℝ) × ℝ ↦
        (1 + (1 / 2 : ℝ) * (2 * Real.cos q.2 ^ 2 - 1)) / (2 * Real.pi) from funext fun q ↦ by
      simp [phaseLift_apply, f₂, orientationVec_coe_zero]]
    exact (contDiff_const.add (contDiff_const.mul ((contDiff_const.mul
      ((Real.contDiff_cos.comp contDiff_snd).pow 2)).sub contDiff_const))).div_const _
  · intro ξ; simp only [f₁, homogeneousState_apply]; positivity
  · intro ξ; obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective ξ.2
    dsimp only [f₂]; rw [← hs, orientationVec_coe_zero]
    exact div_pos (by nlinarith [sq_nonneg (Real.cos s)]) Real.two_pi_pos
  · intro x
    refine ⟨spaceDensity_homogeneousState 1 x, ?_⟩
    rw [spaceDensity_apply, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add,
      show (fun s : ℝ ↦ f₂ (x, (s : AngleCircle))) = fun s ↦
        (1 / (2 * Real.pi)) + (1 / (4 * Real.pi)) * Real.cos (((2 : ℕ) : ℝ) * s) from
      funext fun s ↦ by
        dsimp only [f₂]
        rw [orientationVec_coe_zero, show ((2 : ℕ) : ℝ) * s = 2 * s by norm_num,
          Real.cos_two_mul]; ring,
      intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegrable_const_mul_cos _ 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral_cos_mul_two_pi 2 (by decide)]
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]; field_simp [Real.two_pi_pos.ne']
  · intro x
    refine ⟨polarisation_homogeneousState 1 x, ?_⟩
    ext i
    rw [polarisation_apply_coord, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.zero_apply]
    · have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦
            (3 / (4 * Real.pi)) * Real.sin t - (1 / (6 * Real.pi)) * Real.sin t ^ 3)
            (f₂ (x, (s : AngleCircle)) * (orientationVec (s : AngleCircle)).ofLp 0) s :=
        fun s _ ↦ by
          dsimp only [f₂]; rw [orientationVec_coe_zero]
          refine (((Real.hasDerivAt_sin s).const_mul (3 / (4 * Real.pi))).sub
            (((Real.hasDerivAt_sin s).pow 3).const_mul (1 / (6 * Real.pi)))).congr_deriv ?_
          rw [show Real.sin s ^ 2 = 1 - Real.cos s ^ 2 by linarith [Real.cos_sq_add_sin_sq s]]
          field_simp [Real.pi_pos.ne']; ring
      have hi : IntervalIntegrable (fun s : ℝ ↦
          f₂ (x, (s : AngleCircle)) * (orientationVec (s : AngleCircle)).ofLp 0)
          volume 0 (2 * Real.pi) := by
        simp only [f₂, orientationVec_coe_zero]
        exact (((continuous_const.add (continuous_const.mul ((continuous_const.mul
          (Real.continuous_cos.pow 2)).sub continuous_const))).div_const _).mul
          Real.continuous_cos).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; simp [Real.sin_two_pi]
    · have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦
            -((1 / (2 * Real.pi)) * Real.cos t / 2 + (1 / (6 * Real.pi)) * Real.cos t ^ 3))
            (f₂ (x, (s : AngleCircle)) * (orientationVec (s : AngleCircle)).ofLp 1) s :=
        fun s _ ↦ by
          dsimp only [f₂]; rw [orientationVec_coe_zero, orientationVec_coe_one]
          refine ((((Real.hasDerivAt_cos s).const_mul (1 / (2 * Real.pi))).div_const 2).add
            (((Real.hasDerivAt_cos s).pow 3).const_mul (1 / (6 * Real.pi)))).neg.congr_deriv ?_
          field_simp [Real.pi_pos.ne']; ring
      have hi : IntervalIntegrable (fun s : ℝ ↦
          f₂ (x, (s : AngleCircle)) * (orientationVec (s : AngleCircle)).ofLp 1)
          volume 0 (2 * Real.pi) := by
        simp only [f₂, orientationVec_coe_zero, orientationVec_coe_one]
        exact (((continuous_const.add (continuous_const.mul ((continuous_const.mul
          (Real.continuous_cos.pow 2)).sub continuous_const))).div_const _).mul
          Real.continuous_sin).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; simp [Real.cos_two_pi]
  · intro x h_eq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h_eq
    simp only [orientationalSecondMoment_apply] at h00
    have hf1_eval : (∫ θ : AngleCircle,
        f₁ (x, θ) * (orientationVec θ).ofLp 0 * (orientationVec θ).ofLp 0) = 1 / 2 := by
      rw [show (fun θ : AngleCircle ↦ f₁ (x, θ) * (orientationVec θ).ofLp 0 *
          (orientationVec θ).ofLp 0) = fun θ ↦ (1 / (2 * Real.pi)) *
          ((orientationVec θ).ofLp 0 * (orientationVec θ).ofLp 0) from funext fun θ ↦ by
          dsimp only [f₁]; rw [homogeneousState_apply]; ring,
        integral_const_mul, integral_orientationVec_mul 0 0]
      simp only [↓reduceIte]; field_simp [Real.pi_pos.ne']
    have hf2_eval : (∫ θ : AngleCircle,
        f₂ (x, θ) * (orientationVec θ).ofLp 0 * (orientationVec θ).ofLp 0) = 5 / 8 := by
      rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add,
        show (fun s : ℝ ↦ f₂ (x, (s : AngleCircle)) * (orientationVec (s : AngleCircle)).ofLp 0 *
            (orientationVec (s : AngleCircle)).ofLp 0) = fun s ↦ (5 / (16 * Real.pi)) +
          (3 / (8 * Real.pi)) * Real.cos (((2 : ℕ) : ℝ) * s) +
          (1 / (16 * Real.pi)) * Real.cos (((4 : ℕ) : ℝ) * s) from funext fun s ↦ by
        dsimp only [f₂]
        rw [orientationVec_coe_zero, show ((2 : ℕ) : ℝ) * s = 2 * s by norm_num,
          show ((4 : ℕ) : ℝ) * s = 4 * s by norm_num,
          show Real.cos (4 * s) = 2 * Real.cos (2 * s) ^ 2 - 1 from by
            rw [show 4 * s = 2 * (2 * s) by ring, Real.cos_two_mul],
          Real.cos_two_mul]; ring,
        intervalIntegral.integral_add (intervalIntegrable_const.add
          (intervalIntegrable_const_mul_cos _ 2)) (intervalIntegrable_const_mul_cos _ 4),
        intervalIntegral.integral_add intervalIntegrable_const
          (intervalIntegrable_const_mul_cos _ 2),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral_cos_mul_two_pi 2 (by decide),
        intervalIntegral_cos_mul_two_pi 4 (by decide)]
      simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]; field_simp [Real.two_pi_pos.ne']; ring
    rw [hf1_eval, hf2_eval] at h00; norm_num at h00

private lemma intervalIntegral_cos_sub_two_pi (c : ℝ) :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos (s - c)) = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Real.sin (t - c)) (Real.cos (s - c)) s := fun s _ ↦ by
    have h1 := (Real.hasDerivAt_sin (s - c)).comp s ((hasDerivAt_id' s).sub_const c)
    change HasDerivAt (fun t : ℝ ↦ Real.sin (t - c)) (Real.cos (s - c) * 1) s at h1
    exact h1.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
  have hper : Real.sin (2 * Real.pi - c) = Real.sin (-c) := by
    rw [show 2 * Real.pi - c = -c + 2 * Real.pi by ring, Real.sin_add_two_pi]
  simp [hper]

private lemma intervalIntegral_cos_mul_cos_sub_two_pi (c : ℝ) :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos (s - c) * Real.cos s) =
      Real.pi * Real.cos c := by
  have htrig : (fun s : ℝ ↦ Real.cos (s - c) * Real.cos s) =
      fun s ↦ (1 / 2 : ℝ) * Real.cos c + (1 / 2 : ℝ) * Real.cos (2 * s - c) := funext fun s ↦ by
    rw [Real.cos_sub, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]; ring
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * t - c) / 2)
        ((1 / 2 : ℝ) * Real.cos (2 * s - c)) s := fun s _ ↦ by
    have h1 := ((Real.hasDerivAt_sin (2 * s - c)).comp s
      (((hasDerivAt_id' s).const_mul 2).sub_const c)).const_mul (1 / 2 : ℝ)
    exact (h1.div_const 2).congr_deriv (by ring)
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * s - c))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable _ _
  have h0 : (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) * Real.cos (2 * s - c)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi2]
    have hper : Real.sin (2 * (2 * Real.pi) - c) = Real.sin (2 * 0 - c) := by
      rw [show 2 * (2 * Real.pi) - c = (2 * 0 - c) + 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi]
    simp [hper]
  rw [htrig, intervalIntegral.integral_add intervalIntegrable_const hi2, h0, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private lemma intervalIntegral_cos_mul_sin_two_pi (c : ℝ) :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos (s - c) * Real.sin s) =
      Real.pi * Real.sin c := by
  have htrig : (fun s : ℝ ↦ Real.cos (s - c) * Real.sin s) =
      fun s ↦ (1 / 2 : ℝ) * Real.sin c + (1 / 2 : ℝ) * Real.sin (2 * s - c) := funext fun s ↦ by
    rw [Real.cos_sub, Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul']
    have h1 := Real.cos_sq_add_sin_sq s
    linear_combination (1 / 2 : ℝ) * Real.sin c * h1
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ -((1 / 2 : ℝ) * Real.cos (2 * t - c)) / 2)
        ((1 / 2 : ℝ) * Real.sin (2 * s - c)) s := fun s _ ↦ by
    have h1 := (((Real.hasDerivAt_cos (2 * s - c)).comp s
      (((hasDerivAt_id' s).const_mul 2).sub_const c)).const_mul (1 / 2 : ℝ)).neg
    exact (h1.div_const 2).congr_deriv (by ring)
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * s - c))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable _ _
  have h0 : (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) * Real.sin (2 * s - c)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi2]
    have hper : Real.cos (2 * (2 * Real.pi) - c) = Real.cos (2 * 0 - c) := by
      rw [show 2 * (2 * Real.pi) - c = (2 * 0 - c) + 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi]
    simp [hper]
  rw [htrig, intervalIntegral.integral_add intervalIntegrable_const hi2, h0, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private lemma intervalIntegral_cos_two_mul_cos_two_pi :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * s) * Real.cos s) = 0 := by
  have htrig : (fun s : ℝ ↦ Real.cos (2 * s) * Real.cos s) =
      fun s ↦ (1 / 2 : ℝ) * Real.cos (3 * s) + (1 / 2 : ℝ) * Real.cos s := funext fun s ↦ by
    have h3 : Real.cos (3 * s) = 4 * Real.cos s ^ 3 - 3 * Real.cos s := by
      rw [show 3 * s = 2 * s + s by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      have h1 := Real.cos_sq_add_sin_sq s
      linear_combination -2 * Real.cos s * h1
    rw [h3, Real.cos_two_mul]; ring
  have hi3 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos (((3 : ℕ) : ℝ) * s))
      volume 0 (2 * Real.pi) := intervalIntegrable_const_mul_cos _ 3
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos (((1 : ℕ) : ℝ) * s))
      volume 0 (2 * Real.pi) := intervalIntegrable_const_mul_cos _ 1
  rw [show (fun s : ℝ ↦ Real.cos (2 * s) * Real.cos s) =
      fun s ↦ (1 / 2 : ℝ) * Real.cos (((3 : ℕ) : ℝ) * s) +
        (1 / 2 : ℝ) * Real.cos (((1 : ℕ) : ℝ) * s) from by
    ext s; rw [congr_fun htrig s]; norm_num,
    intervalIntegral.integral_add hi3 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_mul_two_pi 3 (by decide),
    intervalIntegral_cos_mul_two_pi 1 (by decide)]
  ring

private lemma intervalIntegral_cos_two_mul_sin_two_pi :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * s) * Real.sin s) = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Real.cos t - (2 / 3 : ℝ) * Real.cos t ^ 3)
        (Real.cos (2 * s) * Real.sin s) s := fun s _ ↦ by
    have h1 := (Real.hasDerivAt_cos s).sub (((Real.hasDerivAt_cos s).pow 3).const_mul (2 / 3 : ℝ))
    exact h1.congr_deriv (by rw [Real.cos_two_mul]; ring)
  have hi : IntervalIntegrable (fun s : ℝ ↦ Real.cos (2 * s) * Real.sin s)
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [Real.cos_two_pi]

private lemma contDiff_torusLift_orientationalSecondMoment {n : ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase (n : WithTop ℕ∞) f) (i j : Fin 2) :
    ContDiff ℝ n (torusLift fun y ↦ orientationalSecondMoment f y i j) := by
  rw [show torusLift (fun y ↦ orientationalSecondMoment f y i j) =
      fun z : Fin 2 → ℝ ↦ ∫ s in Ioc (0 : ℝ) (2 * Real.pi),
        phaseLift f (z, s) * (orientationVec (s : AngleCircle)).ofLp i *
          (orientationVec (s : AngleCircle)).ofLp j from by
    ext z; rw [torusLift_apply, orientationalSecondMoment_apply,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
        (fun θ ↦ f ((fun k ↦ (z k : UnitAddCircle)), θ) *
          (orientationVec θ).ofLp i * (orientationVec θ).ofLp j),
      zero_add, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp_rw [phaseLift_apply]]
  exact ContDiff.parametric_integral (n := n) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne ((((isSmoothPhase_iff _ f).mp hf).mul
      ((contDiff_orientationVec_coe i).comp contDiff_snd)).mul
      ((contDiff_orientationVec_coe j).comp contDiff_snd))

/-- Spatially modulated moment non-closure of Model 3 (`\cref{model4_p}`): for any `v₀ ≠ 0`,
`DT`, `DR`, and `φ`, there exist two `C^∞` strictly positive phase densities
`f₁, f₂ : PhaseTorus → ℝ` with identical non-constant spatial density `ρ(x)` and identical
non-constant polarisation `p(x)` for all `x ∈ SpatialTorus`, whose second-moment tensors `P(x)`
differ and whose `∂_t p` right-hand sides in `\cref{model4_p}` differ. -/
theorem moment_hierarchy_non_closure_rhs_ne {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (DT DR φ : ℝ) :
    ∃ f₁ f₂ : PhaseTorus → ℝ,
      IsSmoothPhase ⊤ f₁ ∧ IsSmoothPhase ⊤ f₂ ∧
      (∀ ξ, 0 < f₁ ξ) ∧ (∀ ξ, 0 < f₂ ξ) ∧
      (∀ x, spaceDensity f₁ x = spaceDensity f₂ x) ∧
      (∀ x, polarisation f₁ x = polarisation f₂ x) ∧
      (∃ x, orientationalSecondMoment f₁ x ≠ orientationalSecondMoment f₂ x) ∧
      (∃ x i,
        (∫ θ : AngleCircle, unrescaledModel3RHS v₀ DT DR φ f₁ (x, θ) * (orientationVec θ).ofLp i) ≠
        (∫ θ : AngleCircle, unrescaledModel3RHS v₀ DT DR φ f₂ (x,
          θ) * (orientationVec θ).ofLp i)) := by
  let z0 : SpatialTorus → ℂ := fun x ↦ (fourier (T := (1 : ℝ)) (1 : ℤ) (x 0) : ℂ)
  have hz0_coe : ∀ y : Fin 2 → ℝ,
      z0 (fun i ↦ (y i : UnitAddCircle)) =
        Complex.exp (((2 * Real.pi * y 0 : ℝ) : ℂ) * Complex.I) := fun y ↦ by
    simp only [z0, fourier_coe_apply, Int.cast_one]
    congr 1; push_cast; ring
  have hcos_x_cd : ContDiff ℝ ⊤ fun q : (Fin 2 →
    ℝ) × ℝ ↦ (z0 (fun i ↦ (q.1 i : UnitAddCircle))).re := by
    rw [show (fun q : (Fin 2 → ℝ) × ℝ ↦ (z0 (fun i ↦ (q.1 i : UnitAddCircle))).re) =
        fun q ↦ Real.cos (2 * Real.pi * q.1 0) from funext fun q ↦ by
      rw [hz0_coe, Complex.exp_ofReal_mul_I_re]]
    exact Real.contDiff_cos.comp (contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_fst (E := Fin 2 → ℝ) (F := ℝ))))
  have hsin_x_cd : ContDiff ℝ ⊤ fun q : (Fin 2 →
    ℝ) × ℝ ↦ (z0 (fun i ↦ (q.1 i : UnitAddCircle))).im := by
    rw [show (fun q : (Fin 2 → ℝ) × ℝ ↦ (z0 (fun i ↦ (q.1 i : UnitAddCircle))).im) =
        fun q ↦ Real.sin (2 * Real.pi * q.1 0) from funext fun q ↦ by
      rw [hz0_coe, Complex.exp_ofReal_mul_I_im]]
    exact Real.contDiff_sin.comp (contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_fst (E := Fin 2 → ℝ) (F := ℝ))))
  let f₁ : PhaseTorus → ℝ := fun ξ ↦
    4 + (z0 ξ.1).re + (1 / 2 : ℝ) *
      ((z0 ξ.1).re * (orientationVec ξ.2).ofLp 0 + (z0 ξ.1).im * (orientationVec ξ.2).ofLp 1)
  let f₂ : PhaseTorus → ℝ := fun ξ ↦
    f₁ ξ + (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * (z0 ξ.1).re) * (2 * (orientationVec ξ.2).ofLp 0 ^ 2 - 1)
  have hf1_sm : IsSmoothPhase ⊤ f₁ := by
    rw [isSmoothPhase_iff]
    have h1 : ContDiff ℝ ⊤ fun q : (Fin 2 → ℝ) × ℝ ↦ (orientationVec (q.2 : AngleCircle)).ofLp 0 :=
      (contDiff_orientationVec_coe 0).comp contDiff_snd
    have h2 : ContDiff ℝ ⊤ fun q : (Fin 2 → ℝ) × ℝ ↦ (orientationVec (q.2 : AngleCircle)).ofLp 1 :=
      (contDiff_orientationVec_coe 1).comp contDiff_snd
    have hf1_eq : phaseLift f₁ = fun q : (Fin 2 → ℝ) × ℝ ↦
        4 + (z0 (fun i ↦ (q.1 i : UnitAddCircle))).re + (1 / 2 : ℝ) *
          ((z0 (fun i ↦ (q.1 i : UnitAddCircle))).re * (orientationVec (q.2 : AngleCircle)).ofLp 0 +
           (z0 (fun i ↦ (q.1 i : UnitAddCircle))).im *
             (orientationVec (q.2 : AngleCircle)).ofLp 1) :=
      funext fun q ↦ by rw [phaseLift_apply]
    rw [hf1_eq]
    exact (contDiff_const.add hcos_x_cd).add
      (contDiff_const.mul ((hcos_x_cd.mul h1).add (hsin_x_cd.mul h2)))
  have hf2_sm : IsSmoothPhase ⊤ f₂ := by
    rw [isSmoothPhase_iff]
    have h1 : ContDiff ℝ ⊤ fun q : (Fin 2 → ℝ) × ℝ ↦ (orientationVec (q.2 : AngleCircle)).ofLp 0 :=
      (contDiff_orientationVec_coe 0).comp contDiff_snd
    have hf2_eq : phaseLift f₂ = fun q : (Fin 2 → ℝ) × ℝ ↦
        phaseLift f₁ q + (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) *
          (z0 (fun i ↦ (q.1 i : UnitAddCircle))).re) *
          (2 * (orientationVec (q.2 : AngleCircle)).ofLp 0 ^ 2 - 1) :=
      funext fun q ↦ by rw [phaseLift_apply, phaseLift_apply]
    rw [hf2_eq]
    exact ((isSmoothPhase_iff ⊤ f₁).mp hf1_sm).add
      ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul hcos_x_cd))).mul
        ((contDiff_const.mul (h1.pow 2)).sub contDiff_const))
  have hρ_eq : ∀ x : SpatialTorus, spaceDensity f₁ x = spaceDensity f₂ x := by
    intro x
    obtain ⟨y, rfl⟩ := surjective_coe x
    rw [spaceDensity_apply, spaceDensity_apply,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
    have hdiff : (fun s : ℝ ↦ f₂ ((fun i ↦ (y i : UnitAddCircle)), (s : AngleCircle))) =
        fun s : ℝ ↦ f₁ ((fun i ↦ (y i : UnitAddCircle)), (s : AngleCircle)) +
          ((1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) *
            Real.cos (((2 : ℕ) : ℝ) * s) := funext fun s ↦ by
      dsimp only [f₂]
      rw [hz0_coe, Complex.exp_ofReal_mul_I_re, orientationVec_coe_zero,
        show ((2 : ℕ) : ℝ) * s = 2 * s by norm_num, Real.cos_two_mul]
    have hf1_cont : Continuous fun s : ℝ ↦
        f₁ ((fun i ↦ (y i : UnitAddCircle)), (s : AngleCircle)) :=
      (hf1_sm.continuous.comp ((continuous_const (y := (fun i ↦ (y i : UnitAddCircle)))).prodMk
        continuous_quotient_mk'))
    rw [hdiff, intervalIntegral.integral_add (hf1_cont.intervalIntegrable _ _)
      (intervalIntegrable_const_mul_cos _ 2), intervalIntegral.integral_const_mul,
      intervalIntegral_cos_mul_two_pi 2 (by decide)]
    ring
  have hp_eq : ∀ x : SpatialTorus, polarisation f₁ x = polarisation f₂ x := by
    intro x
    obtain ⟨y, rfl⟩ := surjective_coe x
    ext i
    rw [polarisation_apply_coord, polarisation_apply_coord,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
    have hf1_cont : Continuous fun s : ℝ ↦
        f₁ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) :=
      (hf1_sm.continuous.comp ((continuous_const (y := (fun j ↦ (y j : UnitAddCircle)))).prodMk
        continuous_quotient_mk'))
    fin_cases i
    · change (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi),
          f₁ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 0) =
        ∫ s : ℝ in (0 : ℝ)..(2 * Real.pi),
          f₂ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 0
      have hdiff : (fun s : ℝ ↦
          f₂ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 0) =
          fun s : ℝ ↦
            f₁ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
              (orientationVec (s : AngleCircle)).ofLp 0 +
            ((1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) *
              (Real.cos (2 * s) * Real.cos s) := funext fun s ↦ by
        dsimp only [f₂]
        rw [hz0_coe, Complex.exp_ofReal_mul_I_re, orientationVec_coe_zero, Real.cos_two_mul]
        ring
      have hi1 : IntervalIntegrable (fun s : ℝ ↦
          f₁ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 0) volume 0 (2 * Real.pi) :=
        (hf1_cont.mul (contDiff_orientationVec_coe (n := 0) 0).continuous).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s : ℝ ↦
          ((1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) *
            (Real.cos (2 * s) * Real.cos s)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).mul Real.continuous_cos)).intervalIntegrable _ _
      rw [hdiff, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral_cos_two_mul_cos_two_pi]
      ring
    · change (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi),
          f₁ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 1) =
        ∫ s : ℝ in (0 : ℝ)..(2 * Real.pi),
          f₂ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 1
      have hdiff : (fun s : ℝ ↦
          f₂ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 1) =
          fun s : ℝ ↦
            f₁ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
              (orientationVec (s : AngleCircle)).ofLp 1 +
            ((1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) *
              (Real.cos (2 * s) * Real.sin s) := funext fun s ↦ by
        dsimp only [f₂]
        rw [hz0_coe, Complex.exp_ofReal_mul_I_re, orientationVec_coe_zero, orientationVec_coe_one,
          Real.cos_two_mul]
        ring
      have hi1 : IntervalIntegrable (fun s : ℝ ↦
          f₁ ((fun j ↦ (y j : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 1) volume 0 (2 * Real.pi) :=
        (hf1_cont.mul (contDiff_orientationVec_coe (n := 0) 1).continuous).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s : ℝ ↦
          ((1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) *
            (Real.cos (2 * s) * Real.sin s)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).mul Real.continuous_sin)).intervalIntegrable _ _
      rw [hdiff, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral_cos_two_mul_sin_two_pi]
      ring
  have hP_diff : ∀ y : Fin 2 → ℝ,
      let x : SpatialTorus := fun i ↦ (y i : UnitAddCircle)
      orientationalSecondMoment f₂ x 0 0 - orientationalSecondMoment f₁ x 0 0 =
        (Real.pi / 4) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0)) := by
    intro y x
    have hc1 : Continuous fun θ : AngleCircle ↦
        f₁ (x, θ) * (orientationVec θ).ofLp 0 * (orientationVec θ).ofLp 0 :=
      ((hf1_sm.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)).mul
        (continuous_orientationVec_coord 0)).mul (continuous_orientationVec_coord 0)
    have hc2 : Continuous fun θ : AngleCircle ↦
        (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * (z0 x).re) *
          (2 * (orientationVec θ).ofLp 0 ^ 2 - 1) *
          (orientationVec θ).ofLp 0 * (orientationVec θ).ofLp 0 :=
      (((continuous_const.mul ((continuous_const.mul
        ((continuous_orientationVec_coord 0).pow 2)).sub continuous_const)).mul
        (continuous_orientationVec_coord 0)).mul (continuous_orientationVec_coord 0))
    have hsplit : (fun θ : AngleCircle ↦ f₂ (x, θ) * (orientationVec θ).ofLp 0 *
          (orientationVec θ).ofLp 0) =
        fun θ ↦ f₁ (x, θ) * (orientationVec θ).ofLp 0 * (orientationVec θ).ofLp 0 +
          (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * (z0 x).re) *
            (2 * (orientationVec θ).ofLp 0 ^ 2 - 1) *
            (orientationVec θ).ofLp 0 * (orientationVec θ).ofLp 0 := funext fun θ ↦ by
      dsimp only [f₂]; ring
    rw [orientationalSecondMoment_apply, orientationalSecondMoment_apply, hsplit,
      integral_add (integrable_angle hc1) (integrable_angle hc2), add_sub_cancel_left,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
    have htrig : (fun s : ℝ ↦
          (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * (z0 x).re) *
            (2 * (orientationVec (s : AngleCircle)).ofLp 0 ^ 2 - 1) *
            (orientationVec (s : AngleCircle)).ofLp 0 *
            (orientationVec (s : AngleCircle)).ofLp 0) =
        fun s : ℝ ↦
          ((1 / 8 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) +
          ((1 / 4 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) *
            Real.cos (((2 : ℕ) : ℝ) * s) +
          ((1 / 8 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) *
            Real.cos (((4 : ℕ) : ℝ) * s) := funext fun s ↦ by
      dsimp only [x]
      rw [hz0_coe, Complex.exp_ofReal_mul_I_re, orientationVec_coe_zero,
        show ((2 : ℕ) : ℝ) * s = 2 * s by norm_num,
        show ((4 : ℕ) : ℝ) * s = 4 * s by norm_num,
        show Real.cos (4 * s) = 2 * Real.cos (2 * s) ^ 2 - 1 from by
          rw [show 4 * s = 2 * (2 * s) by ring, Real.cos_two_mul],
        Real.cos_two_mul]
      ring
    rw [htrig,
      intervalIntegral.integral_add (intervalIntegrable_const.add
        (intervalIntegrable_const_mul_cos _ 2)) (intervalIntegrable_const_mul_cos _ 4),
      intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_const_mul_cos _ 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral_cos_mul_two_pi 2 (by decide),
      intervalIntegral_cos_mul_two_pi 4 (by decide)]
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
    ring
  have hP01_eq : ∀ x : SpatialTorus,
      orientationalSecondMoment f₂ x 0 1 = orientationalSecondMoment f₁ x 0 1 := by
    intro x
    obtain ⟨y, rfl⟩ := surjective_coe x
    rw [orientationalSecondMoment_apply, orientationalSecondMoment_apply,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
    have hsplit : (fun s : ℝ ↦
          f₂ ((fun i ↦ (y i : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 0 *
            (orientationVec (s : AngleCircle)).ofLp 1) =
        fun s : ℝ ↦
          f₁ ((fun i ↦ (y i : UnitAddCircle)), (s : AngleCircle)) *
            (orientationVec (s : AngleCircle)).ofLp 0 *
            (orientationVec (s : AngleCircle)).ofLp 1 +
          ((1 / 8 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) *
            Real.sin (((4 : ℕ) : ℝ) * s) := funext fun s ↦ by
      dsimp only [f₂]
      rw [hz0_coe, Complex.exp_ofReal_mul_I_re, orientationVec_coe_zero, orientationVec_coe_one,
        show ((4 : ℕ) : ℝ) * s = 2 * (2 * s) by ring, Real.sin_two_mul, Real.cos_two_mul,
        Real.sin_two_mul]
      ring
    have hf1_c : Continuous fun s : ℝ ↦
        f₁ ((fun i ↦ (y i : UnitAddCircle)), (s : AngleCircle)) :=
      hf1_sm.continuous.comp ((continuous_const (y := (fun i ↦ (y i : UnitAddCircle)))).prodMk
        continuous_quotient_mk')
    have hi1 : IntervalIntegrable (fun s : ℝ ↦
        f₁ ((fun i ↦ (y i : UnitAddCircle)), (s : AngleCircle)) *
          (orientationVec (s : AngleCircle)).ofLp 0 *
          (orientationVec (s : AngleCircle)).ofLp 1) volume 0 (2 * Real.pi) :=
      ((hf1_c.mul (contDiff_orientationVec_coe (n := 0) 0).continuous).mul
        (contDiff_orientationVec_coe (n := 0) 1).continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s : ℝ ↦
        ((1 / 8 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0))) *
          Real.sin (((4 : ℕ) : ℝ) * s)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hsin4 : (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.sin (((4 : ℕ) : ℝ) * s)) = 0 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦ -Real.cos (((4 : ℕ) : ℝ) * t) / 4)
            (Real.sin (((4 : ℕ) : ℝ) * s)) s := fun s _ ↦ by
        have h1 := ((Real.hasDerivAt_cos (((4 : ℕ) : ℝ) * s)).comp s
          ((hasDerivAt_id' s).const_mul ((4 : ℕ) : ℝ))).neg
        exact (h1.div_const 4).congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have h8pi : Real.cos (((4 : ℕ) : ℝ) * (2 * Real.pi)) = 1 := by
        simpa [zero_add] using Real.cos_add_nat_mul_two_pi 0 4
      rw [h8pi, show ((4 : ℕ) : ℝ) * (0 : ℝ) = 0 by norm_num, Real.cos_zero]
      ring
    rw [hsplit, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hsin4]
    ring
  refine ⟨f₁, f₂, hf1_sm, hf2_sm, ?_, ?_, hρ_eq, hp_eq, ?_, ?_⟩
  · intro ξ
    obtain ⟨y, hy⟩ := surjective_coe ξ.1
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective ξ.2
    have h_eq : f₁ ξ =
        4 + Real.cos (2 * Real.pi * y 0) + (1 / 2 : ℝ) * Real.cos (s - 2 * Real.pi * y 0) := by
      have hξ : ξ = (fun i ↦ (y i : UnitAddCircle), (s : AngleCircle)) :=
        Prod.ext hy.symm hs.symm
      rw [hξ]; dsimp only [f₁]
      rw [hz0_coe, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        orientationVec_coe_zero, orientationVec_coe_one, Real.cos_sub]
      ring
    rw [h_eq]
    have h1 : -1 ≤ Real.cos (2 * Real.pi * y 0) := Real.neg_one_le_cos _
    have h2 : -1 ≤ Real.cos (s - 2 * Real.pi * y 0) := Real.neg_one_le_cos _
    linarith
  · intro ξ
    obtain ⟨y, hy⟩ := surjective_coe ξ.1
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective ξ.2
    have h_eq : f₂ ξ =
        4 + Real.cos (2 * Real.pi * y 0) + (1 / 2 : ℝ) * Real.cos (s - 2 * Real.pi * y 0) +
          (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0)) * Real.cos (2 * s) := by
      have hξ : ξ = (fun i ↦ (y i : UnitAddCircle), (s : AngleCircle)) :=
        Prod.ext hy.symm hs.symm
      rw [hξ]; dsimp only [f₂, f₁]
      rw [hz0_coe, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        orientationVec_coe_zero, orientationVec_coe_one, Real.cos_sub, Real.cos_two_mul]
      ring
    rw [h_eq]
    have h1 : -1 ≤ Real.cos (2 * Real.pi * y 0) := Real.neg_one_le_cos _
    have h2 : -1 ≤ Real.cos (s - 2 * Real.pi * y 0) := Real.neg_one_le_cos _
    have h3 : -1 ≤ Real.cos (2 * s) := Real.neg_one_le_cos _
    have hnonneg : 0 ≤ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0) := by linarith
    have hmul : -(1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0)) ≤
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0)) * Real.cos (2 * s) := by
      nlinarith
    linarith
  · refine ⟨0, fun h_eq ↦ ?_⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h_eq
    have hp := hP_diff 0
    have hzero_eq : (fun i : Fin 2 ↦ (((0 : Fin 2 → ℝ) i) : UnitAddCircle)) = 0 := by
      ext i; simp
    rw [hzero_eq] at hp
    simp only [Pi.zero_apply, mul_zero, Real.cos_zero] at hp
    linarith [Real.pi_pos]
  · let y₀ : Fin 2 → ℝ := if 1 - φ * (12 * Real.pi) = 0 then ![1 / 3, 0] else ![1 / 4, 0]
    let x₀ : SpatialTorus := fun i ↦ (y₀ i : UnitAddCircle)
    refine ⟨x₀, 0, fun h_eq ↦ ?_⟩
    rw [integral_unrescaledModel3RHS_mul_orientationVec v₀ DT DR φ (hf1_sm.of_le le_top) x₀ 0,
      integral_unrescaledModel3RHS_mul_orientationVec v₀ DT DR φ (hf2_sm.of_le le_top) x₀ 0] at h_eq
    have hρ_fn : spaceDensity f₂ = spaceDensity f₁ := funext fun x ↦ (hρ_eq x).symm
    have hp_fn : polarisation f₂ = polarisation f₁ := funext fun x ↦ (hp_eq x).symm
    rw [hρ_fn, hp_fn] at h_eq
    have hdiff_zero :
        -v₀ * spatialDiv (fun y ↦ WithLp.toLp 2 fun j ↦
            (1 - φ * spaceDensity f₁ y) * orientationalSecondMoment f₂ y 0 j +
              φ * (polarisation f₁ y).ofLp 0 * (polarisation f₁ y).ofLp j) x₀ -
          -v₀ * spatialDiv (fun y ↦ WithLp.toLp 2 fun j ↦
            (1 - φ * spaceDensity f₁ y) * orientationalSecondMoment f₁ y 0 j +
              φ * (polarisation f₁ y).ofLp 0 * (polarisation f₁ y).ofLp j) x₀ = 0 := by
      linear_combination -h_eq
    have h_div_eq :
        spatialDiv (fun y ↦ WithLp.toLp 2 fun j ↦
            (1 - φ * spaceDensity f₁ y) * orientationalSecondMoment f₂ y 0 j +
              φ * (polarisation f₁ y).ofLp 0 * (polarisation f₁ y).ofLp j) x₀ -
          spatialDiv (fun y ↦ WithLp.toLp 2 fun j ↦
            (1 - φ * spaceDensity f₁ y) * orientationalSecondMoment f₁ y 0 j +
              φ * (polarisation f₁ y).ofLp 0 * (polarisation f₁ y).ofLp j) x₀ =
        torusPartDeriv (fun y ↦ (1 - φ * spaceDensity f₁ y) *
          (orientationalSecondMoment f₂ y 0 0 - orientationalSecondMoment f₁ y 0 0)) 0 x₀ := by
      have hcd_flux : ∀ g : PhaseTorus → ℝ, IsSmoothPhase 2 g → ∀ j : Fin 2,
          ContDiff ℝ 1 (torusLift fun y ↦
            (1 - φ * spaceDensity g y) * orientationalSecondMoment g y 0 j +
              φ * (polarisation g y).ofLp 0 * (polarisation g y).ofLp j) := fun g hg j ↦ by
        have hg1 := hg.of_le one_le_two
        have hρ := (isSmoothSpatial_iff 1 _).mp
          ((isSmoothSpatial_two_spaceDensity hg).of_le one_le_two)
        have h1m := torusLift_contDiff_sub (torusLift_contDiff_const 1)
          (torusLift_contDiff_const_mul φ hρ)
        have hP := contDiff_torusLift_orientationalSecondMoment (n := 1) hg1 0 j
        have hp0 := contDiff_torusLift_polarisation_coord (n := 1) hg1 0
        have hpj := contDiff_torusLift_polarisation_coord (n := 1) hg1 j
        exact torusLift_contDiff_add (torusLift_contDiff_mul h1m hP)
          (torusLift_contDiff_mul (torusLift_contDiff_const_mul φ hp0) hpj)
      have hcd1 := hcd_flux f₁ (hf1_sm.of_le le_top)
      have hcd2 : ∀ j : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦
          (1 - φ * spaceDensity f₁ y) * orientationalSecondMoment f₂ y 0 j +
            φ * (polarisation f₁ y).ofLp 0 * (polarisation f₁ y).ofLp j) := fun j ↦ by
        rw [show (fun y ↦ (1 - φ * spaceDensity f₁ y) * orientationalSecondMoment f₂ y 0 j +
            φ * (polarisation f₁ y).ofLp 0 * (polarisation f₁ y).ofLp j) =
          fun y ↦ (1 - φ * spaceDensity f₂ y) * orientationalSecondMoment f₂ y 0 j +
            φ * (polarisation f₂ y).ofLp 0 * (polarisation f₂ y).ofLp j from funext fun y ↦ by
          rw [hρ_fn, hp_fn]]
        exact hcd_flux f₂ (hf2_sm.of_le le_top) j
      rw [spatialDiv_apply, spatialDiv_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by ring]
      rw [← torusPartDeriv_sub_eq (hcd2 0) (hcd1 0), ← torusPartDeriv_sub_eq (hcd2 1) (hcd1 1)]
      have h1_zero : (fun y : SpatialTorus ↦
          ((1 - φ * spaceDensity f₁ y) * orientationalSecondMoment f₂ y 0 1 +
            φ * (polarisation f₁ y).ofLp 0 * (polarisation f₁ y).ofLp 1) -
          ((1 - φ * spaceDensity f₁ y) * orientationalSecondMoment f₁ y 0 1 +
            φ * (polarisation f₁ y).ofLp 0 * (polarisation f₁ y).ofLp 1)) = fun _ ↦ 0 :=
        funext fun y ↦ by rw [hP01_eq y]; ring
      rw [h1_zero, torusPartDeriv_apply (g := fun _ ↦ 0), deriv_const', add_zero]
      congr 1
      ext y
      ring
    have hρ_eval : ∀ y : Fin 2 → ℝ,
        spaceDensity f₁ (fun i ↦ (y i : UnitAddCircle)) =
          2 * Real.pi * (4 + Real.cos (2 * Real.pi * y 0)) := by
      intro y
      rw [spaceDensity_apply, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
      have h_eq : (fun s : ℝ ↦ f₁ ((fun i ↦ (y i : UnitAddCircle)), (s : AngleCircle))) =
          fun s : ℝ ↦ (4 + Real.cos (2 * Real.pi * y 0)) +
            (1 / 2 : ℝ) * Real.cos (s - 2 * Real.pi * y 0) := funext fun s ↦ by
        dsimp only [f₁]
        rw [hz0_coe, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          orientationVec_coe_zero, orientationVec_coe_one, Real.cos_sub]
        ring
      have hi2 : IntervalIntegrable (fun s : ℝ ↦
          (1 / 2 : ℝ) * Real.cos (s - 2 * Real.pi * y 0)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_id.sub continuous_const))).intervalIntegrable _ _
      rw [h_eq, intervalIntegral.integral_add intervalIntegrable_const hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral_cos_sub_two_pi]
      simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
    have hderiv_val :
        torusPartDeriv (fun y ↦ (1 - φ * spaceDensity f₁ y) *
          (orientationalSecondMoment f₂ y 0 0 - orientationalSecondMoment f₁ y 0 0)) 0 x₀ =
        -(Real.pi ^ 2 / 4) * Real.sin (2 * Real.pi * y₀ 0) *
          (1 - φ * (12 * Real.pi) - φ * (4 * Real.pi) * Real.cos (2 * Real.pi * y₀ 0)) := by
      rw [show x₀ = (fun i ↦ (y₀ i : UnitAddCircle)) from rfl, torusPartDeriv_coe]
      have hfn : (fun s : ℝ ↦ torusLift (fun y ↦ (1 - φ * spaceDensity f₁ y) *
            (orientationalSecondMoment f₂ y 0 0 - orientationalSecondMoment f₁ y 0 0))
            (Function.update y₀ 0 s)) =
          fun s : ℝ ↦
            (1 - φ * (2 * Real.pi * (4 + Real.cos (2 * Real.pi * s)))) *
            ((Real.pi / 4) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * s))) := funext fun s ↦ by
        simp only [torusLift_apply]
        have hupd0 : (Function.update y₀ 0 s) 0 = s := Function.update_self 0 s y₀
        rw [hρ_eval (Function.update y₀ 0 s), hP_diff (Function.update y₀ 0 s), hupd0]
      rw [hfn]
      have hd1 : HasDerivAt (fun s : ℝ ↦
          1 - φ * (2 * Real.pi * (4 + Real.cos (2 * Real.pi * s))))
          (φ * (4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * (y₀ 0))) (y₀ 0) := by
        have hcos := (Real.hasDerivAt_cos (2 * Real.pi * (y₀ 0))).comp (y₀ 0)
          ((hasDerivAt_id (y₀ 0)).const_mul (2 * Real.pi))
        exact (((hcos.const_add 4).const_mul (2 * Real.pi)).const_mul φ).const_sub 1
          |>.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦
          (Real.pi / 4) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * s)))
          (-(Real.pi ^ 2 / 4) * Real.sin (2 * Real.pi * (y₀ 0))) (y₀ 0) := by
        have hcos := (Real.hasDerivAt_cos (2 * Real.pi * (y₀ 0))).comp (y₀ 0)
          ((hasDerivAt_id (y₀ 0)).const_mul (2 * Real.pi))
        exact (((hcos.const_mul (1 / 2 : ℝ)).const_add 1).const_mul (Real.pi / 4))
          |>.congr_deriv (by ring)
      rw [show (fun s : ℝ ↦ (1 - φ * (2 * Real.pi * (4 + Real.cos (2 * Real.pi * s)))) *
            ((Real.pi / 4) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * s)))) =
          (fun s ↦ 1 - φ * (2 * Real.pi * (4 + Real.cos (2 * Real.pi * s)))) *
            fun s ↦ (Real.pi / 4) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * s)) from rfl,
        (hd1.mul hd2).deriv]
      ring
    have hderiv_ne : -(Real.pi ^ 2 / 4) * Real.sin (2 * Real.pi * y₀ 0) *
        (1 - φ * (12 * Real.pi) - φ * (4 * Real.pi) * Real.cos (2 * Real.pi * y₀ 0)) ≠ 0 := by
      by_cases h12 : 1 - φ * (12 * Real.pi) = 0
      · have hy0 : y₀ = ![1 / 3, 0] := ite_eq_left_iff.mpr fun h ↦ (h h12).elim
        have harg : 2 * Real.pi * y₀ 0 = 2 * Real.pi / 3 := by
          rw [hy0]; simp only [Matrix.cons_val_zero]; ring
        rw [harg, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
        have hfac : 1 - φ * (12 * Real.pi) - φ * (4 * Real.pi) * -(1 / 2) = 1 / 6 := by linarith
        rw [hfac]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity))
          (by norm_num)
      · have hy0 : y₀ = ![1 / 4, 0] := ite_eq_right_iff.mpr fun h ↦ (h12 h).elim
        have harg : 2 * Real.pi * y₀ 0 = Real.pi / 2 := by
          rw [hy0]; simp only [Matrix.cons_val_zero]; ring
        rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, sub_zero]
        exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) h12
    have hprod_zero :
        -v₀ * (-(Real.pi ^ 2 / 4) * Real.sin (2 * Real.pi * y₀ 0) *
          (1 - φ * (12 * Real.pi) - φ * (4 * Real.pi) * Real.cos (2 * Real.pi * y₀ 0))) = 0 := by
      rw [← hderiv_val, ← h_div_eq]
      linear_combination hdiff_zero
    rcases mul_eq_zero.mp hprod_zero with hv | hd
    · exact hv₀ (neg_eq_zero.mp hv)
    · exact hderiv_ne hd

end Papers.arxiv_2110_07054
end
