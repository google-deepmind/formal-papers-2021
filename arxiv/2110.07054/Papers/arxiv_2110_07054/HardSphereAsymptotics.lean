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

public import Papers.arxiv_2110_07054.HardSphereInner

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hard-Sphere Contact-Surface Integral and Derivation of Model 3

This module evaluates the inner-expansion contact-surface integral on the unit collision circle
`‖x̃‖ = 1` and identifies the resulting macroscopic equation with `unrescaledModel3RHS` for *Phase
Separation in Systems of Interacting Active Brownian Particles* (`arXiv:2110.07054v4`), verified
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.hsInnerOrder1Sol_orientationVec`: exact evaluation of the `O(ε)`
  exterior dipole profile on the unit collision circle.
* `Papers.arxiv_2110_07054.hsContactIntegral`,
  `Papers.arxiv_2110_07054.hsContactIntegral_eq`: exact evaluation of the contact-surface
  integral as `(π / 2) ε² ∇_x · (3 D_T f ∇_x ρ - D_T ρ ∇_x f + v₀ f (ρ e(θ₁) - p))`.
* `Papers.arxiv_2110_07054.freeABPRHS_add_hsContactIntegral_eq_unrescaledModel3RHS`: exact
  identification of the free active Brownian operator plus `(N - 1)` contact integrals with
  `unrescaledModel3RHS v₀ DT DR φ f`.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`, Section 2.3):
  `\label{integral_hs}`, and `\label{model42}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter Gradient InnerProductSpace MeasureTheory Real Set Topology
open TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

private def vec2Coord (i : Fin 2) : Vec2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

/-! ### Contact-surface integral evaluation and derivation of Model 3 -/

/-- Exact value of the `O(ε)` exterior dipole profile on the unit collision circle
`x̃ = e(ψ)`: `F̃^{(1)}(e(ψ)) = ⟨e(ψ), 2 • B - A⟩`. -/
theorem hsInnerOrder1Sol_orientationVec (A B : Vec2) (ψ : AngleCircle) :
    hsInnerOrder1Sol A B (orientationVec ψ) = ⟪orientationVec ψ, (2 : ℝ) • B - A⟫ := by
  simp only [hsInnerOrder1Sol_apply, norm_orientationVec, one_pow, inv_one, one_smul]
  rw [inner_add_left, inner_sub_right, inner_sub_right, inner_smul_right]; ring

/-- The inner-expansion contact-surface integral
`ℐ(x, θ₁) = ε D_T ∫_0^{2π} ∫_0^{2π} ⟨∇_x(F^{(0)} + ε F^{(1)}(e(ψ))), e(ψ)⟩ dψ dθ̃`
(using `n₂ = -e(ψ)`, `dS = ε dψ`, and `∇_{x₁} F₂ + ∇_{x₂} F₂ = ∇_{x̃₁} F̃`). -/
def hsContactIntegral (DT v₀ ε : ℝ) (f : PhaseTorus → ℝ) (x : SpatialTorus)
    (θ₁ : AngleCircle) : ℝ :=
  ε * DT * ∫ θt : AngleCircle, ∫ ψ : AngleCircle,
    ⟪spatialGrad (fun x₁ ↦ f (x₁, θ₁) * f (x₁, θ₁ + θt) +
      ε * hsInnerOrder1Sol (hsVectorA DT v₀ f x₁ θ₁ θt)
        (hsVectorB f x₁ θ₁ θt) (orientationVec ψ)) x,
      orientationVec ψ⟫

theorem hsContactIntegral_def (DT v₀ ε : ℝ) (f : PhaseTorus → ℝ) (x : SpatialTorus)
    (θ₁ : AngleCircle) :
    hsContactIntegral DT v₀ ε f x θ₁ =
      ε * DT * ∫ θt : AngleCircle, ∫ ψ : AngleCircle,
        ⟪spatialGrad (fun x₁ ↦ f (x₁, θ₁) * f (x₁, θ₁ + θt) +
          ε * hsInnerOrder1Sol (hsVectorA DT v₀ f x₁ θ₁ θt)
            (hsVectorB f x₁ θ₁ θt) (orientationVec ψ)) x,
          orientationVec ψ⟫ := by rfl

/-- Physical two-particle contact-surface integral on the collision circle
`x₂(ψ) = x₁ + ε e(ψ)` with arc-length element `ε dψ` and outward normal `n₂(ψ) = -e(ψ)`
from `hsAvailableDomain ε x₁`:
`-D_T ∫_0^{2π} ∫_0^{2π} ⟨∇_{x₁} F₂ + ∇_{x₂} F₂, n₂(ψ)⟩ ε dψ dθ̃`. -/
def hsPhysicalContactIntegral (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ)
    (DT ε : ℝ) (x₁ : Vec2) (θ₁ : ℝ) : ℝ :=
  let F₂ : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ := fun p₁ p₂ ↦
    Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2);
  -DT * ∫ θt : ℝ in (0 : ℝ)..(2 * Real.pi), ∫ ψ : ℝ in (0 : ℝ)..(2 * Real.pi),
    let xt := orientationVec (ψ : AngleCircle); let x₂ := x₁ + ε • xt; let θ₂ := θ₁ + θt;
    let g₁ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y₁ ↦ F₂ (y₁, θ₁) (x₂, θ₂)) x₁ (EuclideanSpace.single i 1);
    let g₂ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y₂ ↦ F₂ (x₁, θ₁) (y₂, θ₂)) x₂ (EuclideanSpace.single i 1);
    ⟪g₁ + g₂, -xt⟫ * ε

theorem hsPhysicalContactIntegral_def (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ)
    (DT ε : ℝ) (x₁ : Vec2) (θ₁ : ℝ) :
    hsPhysicalContactIntegral Ftilde DT ε x₁ θ₁ =
      let F₂ : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ := fun p₁ p₂ ↦
        Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2);
      -DT * ∫ θt : ℝ in (0 : ℝ)..(2 * Real.pi), ∫ ψ : ℝ in (0 : ℝ)..(2 * Real.pi),
        let xt := orientationVec (ψ : AngleCircle); let x₂ := x₁ + ε • xt; let θ₂ := θ₁ + θt;
        let g₁ : Vec2 := WithLp.toLp 2 fun i ↦
          fderiv ℝ (fun y₁ ↦ F₂ (y₁, θ₁) (x₂, θ₂)) x₁ (EuclideanSpace.single i 1);
        let g₂ : Vec2 := WithLp.toLp 2 fun i ↦
          fderiv ℝ (fun y₂ ↦ F₂ (x₁, θ₁) (y₂, θ₂)) x₂ (EuclideanSpace.single i 1);
        ⟪g₁ + g₂, -xt⟫ * ε := by rfl

private lemma vec2_fderiv_torusLift_eq {g : SpatialTorus → ℝ} (hg : ContDiff ℝ 1 (torusLift g))
    (z : Vec2) (i : Fin 2) :
    fderiv ℝ (fun y : Vec2 ↦ g fun j ↦ (y.ofLp j : UnitAddCircle)) z
        (EuclideanSpace.single i 1) =
      torusPartDeriv g i fun j ↦ (z.ofLp j : UnitAddCircle) := by
  let L : Vec2 ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have hfn : (fun y : Vec2 ↦ g fun j ↦ (y.ofLp j : UnitAddCircle)) = torusLift g ∘ L :=
    funext fun y ↦ (torusLift_apply g (L y)).symm
  have hd : HasFDerivAt (torusLift g ∘ L)
      ((fderiv ℝ (torusLift g) (L z)).comp L.toContinuousLinearMap) z :=
    (hg.differentiable one_ne_zero (L z)).hasFDerivAt.comp z L.hasFDerivAt
  rw [hfn, hd.fderiv, ContinuousLinearMap.comp_apply]
  have hLz : L (EuclideanSpace.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
    ext j
    simp only [L, PiLp.continuousLinearEquiv_apply, EuclideanSpace.single, PiLp.single_apply,
      Pi.single_apply]
  change (fderiv ℝ (torusLift g) (L z)) (L (EuclideanSpace.single i (1 : ℝ))) = _
  rw [hLz, ← torusPartDeriv_coe_eq_fderiv (hg.differentiable one_ne_zero (L z))]; rfl

/-- Exact geometric bridge from the physical two-particle contact integral
`hsPhysicalContactIntegral` (using `n₂(ψ) = -e(ψ)`, `dS = ε dψ`, and `∇_{x₁} F₂ + ∇_{x₂} F₂`
reduced via `innerCoord_sum_spatialGrad_eq`) to `hsContactIntegral` when
`F̃(y₁, ϑ₁, x̃, θ̃) = f(y₁, ϑ₁) f(y₁, ϑ₁ + θ̃) + ε F̃^{(1)}(A(y₁, ϑ₁, θ̃), B(y₁, ϑ₁, θ̃), x̃)`. -/
theorem hsPhysicalContactIntegral_eq_hsContactIntegral
    (DT v₀ ε : ℝ) (hε : ε ≠ 0) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (y₁ : Fin 2 → ℝ) (θ₁ : ℝ) :
    let proj : Vec2 → SpatialTorus := fun y i ↦ (y.ofLp i : UnitAddCircle)
    let x₁ : Vec2 := WithLp.toLp 2 y₁
    let xT : SpatialTorus := proj x₁
    let Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ := fun p₁ p₂ ↦
      f (proj p₁.1, (p₁.2 : AngleCircle)) *
          f (proj p₁.1, (p₁.2 : AngleCircle) + (p₂.2 : AngleCircle)) +
        ε * hsInnerOrder1Sol
          (hsVectorA DT v₀ f (proj p₁.1) (p₁.2 : AngleCircle) (p₂.2 : AngleCircle))
          (hsVectorB f (proj p₁.1) (p₁.2 : AngleCircle) (p₂.2 : AngleCircle)) p₂.1
    hsPhysicalContactIntegral Ftilde DT ε x₁ θ₁ =
      hsContactIntegral DT v₀ ε f xT (θ₁ : AngleCircle) := by
  intro proj x₁ xT Ftilde
  by_cases hDT : DT = 0
  · subst hDT; simp [hsPhysicalContactIntegral_def, hsContactIntegral_def]
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  let L : Vec2 ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have hf2' : ContDiff ℝ 2 (phaseLift f) := (isSmoothPhase_iff 2 f).mp hf
  have hf1' : ContDiff ℝ 1 (phaseLift f) := hf2'.of_le one_le_two
  have hphi0 : ContDiff ℝ 1 fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦ phaseLift f (L p.1.1, p.1.2) :=
    hf1'.comp ((L.contDiff.comp contDiff_fst.fst).prodMk contDiff_fst.snd)
  have hphi1 : ContDiff ℝ 1 fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
      phaseLift f (L p.1.1, p.1.2 + p.2.2) :=
    hf1'.comp ((L.contDiff.comp contDiff_fst.fst).prodMk (contDiff_fst.snd.add contDiff_snd.snd))
  have hgrad0_cd : ∀ i : Fin 2, ContDiff ℝ 1 fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
      fderiv ℝ (phaseLift f) (L p.1.1, p.1.2) (Pi.single i 1, 0) := fun i ↦
    (((hf2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _).fderiv_right le_rfl).comp
      ((L.contDiff.comp contDiff_fst.fst).prodMk contDiff_fst.snd)).clm_apply contDiff_const
  have hgrad1_cd : ∀ i : Fin 2, ContDiff ℝ 1 fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
      fderiv ℝ (phaseLift f) (L p.1.1, p.1.2 + p.2.2) (Pi.single i 1, 0) := fun i ↦
    (((hf2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _).fderiv_right le_rfl).comp
      ((L.contDiff.comp contDiff_fst.fst).prodMk
        (contDiff_fst.snd.add contDiff_snd.snd))).clm_apply contDiff_const
  have hg_eq : ∀ (y : Vec2) (s : ℝ) (i : Fin 2),
      (phaseGradX f (proj y, (s : AngleCircle))).ofLp i =
        fderiv ℝ (phaseLift f) (L y, s) (Pi.single i 1, 0) := fun y s i ↦ by
    have hcomp_lift : torusLift (fun x ↦ f (x, (s : AngleCircle))) =
        fun w : Fin 2 → ℝ ↦ phaseLift f (w, s) := funext fun w ↦ by
      rw [torusLift_apply, phaseLift_apply]
    have h2 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ phaseLift f (w, s))
        ((fderiv ℝ (phaseLift f) (L y, s)).comp
          ((ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).prod 0)) (L y) :=
      ((hf2'.differentiable two_ne_zero (L y, s)).hasFDerivAt).comp (L y)
        ((hasFDerivAt_id (L y)).prodMk (hasFDerivAt_const s (L y)))
    rw [phaseGradX_apply_coord]
    change torusPartDeriv (fun x ↦ f (x, (s : AngleCircle))) i
      (fun j ↦ ((L y) j : UnitAddCircle)) = _
    rw [torusPartDeriv_coe_eq_fderiv (by rw [hcomp_lift]; exact h2.differentiableAt),
      hcomp_lift, h2.fderiv]; rfl
  have hW_cd : ∀ i : Fin 2, ContDiff ℝ 1 fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
      ((2 : ℝ) • hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle) -
        hsVectorA DT v₀ f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)).ofLp i :=
    fun i ↦ by
      have hrel : ContDiff ℝ 1 fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
          (orientationVec (p.1.2 : AngleCircle)).ofLp i -
            (orientationVec ((p.1.2 + p.2.2 : ℝ) : AngleCircle)).ofLp i :=
        ((contDiff_orientationVec_coe i).comp contDiff_fst.snd).sub
          ((contDiff_orientationVec_coe i).comp (contDiff_fst.snd.add contDiff_snd.snd))
      have heq : (fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
            ((2 : ℝ) • hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle) -
              hsVectorA DT v₀ f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)).ofLp i) =
          fun p ↦ (3 / 2 : ℝ) * (phaseLift f (L p.1.1, p.1.2) *
              fderiv ℝ (phaseLift f) (L p.1.1, p.1.2 + p.2.2) (Pi.single i 1, 0)) -
            (1 / 2 : ℝ) * (phaseLift f (L p.1.1, p.1.2 + p.2.2) *
              fderiv ℝ (phaseLift f) (L p.1.1, p.1.2) (Pi.single i 1, 0)) +
            (v₀ / (2 * DT)) * (phaseLift f (L p.1.1, p.1.2) *
              phaseLift f (L p.1.1, p.1.2 + p.2.2) *
              ((orientationVec (p.1.2 : AngleCircle)).ofLp i -
                (orientationVec ((p.1.2 + p.2.2 : ℝ) : AngleCircle)).ofLp i)) :=
        funext fun p ↦ by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsVectorB_def, hsVectorA_def,
            spatialGrad_apply_coord, relOrientationVec_apply, phaseLift_apply, proj]
          rw [torusPartDeriv_mul (contDiff_torusLift_slice hf1 (p.1.2 : AngleCircle))
            (contDiff_torusLift_slice hf1 ((p.1.2 : AngleCircle) + (p.2.2 : AngleCircle))) i
            (proj p.1.1),
            ← phaseGradX_apply_coord f (proj p.1.1, (p.1.2 : AngleCircle)) i,
            ← phaseGradX_apply_coord f (proj p.1.1, (p.1.2 : AngleCircle) +
              (p.2.2 : AngleCircle)) i,
            ← QuotientAddGroup.mk_add, hg_eq p.1.1 p.1.2 i, hg_eq p.1.1 (p.1.2 + p.2.2) i]
          simp only [L, PiLp.continuousLinearEquiv_apply]
          field_simp [hDT]; ring
      rw [heq]
      exact ((contDiff_const.mul (hphi0.mul (hgrad1_cd i))).sub
        (contDiff_const.mul (hphi1.mul (hgrad0_cd i)))).add
        (contDiff_const.mul ((hphi0.mul hphi1).mul hrel))
  have hFt_diff : ∀ (θt ψ : ℝ), DifferentiableAt ℝ (Function.uncurry Ftilde)
      ((x₁, θ₁), (orientationVec (ψ : AngleCircle), θt)) := fun θt ψ ↦ by
    let xt := orientationVec (ψ : AngleCircle)
    have hxt_ne : xt ≠ 0 := fun h0 ↦ by
      have hnorm : ‖xt‖ = 1 := norm_orientationVec (ψ : AngleCircle)
      rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hF0_cd : ContDiff ℝ 1 fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
        f (proj p.1.1, (p.1.2 : AngleCircle)) *
          f (proj p.1.1, (p.1.2 : AngleCircle) + (p.2.2 : AngleCircle)) := by
      rw [show (fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦ f (proj p.1.1, (p.1.2 : AngleCircle)) *
          f (proj p.1.1, (p.1.2 : AngleCircle) + (p.2.2 : AngleCircle))) =
          fun p ↦ phaseLift f (L p.1.1, p.1.2) * phaseLift f (L p.1.1, p.1.2 + p.2.2) from
        funext fun p ↦ by simp [phaseLift_apply, proj, L, QuotientAddGroup.mk_add]]
      exact hphi0.mul hphi1
    let Wfn : (Vec2 × ℝ) × (Vec2 × ℝ) → Vec2 := fun p ↦
      (2 : ℝ) • hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle) -
        hsVectorA DT v₀ f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)
    have hW_vec_cd : ContDiff ℝ 1 Wfn := L.symm.contDiff.comp (contDiff_pi.2 hW_cd)
    have hB_diff : DifferentiableAt ℝ (fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
        hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle))
        ((x₁, θ₁), (xt, θt)) := by
      have hB_cd : ContDiff ℝ 1 fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
          hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle) := by
        rw [show (fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
              hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)) =
            L.symm ∘ fun p i ↦ phaseLift f (L p.1.1, p.1.2) *
              fderiv ℝ (phaseLift f) (L p.1.1, p.1.2 + p.2.2) (Pi.single i 1, 0) from by
          ext p i
          simp only [Function.comp_apply, L, PiLp.continuousLinearEquiv_symm_apply,
            WithLp.ofLp_toLp, hsVectorB_def, PiLp.smul_apply, smul_eq_mul]
          rw [← QuotientAddGroup.mk_add, hg_eq p.1.1 (p.1.2 + p.2.2) i, phaseLift_apply]
          simp [proj, L]]
        exact L.symm.contDiff.comp (contDiff_pi.2 fun i ↦ hphi0.mul (hgrad1_cd i))
      exact hB_cd.differentiable one_ne_zero _
    have hx2_diff : DifferentiableAt ℝ (fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦ p.2.1)
        ((x₁, θ₁), (xt, θt)) := differentiableAt_snd.fst
    have hnorm_diff : DifferentiableAt ℝ (fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
        (‖p.2.1‖ ^ 2)⁻¹) ((x₁, θ₁), (xt, θt)) :=
      ((hasStrictFDerivAt_norm_sq xt).hasFDerivAt.differentiableAt.comp
        ((x₁, θ₁), (xt, θt)) hx2_diff).inv (by
          dsimp only [Function.comp_apply]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hxt_ne))
    have heq_all : (fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
        hsInnerOrder1Sol
          (hsVectorA DT v₀ f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle))
          (hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)) p.2.1) =
        fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
          ⟪p.2.1, hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)⟫ +
            (‖p.2.1‖ ^ 2)⁻¹ * ⟪p.2.1, Wfn p -
              hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)⟫ :=
      funext fun p ↦ by
        simp only [Wfn, hsInnerOrder1Sol_apply, inner_add_left, inner_smul_left,
          RCLike.conj_to_real]
        have h1 : ⟪p.2.1,
          hsVectorA DT v₀ f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)⟫ +
            ⟪p.2.1, hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle) -
              hsVectorA DT v₀ f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)⟫ =
            ⟪p.2.1, hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)⟫ := by
          rw [inner_sub_right]; ring
        have h2 : Wfn p - hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle) =
            hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle) -
              hsVectorA DT v₀ f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle) := by
          simp only [Wfn, two_smul]; abel
        rw [h2]; linarith
    have hDip_diff : DifferentiableAt ℝ (fun p : (Vec2 × ℝ) × (Vec2 × ℝ) ↦
        hsInnerOrder1Sol
          (hsVectorA DT v₀ f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle))
          (hsVectorB f (proj p.1.1) (p.1.2 : AngleCircle) (p.2.2 : AngleCircle)) p.2.1)
        ((x₁, θ₁), (xt, θt)) := by
      rw [heq_all]
      exact (DifferentiableAt.inner ℝ hx2_diff hB_diff).add
        (hnorm_diff.mul (DifferentiableAt.inner ℝ hx2_diff
          ((hW_vec_cd.differentiable one_ne_zero _).sub hB_diff)))
    exact (hF0_cd.differentiable one_ne_zero _).add (hDip_diff.const_mul ε)
  have hpoint : ∀ (θt ψ : ℝ),
      (let xt := orientationVec (ψ : AngleCircle); let x₂ := x₁ + ε • xt; let θ₂ := θ₁ + θt;
       let F₂ : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ :=
         fun p₁ p₂ ↦ Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2);
       let g₁ : Vec2 := WithLp.toLp 2 fun i ↦
         fderiv ℝ (fun y₁ ↦ F₂ (y₁, θ₁) (x₂, θ₂)) x₁ (EuclideanSpace.single i 1);
       let g₂ : Vec2 := WithLp.toLp 2 fun i ↦
         fderiv ℝ (fun y₂ ↦ F₂ (x₁, θ₁) (y₂, θ₂)) x₂ (EuclideanSpace.single i 1);
       ⟪g₁ + g₂, -xt⟫ * ε) =
      -ε * ⟪spatialGrad (fun z₁ ↦ f (z₁, (θ₁ : AngleCircle)) *
          f (z₁, (θ₁ : AngleCircle) + (θt : AngleCircle)) +
        ε * hsInnerOrder1Sol (hsVectorA DT v₀ f z₁ (θ₁ : AngleCircle) (θt : AngleCircle))
          (hsVectorB f z₁ (θ₁ : AngleCircle) (θt : AngleCircle))
          (orientationVec (ψ : AngleCircle))) xT, orientationVec (ψ : AngleCircle)⟫ := fun θt ψ ↦ by
    dsimp only
    set xt := orientationVec (ψ : AngleCircle); set x₂ := x₁ + ε • xt; set θ₂ := θ₁ + θt
    have hx_eq : ε⁻¹ • (x₂ - x₁) = xt := by simp [x₂, smul_smul, inv_mul_cancel₀ hε]
    have hθ_eq : θ₂ - θ₁ = θt := by simp [θ₂]
    have hdiff_pt : DifferentiableAt ℝ (Function.uncurry Ftilde)
        ((x₁, θ₁), (ε⁻¹ • (x₂ - x₁), θ₂ - θ₁)) := by rw [hx_eq, hθ_eq]; exact hFt_diff θt ψ
    have hgrad_sum :
        (WithLp.toLp 2 fun i ↦ fderiv ℝ (fun y₁ ↦ Ftilde (y₁, θ₁) (ε⁻¹ • (x₂ - y₁), θ₂ - θ₁)) x₁
          (EuclideanSpace.single i 1)) +
        (WithLp.toLp 2 fun i ↦ fderiv ℝ (fun y₂ ↦ Ftilde (x₁, θ₁) (ε⁻¹ • (y₂ - x₁), θ₂ - θ₁)) x₂
          (EuclideanSpace.single i 1)) =
        spatialGrad (fun z₁ ↦ f (z₁, (θ₁ : AngleCircle)) *
            f (z₁, (θ₁ : AngleCircle) + (θt : AngleCircle)) +
          ε * hsInnerOrder1Sol (hsVectorA DT v₀ f z₁ (θ₁ : AngleCircle) (θt : AngleCircle))
            (hsVectorB f z₁ (θ₁ : AngleCircle) (θt : AngleCircle)) xt) xT := by
      ext i; rw [PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, spatialGrad_apply_coord]
      have hchain := innerCoord_sum_spatialGrad_eq Ftilde hε x₁ x₂ θ₁ θ₂ hdiff_pt i
      dsimp only at hchain; rw [hchain, hx_eq, hθ_eq]
      let g_torus : SpatialTorus → ℝ := fun z₁ ↦ f (z₁, (θ₁ : AngleCircle)) *
        f (z₁, (θ₁ : AngleCircle) + (θt : AngleCircle)) + ε * hsInnerOrder1Sol
          (hsVectorA DT v₀ f z₁ (θ₁ : AngleCircle) (θt : AngleCircle))
          (hsVectorB f z₁ (θ₁ : AngleCircle) (θt : AngleCircle)) xt
      have hg_cd : ContDiff ℝ 1 (torusLift g_torus) := by
        have harg : ContDiff ℝ 1 fun w : Fin 2 → ℝ ↦ ((L.symm w, θ₁), ((0 : Vec2), θt)) :=
          (L.symm.contDiff.prodMk (contDiff_const (c := θ₁))).prodMk
            ((contDiff_const (c := (0 : Vec2))).prodMk (contDiff_const (c := θt)))
        have hW_sub : ContDiff ℝ 1 fun w : Fin 2 → ℝ ↦
            ((2 : ℝ) • hsVectorB f (proj (L.symm w)) (θ₁ : AngleCircle) (θt : AngleCircle) -
              hsVectorA DT v₀ f (proj (L.symm w)) (θ₁ : AngleCircle) (θt : AngleCircle)) :=
          L.symm.contDiff.comp (contDiff_pi.2 fun j ↦ (hW_cd j).comp harg)
        have h0_sub : ContDiff ℝ 1 fun w : Fin 2 → ℝ ↦ f (proj (L.symm w), (θ₁ : AngleCircle)) *
            f (proj (L.symm w), (θ₁ : AngleCircle) + (θt : AngleCircle)) := by
          rw [show (fun w : Fin 2 → ℝ ↦ f (proj (L.symm w), (θ₁ : AngleCircle)) *
              f (proj (L.symm w), (θ₁ : AngleCircle) + (θt : AngleCircle))) =
              fun w ↦ phaseLift f (L (L.symm w), θ₁) *
                phaseLift f (L (L.symm w), θ₁ + θt) from funext fun w ↦ by
            simp only [phaseLift_apply, proj, ContinuousLinearEquiv.apply_symm_apply,
              QuotientAddGroup.mk_add]; simp [L]]
          exact (hphi0.mul hphi1).comp harg
        have h_eq : torusLift g_torus = fun w : Fin 2 → ℝ ↦
            (f (proj (L.symm w), (θ₁ : AngleCircle)) *
              f (proj (L.symm w), (θ₁ : AngleCircle) + (θt : AngleCircle))) +
              ε * ⟪xt, (2 : ℝ) • hsVectorB f (proj (L.symm w)) (θ₁ : AngleCircle)
                (θt : AngleCircle) -
                hsVectorA DT v₀ f (proj (L.symm w)) (θ₁ : AngleCircle) (θt : AngleCircle)⟫ :=
          funext fun w ↦ by
            have hproj : proj (L.symm w) = fun j ↦ (w j : UnitAddCircle) := by simp [proj, L]
            rw [torusLift_apply]; dsimp only [g_torus]; rw [← hproj]
            exact congrArg (_ + ε * ·) (hsInnerOrder1Sol_orientationVec _ _ (ψ : AngleCircle))
        rw [h_eq]
        exact h0_sub.add ((contDiff_const (c := ε)).mul (ContDiff.inner ℝ contDiff_const hW_sub))
      have hfn_eq : (fun xt₁ : Vec2 ↦ Ftilde (xt₁, θ₁) (xt, θt)) =
          fun y : Vec2 ↦ g_torus fun j ↦ (y.ofLp j : UnitAddCircle) :=
        funext fun y ↦ by simp [Ftilde, g_torus, proj]
      rw [hfn_eq, vec2_fderiv_torusLift_eq hg_cd x₁ i]
    rw [hgrad_sum, inner_neg_right]; ring
  let G_fn : AngleCircle → AngleCircle → ℝ := fun θt ψ ↦
    ⟪spatialGrad (fun z₁ ↦ f (z₁, (θ₁ : AngleCircle)) * f (z₁, (θ₁ : AngleCircle) + θt) +
      ε * hsInnerOrder1Sol (hsVectorA DT v₀ f z₁ (θ₁ : AngleCircle) θt)
        (hsVectorB f z₁ (θ₁ : AngleCircle) θt) (orientationVec ψ)) xT, orientationVec ψ⟫
  rw [hsPhysicalContactIntegral_def, hsContactIntegral_def]
  simp_rw [hpoint]
  have hinner_eq : ∀ θt : ℝ, (∫ ψ : ℝ in (0 : ℝ)..(2 * Real.pi), -ε * G_fn (θt : AngleCircle)
      (ψ : AngleCircle)) = -ε * ∫ ψ : AngleCircle, G_fn (θt : AngleCircle) ψ := fun θt ↦ by
    rw [intervalIntegral.integral_const_mul, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun ψ : AngleCircle ↦ G_fn (θt : AngleCircle) ψ), zero_add]
  change -DT * ∫ θt : ℝ in (0 : ℝ)..(2 * Real.pi), (∫ ψ : ℝ in (0 : ℝ)..(2 * Real.pi),
    -ε * G_fn (θt : AngleCircle) (ψ : AngleCircle)) = _
  simp_rw [hinner_eq]; rw [intervalIntegral.integral_const_mul,
    ← AddCircle.intervalIntegral_preimage
    (2 * Real.pi) 0 (fun θt : AngleCircle ↦ ∫ ψ : AngleCircle, G_fn θt ψ), zero_add]; ring

private lemma annInt_scalar_hasFDerivAt
    (K : Vec2 → Vec2 → ℝ) (ε R : ℝ) (hR : ε < R)
    (hK : ContDiff ℝ 1 (Function.uncurry K)) (x₁ : Vec2) :
    let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
    ∃ f' : Vec2 →L[ℝ] ℝ,
      HasFDerivAt (fun z₁ ↦ ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        K z₁ (z₁ + r • uvec ψ) * r) f' x₁ ∧
      ∀ v : Vec2, f' v = ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (fun z₁ ↦ K z₁ (x₁ + r • uvec ψ)) x₁ v +
          fderiv ℝ (fun z₂ ↦ K x₁ z₂) (x₁ + r • uvec ψ) v) * r := by
  intro uvec
  let μ : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc ε R)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
  have : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hμ_mem : ∀ᵐ q ∂μ, q ∈ Icc ε R ×ˢ Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (Eventually.of_forall fun _ hq ↦ Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hq)
  let H : Vec2 → (ℝ × ℝ) → ℝ := fun z₁ q ↦ K z₁ (z₁ + q.1 • uvec q.2) * q.1
  have hH_cd : ContDiff ℝ 1 (Function.uncurry H) :=
    (hK.comp (contDiff_fst.prodMk
      (contDiff_fst.add (contDiff_snd.fst.smul (contDiff_uvec_real.comp contDiff_snd.snd))))).mul
      contDiff_snd.fst
  have hH_eq : (fun z₁ ↦ ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      K z₁ (z₁ + r • uvec ψ) * r) = fun z₁ ↦ ∫ q : ℝ × ℝ, H z₁ q ∂μ :=
    funext fun z₁ ↦ by
      dsimp only [H, μ]
      rw [intervalIntegral.integral_of_le hR.le]
      simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hHz_cont : Continuous (H z₁) :=
        hH_cd.continuous.comp ((continuous_const (y := z₁)).prodMk continuous_id)
      rw [← integral_prod (H z₁) (by
        rw [Measure.prod_restrict]
        exact (hHz_cont.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
  let F_deriv : Vec2 → (ℝ × ℝ) → (Vec2 →L[ℝ] ℝ) := fun z₁ q ↦ fderiv ℝ (fun y ↦ H y q) z₁
  have hF_deriv_cont : Continuous (Function.uncurry F_deriv) := by
    have h_eq : Function.uncurry F_deriv = fun p : Vec2 × (ℝ × ℝ) ↦
        (fderiv ℝ (Function.uncurry H) p).comp ((ContinuousLinearMap.id ℝ Vec2).prod 0) :=
      funext fun p ↦ by
        have hd := (hH_cd.differentiable one_ne_zero p).hasFDerivAt.comp p.1
          ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
        change fderiv ℝ (Function.uncurry H ∘ fun y : Vec2 ↦ (id y, p.2)) p.1 = _
        exact hd.fderiv
    rw [h_eq]
    exact (ContinuousLinearMap.compL ℝ Vec2 (Vec2 × (ℝ × ℝ)) ℝ |>.flip
      ((ContinuousLinearMap.id ℝ Vec2).prod 0)).continuous.comp
      (hH_cd.continuous_fderiv one_ne_zero)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₁ 1).prod (isCompact_Icc.prod isCompact_Icc)
    |>.exists_bound_of_continuousOn hF_deriv_cont.continuousOn
  have hF_int : Integrable (F_deriv x₁) μ := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact ((hF_deriv_cont.comp ((continuous_const (y := x₁)).prodMk
      continuous_id)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ)
    (α := ℝ × ℝ) (μ := μ) (F := H) (F' := F_deriv) (x₀ := x₁) (bound := fun _ ↦ M)
    (s := Metric.ball x₁ 1) (Metric.ball_mem_nhds x₁ one_pos)
    (Eventually.of_forall fun z₁ ↦
      (hH_cd.continuous.comp ((continuous_const (y := z₁)).prodMk
        continuous_id)).aestronglyMeasurable)
    (by
      dsimp only [μ]; rw [Measure.prod_restrict]
      exact ((hH_cd.continuous.comp ((continuous_const (y := x₁)).prodMk
        continuous_id)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    (hF_deriv_cont.comp ((continuous_const (y := x₁)).prodMk continuous_id)).aestronglyMeasurable
    (by
      filter_upwards [hμ_mem] with q hq z₁ hz₁
      exact hM (z₁, q) (mk_mem_prod (Metric.ball_subset_closedBall hz₁) hq))
    (integrable_const M)
    (Eventually.of_forall fun q z₁ _ ↦ by
      have hd := (hH_cd.differentiable one_ne_zero (z₁, q)).hasFDerivAt.comp z₁
        ((hasFDerivAt_id (𝕜 := ℝ) z₁).prodMk (hasFDerivAt_const q z₁))
      change HasFDerivAt (fun y ↦ H y q) _ z₁ at hd
      dsimp only [F_deriv]; rwa [hd.fderiv])
  refine ⟨∫ q, F_deriv x₁ q ∂μ, ?_, fun v ↦ ?_⟩
  · rwa [hH_eq]
  rw [ContinuousLinearMap.integral_apply hF_int v]; dsimp only [μ]
  rw [integral_prod _ (hF_int.apply_continuousLinearMap v), ← intervalIntegral.integral_of_le hR.le]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  dsimp only [F_deriv, H]
  let y₂ := x₁ + r • uvec ψ
  have hK_fd := (hK.differentiable one_ne_zero (x₁, y₂)).hasFDerivAt
  have h_arg : HasFDerivAt (fun y : Vec2 ↦ (y, y + r • uvec ψ))
      ((ContinuousLinearMap.id ℝ Vec2).prod (ContinuousLinearMap.id ℝ Vec2)) x₁ :=
    (hasFDerivAt_id x₁).prodMk ((hasFDerivAt_id x₁).add_const (r • uvec ψ))
  have hH_fd := ((hK_fd.comp x₁ h_arg).mul_const r).fderiv
  have hfd_split : fderiv ℝ (Function.uncurry K) (x₁, y₂) (v, v) =
      fderiv ℝ (fun z₁ ↦ K z₁ y₂) x₁ v + fderiv ℝ (fun z₂ ↦ K x₁ z₂) y₂ v := by
    rw [fderiv_uncurry_fst hK, fderiv_uncurry_snd hK, ← map_add]; congr 1; simp
  change fderiv ℝ (fun y ↦ (Function.uncurry K ∘ fun y ↦ (y, y + r • uvec ψ)) y * r) x₁ v = _
  rw [hH_fd]; simp [y₂, hfd_split]; ring

private lemma leibniz_annInt_coord
    (J₁ : Vec2 → Vec2 → Vec2) (ε R : ℝ) (hR : ε < R)
    (hJ₁ : ContDiff ℝ 1 (Function.uncurry J₁)) (x₁ : Vec2) (i : Fin 2) :
    let e : Fin 2 → Vec2 := fun k ↦ EuclideanSpace.single k 1
    let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
    let annInt : Vec2 → Vec2 := fun y₁ ↦ WithLp.toLp 2 fun k ↦
      ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi), (J₁ y₁ (y₁ + r • uvec ψ)).ofLp k * r
    fderiv ℝ (fun z₁ ↦ (annInt z₁).ofLp i) x₁ (e i) =
      ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (fun z₁ ↦ (J₁ z₁ (x₁ + r • uvec ψ)).ofLp i) x₁ (e i) +
          fderiv ℝ (fun z₂ ↦ (J₁ x₁ z₂).ofLp i) (x₁ + r • uvec ψ) (e i)) * r := by
  intro e uvec annInt
  have hJ₁_comp : ContDiff ℝ 1 fun p : Vec2 × Vec2 ↦ (J₁ p.1 p.2).ofLp i :=
    (vec2Coord i).contDiff.comp hJ₁
  obtain ⟨f', hf', heval⟩ := annInt_scalar_hasFDerivAt (fun z₁ z₂ ↦ (J₁ z₁ z₂).ofLp i) ε R hR
    hJ₁_comp x₁
  have hev := heval (e i)
  dsimp only [uvec] at hev ⊢
  rw [show (fun z₁ ↦ (annInt z₁).ofLp i) = fun z₁ ↦ ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (J₁ z₁ (z₁ + r • orientationVec (ψ : AngleCircle))).ofLp i * r from rfl,
    hf'.fderiv, hev]

private lemma annInt_coord_differentiableAt
    (J₁ : Vec2 → Vec2 → Vec2) (ε R : ℝ) (hR : ε < R)
    (hJ₁ : ContDiff ℝ 1 (Function.uncurry J₁)) (x₁ : Vec2) (i : Fin 2) :
    let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
    let annInt : Vec2 → Vec2 := fun y₁ ↦ WithLp.toLp 2 fun k ↦
      ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi), (J₁ y₁ (y₁ + r • uvec ψ)).ofLp k * r
    DifferentiableAt ℝ (fun z₁ ↦ (annInt z₁).ofLp i) x₁ :=
  (annInt_scalar_hasFDerivAt (fun z₁ z₂ ↦ (J₁ z₁ z₂).ofLp i) ε R hR
    ((vec2Coord i).contDiff.comp hJ₁) x₁).choose_spec.1.differentiableAt

private lemma integral_annulus_add_eq (A B : Vec2 → Vec2 → ℝ) (ε R : ℝ) (x₁ : Vec2)
    (hA : Continuous fun p : ℝ × ℝ ↦ A x₁ (x₁ + p.1 • orientationVec (p.2 : AngleCircle)) * p.1)
    (hB : Continuous fun p : ℝ × ℝ ↦ B x₁ (x₁ + p.1 • orientationVec (p.2 : AngleCircle)) * p.1) :
    (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (A x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) +
        B x₁ (x₁ + r • orientationVec (ψ : AngleCircle))) * r) =
      (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        A x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) * r) +
        (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          B x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) * r) := by
  have hiA := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun r ψ ↦ A x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) * r)
    hA 0 (2 * Real.pi)).intervalIntegrable (μ := volume) ε R
  have hiB := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun r ψ ↦ B x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) * r)
    hB 0 (2 * Real.pi)).intervalIntegrable (μ := volume) ε R
  rw [← intervalIntegral.integral_add hiA hiB]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hAr : Continuous fun ψ : ℝ ↦ A x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) * r :=
    hA.comp ((continuous_const (y := r)).prodMk continuous_id)
  have hBr : Continuous fun ψ : ℝ ↦ B x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) * r :=
    hB.comp ((continuous_const (y := r)).prodMk continuous_id)
  rw [← intervalIntegral.integral_add (hAr.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (hBr.intervalIntegrable (μ := volume) 0 (2 * Real.pi))]
  refine intervalIntegral.integral_congr fun ψ _ ↦ by ring

/-- General annulus 2D polar divergence and Reynolds transport identity (`\cref{integrated_eq_hs}`
prior to outer boundary truncation): for any `R > ε > 0`, any `C¹` flux `J₁ : Vec2 → Vec2 → Vec2`,
and any `C¹` flux `J₂ : Vec2 → Vec2 → Vec2` vanishing on the outer circle `‖x₂ - x₁‖ = R`,
integrating `div_{x₁} J₁ + div_{x₂} J₂` over the annulus `(r, ψ) ∈ [ε, R] × [0, 2π]` equals
`div_{x₁}(∫_{A(x₁;ε,R)} J₁) + ∫_0^{2π} ⟨J₁ + J₂, n₂(ψ)⟩ ε dψ - ∫_0^{2π} ⟨J₁(x₁ + R e(ψ)),
e(ψ)⟩ R dψ`. -/
theorem hsPerforatedDivergenceReynolds_annulus_eq
    (J₁ J₂ : Vec2 → Vec2 → Vec2) (ε R : ℝ) (_hε : 0 < ε) (hR : ε < R)
    (hJ₁ : ContDiff ℝ 1 (Function.uncurry J₁))
    (hJ₂ : ContDiff ℝ 1 (Function.uncurry J₂))
    (hJ₂_far : ∀ y₁ : Vec2, ∀ ψ : ℝ, J₂ y₁ (y₁ + R • orientationVec (ψ : AngleCircle)) = 0)
    (x₁ : Vec2) :
    let e : Fin 2 → Vec2 := fun i ↦ EuclideanSpace.single i 1
    let div₁ : Vec2 → Vec2 → ℝ := fun y₁ y₂ ↦
      ∑ i : Fin 2, fderiv ℝ (fun z₁ ↦ (J₁ z₁ y₂).ofLp i) y₁ (e i)
    let div₂ : Vec2 → Vec2 → ℝ := fun y₁ y₂ ↦
      ∑ i : Fin 2, fderiv ℝ (fun z₂ ↦ (J₂ y₁ z₂).ofLp i) y₂ (e i)
    let annInt : (Vec2 → Vec2 → Vec2) → Vec2 → Vec2 := fun J y₁ ↦
      WithLp.toLp 2 fun i ↦
        ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (J y₁ (y₁ + r • orientationVec (ψ : AngleCircle))).ofLp i * r
    (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (div₁ x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) +
        div₂ x₁ (x₁ + r • orientationVec (ψ : AngleCircle))) * r) =
      (∑ i : Fin 2, fderiv ℝ (fun z₁ ↦ (annInt J₁ z₁).ofLp i) x₁ (e i)) +
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ⟪J₂ x₁ (x₁ + ε • orientationVec (ψ : AngleCircle)) -
            J₁ x₁ (x₁ + ε • orientationVec (ψ : AngleCircle)),
            -orientationVec (ψ : AngleCircle)⟫ * ε) -
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ⟪J₁ x₁ (x₁ + R • orientationVec (ψ : AngleCircle)),
            orientationVec (ψ : AngleCircle)⟫ * R := by
  intro e div₁ div₂ annInt
  let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
  have huvec_cd : ContDiff ℝ 1 uvec := contDiff_uvec_real
  have hJ₁_x₁_cd : ContDiff ℝ 1 (J₁ x₁) := hJ₁.comp (contDiff_const.prodMk contDiff_id)
  have hJ₂_x₁_cd : ContDiff ℝ 1 (J₂ x₁) := hJ₂.comp (contDiff_const.prodMk contDiff_id)
  have hpart2 := polar_divergence_annulus_far_zero (J₂ x₁) hJ₂_x₁_cd ε R x₁ (hJ₂_far x₁)
  have hdiv2_J1 := polar_divergence_annulus_eq (J₁ x₁) hJ₁_x₁_cd ε R x₁
  dsimp only at hpart2 hdiv2_J1
  have hpos_j : Continuous fun p : ℝ × ℝ ↦ x₁ + p.1 • uvec p.2 :=
    continuous_const.add (continuous_fst.smul (huvec_cd.continuous.comp continuous_snd))
  have hc1_j : Continuous fun p : ℝ × ℝ ↦ div₁ x₁ (x₁ + p.1 • uvec p.2) * p.1 := by
    have h : Continuous (div₁ x₁) :=
      ((div1_term_continuous hJ₁ x₁ 0).add (div1_term_continuous hJ₁ x₁ 1)).congr
        fun y₂ ↦ by dsimp only [div₁, e]; rw [Fin.sum_univ_two]; rfl
    exact (h.comp hpos_j).mul continuous_fst
  have hc2_j : Continuous fun p : ℝ × ℝ ↦ div₂ x₁ (x₁ + p.1 • uvec p.2) * p.1 := by
    have h : Continuous (div₂ x₁) :=
      ((div2_term_continuous hJ₂_x₁_cd 0).add (div2_term_continuous hJ₂_x₁_cd 1)).congr
        fun y₂ ↦ by dsimp only [div₂, e]; rw [Fin.sum_univ_two]; rfl
    exact (h.comp hpos_j).mul continuous_fst
  let div₂_J1 : Vec2 → Vec2 → ℝ := fun y₁ y₂ ↦
    ∑ i : Fin 2, fderiv ℝ (fun z₂ ↦ (J₁ y₁ z₂).ofLp i) y₂ (e i)
  have hc2_J1_j : Continuous fun p : ℝ × ℝ ↦ div₂_J1 x₁ (x₁ + p.1 • uvec p.2) * p.1 := by
    have h : Continuous (div₂_J1 x₁) :=
      ((div2_term_continuous hJ₁_x₁_cd 0).add (div2_term_continuous hJ₁_x₁_cd 1)).congr
        fun y₂ ↦ by dsimp only [div₂_J1, e]; rw [Fin.sum_univ_two]; rfl
    exact (h.comp hpos_j).mul continuous_fst
  have hdiv_swap :
      (∑ i : Fin 2, fderiv ℝ (fun z₁ ↦ (annInt J₁ z₁).ofLp i) x₁ (e i)) =
      ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (div₁ x₁ (x₁ + r • uvec ψ) + div₂_J1 x₁ (x₁ + r • uvec ψ)) * r := by
    rw [Finset.sum_congr rfl fun i _ ↦ leibniz_annInt_coord J₁ ε R hR hJ₁ x₁ i]
    have hc_sum : ∀ i : Fin 2, Continuous fun p : ℝ × ℝ ↦
        (fderiv ℝ (fun z₁ ↦ (J₁ z₁ (x₁ + p.1 • uvec p.2)).ofLp i) x₁ (e i) +
          fderiv ℝ (fun z₂ ↦ (J₁ x₁ z₂).ofLp i) (x₁ + p.1 • uvec p.2) (e i)) * p.1 :=
      fun i ↦ (((div1_term_continuous hJ₁ x₁ i).add
        (div2_term_continuous hJ₁_x₁_cd i)).comp hpos_j).mul continuous_fst
    have hcomm_sum : ∀ i : Fin 2, IntervalIntegrable (fun r : ℝ ↦
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (fderiv ℝ (fun z₁ ↦ (J₁ z₁ (x₁ + r • uvec ψ)).ofLp i) x₁ (e i) +
            fderiv ℝ (fun z₂ ↦ (J₁ x₁ z₂).ofLp i) (x₁ + r • uvec ψ) (e i)) * r)
        volume ε R := fun i ↦
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun r ψ ↦
          (fderiv ℝ (fun z₁ ↦ (J₁ z₁ (x₁ + r • uvec ψ)).ofLp i) x₁ (e i) +
            fderiv ℝ (fun z₂ ↦ (J₁ x₁ z₂).ofLp i) (x₁ + r • uvec ψ) (e i)) * r)
        (hc_sum i) 0 (2 * Real.pi)).intervalIntegrable _ _
    rw [Fin.sum_univ_two, ← intervalIntegral.integral_add (hcomm_sum 0) (hcomm_sum 1)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hi_psi : ∀ i : Fin 2, IntervalIntegrable (fun ψ : ℝ ↦
        (fderiv ℝ (fun z₁ ↦ (J₁ z₁ (x₁ + r • uvec ψ)).ofLp i) x₁ (e i) +
          fderiv ℝ (fun z₂ ↦ (J₁ x₁ z₂).ofLp i) (x₁ + r • uvec ψ) (e i)) * r)
        volume 0 (2 * Real.pi) := fun i ↦
      ((hc_sum i).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add (hi_psi 0) (hi_psi 1)]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    dsimp only [div₁, div₂_J1]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; ring
  have h_lhs_split := integral_annulus_add_eq div₁ div₂ ε R x₁ hc1_j hc2_j
  have h_swap_split := integral_annulus_add_eq div₁ div₂_J1 ε R x₁ hc1_j hc2_J1_j
  have h_eps_neg :
      -(∫ ψ in (0 : ℝ)..(2 * Real.pi), ⟪J₁ x₁ (x₁ + ε • uvec ψ), uvec ψ⟫ * ε) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ⟪J₁ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    simp [inner_neg_right]
  have h_bdry_sub :
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), ⟪J₂ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε) -
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), ⟪J₁ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ⟪J₂ x₁ (x₁ + ε • uvec ψ) - J₁ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε := by
    have hpos_ε : Continuous fun ψ : ℝ ↦ x₁ + ε • uvec ψ :=
      continuous_const.add ((continuous_const (y := ε)).smul huvec_cd.continuous)
    have h1 : IntervalIntegrable (fun ψ : ℝ ↦ ⟪J₂ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε)
        volume 0 (2 * Real.pi) :=
      (((hJ₂_x₁_cd.continuous.comp hpos_ε).inner huvec_cd.continuous.neg).mul
        (continuous_const (y := ε))).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have h2 : IntervalIntegrable (fun ψ : ℝ ↦ ⟪J₁ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε)
        volume 0 (2 * Real.pi) :=
      (((hJ₁_x₁_cd.continuous.comp hpos_ε).inner huvec_cd.continuous.neg).mul
        (continuous_const (y := ε))).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [inner_sub_left]; ring
  rw [h_lhs_split, hpart2, ← h_bdry_sub, ← h_eps_neg]
  linarith [hdiv_swap, h_swap_split, hdiv2_J1]

/-- Perforated-domain 2D polar divergence and Reynolds transport reduction
(`\cref{integrated_eq_hs}`): for any `R > ε > 0` and any `C¹` fluxes `J₁, J₂ : Vec2 → Vec2 → Vec2`
vanishing on `‖x₂ - x₁‖ = R`, integrating `div_{x₁} J₁ + div_{x₂} J₂` over the annulus
`(r, ψ) ∈ [ε, R] × [0, 2π]` reduces via the 2D polar divergence theorem and Reynolds transport
theorem to `div_{x₁}(∫_{A(x₁;ε,R)} J₁) + ∫_0^{2π} ⟨J₂ - J₁, -e(ψ)⟩ ε dψ`. -/
theorem hsPerforatedDivergenceReynolds_eq
    (J₁ J₂ : Vec2 → Vec2 → Vec2) (ε R : ℝ) (hε : 0 < ε) (hR : ε < R)
    (hJ₁ : ContDiff ℝ 1 (Function.uncurry J₁))
    (hJ₂ : ContDiff ℝ 1 (Function.uncurry J₂))
    (hJ₁_far : ∀ x₁ : Vec2, ∀ ψ : ℝ,
      J₁ x₁ (x₁ + R • orientationVec (ψ : AngleCircle)) = 0)
    (hJ₂_far : ∀ x₁ : Vec2, ∀ ψ : ℝ,
      J₂ x₁ (x₁ + R • orientationVec (ψ : AngleCircle)) = 0)
    (x₁ : Vec2) :
    let e : Fin 2 → Vec2 := fun i ↦ EuclideanSpace.single i 1
    let div₁ : Vec2 → Vec2 → ℝ := fun y₁ y₂ ↦
      ∑ i : Fin 2, fderiv ℝ (fun z₁ ↦ (J₁ z₁ y₂).ofLp i) y₁ (e i)
    let div₂ : Vec2 → Vec2 → ℝ := fun y₁ y₂ ↦
      ∑ i : Fin 2, fderiv ℝ (fun z₂ ↦ (J₂ y₁ z₂).ofLp i) y₂ (e i)
    let annInt : (Vec2 → Vec2 → Vec2) → Vec2 → Vec2 := fun J y₁ ↦
      WithLp.toLp 2 fun i ↦
        ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (J y₁ (y₁ + r • orientationVec (ψ : AngleCircle))).ofLp i * r
    (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (div₁ x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) +
        div₂ x₁ (x₁ + r • orientationVec (ψ : AngleCircle))) * r) =
      (∑ i : Fin 2, fderiv ℝ (fun z₁ ↦ (annInt J₁ z₁).ofLp i) x₁ (e i)) +
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ⟪J₂ x₁ (x₁ + ε • orientationVec (ψ : AngleCircle)) -
            J₁ x₁ (x₁ + ε • orientationVec (ψ : AngleCircle)),
            -orientationVec (ψ : AngleCircle)⟫ * ε := by
  have hann := hsPerforatedDivergenceReynolds_annulus_eq J₁ J₂ ε R hε hR hJ₁ hJ₂ hJ₂_far x₁
  have hR0 : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
      ⟪J₁ x₁ (x₁ + R • orientationVec (ψ : AngleCircle)),
        orientationVec (ψ : AngleCircle)⟫ * R) = 0 := by
    simp [hJ₁_far x₁]
  simpa [hR0] using hann

private lemma boundary_circle_coord_hasFDerivAt
    (F₂ : Vec2 → Vec2 → ℝ) (hF₂ : ContDiff ℝ 1 (Function.uncurry F₂)) (ε : ℝ)
    (x₁ : Vec2) (i : Fin 2) :
    let e : Fin 2 → Vec2 := fun k ↦ EuclideanSpace.single k 1
    let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
    ∃ f' : Vec2 →L[ℝ] ℝ,
      HasFDerivAt (fun z₁ ↦ ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        F₂ z₁ (z₁ + ε • uvec ψ) * (-uvec ψ).ofLp i * ε) f' x₁ ∧
      f' (e i) = ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (fun y₁ ↦ F₂ y₁ (x₁ + ε • uvec ψ)) x₁ (e i) +
          fderiv ℝ (fun y₂ ↦ F₂ x₁ y₂) (x₁ + ε • uvec ψ) (e i)) *
          (-uvec ψ).ofLp i * ε := by
  intro e uvec
  have huvec_cd : ContDiff ℝ 1 uvec := contDiff_uvec_real
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hμ_supp : ∀ᵐ ψ ∂μ, ψ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun _ hψ ↦ Ioc_subset_Icc_self hψ)
  let H : Vec2 → ℝ → ℝ := fun z₁ ψ ↦ F₂ z₁ (z₁ + ε • uvec ψ) * (-uvec ψ).ofLp i * ε
  have hH_cd : ContDiff ℝ 1 (Function.uncurry H) :=
    ((hF₂.comp (contDiff_fst.prodMk
      (contDiff_fst.add ((contDiff_const (c := ε)).smul (huvec_cd.comp contDiff_snd))))).mul
      ((vec2Coord i).contDiff.comp (huvec_cd.comp contDiff_snd).neg)).mul
      (contDiff_const (c := ε))
  let F_deriv : Vec2 → ℝ → (Vec2 →L[ℝ] ℝ) := fun z₁ ψ ↦ fderiv ℝ (fun y ↦ H y ψ) z₁
  have hF_deriv_cont : Continuous (Function.uncurry F_deriv) := by
    have h_eq : Function.uncurry F_deriv = fun p : Vec2 × ℝ ↦
        (fderiv ℝ (Function.uncurry H) p).comp ((ContinuousLinearMap.id ℝ Vec2).prod 0) :=
      funext fun p ↦ by
        have hd := (hH_cd.differentiable one_ne_zero p).hasFDerivAt.comp p.1
          ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
        change fderiv ℝ (Function.uncurry H ∘ fun y : Vec2 ↦ (id y, p.2)) p.1 = _
        exact hd.fderiv
    rw [h_eq]
    exact (ContinuousLinearMap.compL ℝ Vec2 (Vec2 × ℝ) ℝ |>.flip
      ((ContinuousLinearMap.id ℝ Vec2).prod 0)).continuous.comp
      (hH_cd.continuous_fderiv one_ne_zero)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₁ 1).prod isCompact_Icc
    |>.exists_bound_of_continuousOn hF_deriv_cont.continuousOn
  have hF_int : Integrable (F_deriv x₁) μ :=
    ((hF_deriv_cont.comp ((continuous_const (y := x₁)).prodMk
      continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable
  have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ)
    (α := ℝ) (μ := μ) (F := H) (F' := F_deriv) (x₀ := x₁) (bound := fun _ ↦ M)
    (s := Metric.ball x₁ 1) (Metric.ball_mem_nhds x₁ one_pos)
    (Eventually.of_forall fun z₁ ↦
      (hH_cd.continuous.comp ((continuous_const (y := z₁)).prodMk
        continuous_id)).aestronglyMeasurable)
    ((hH_cd.continuous.comp ((continuous_const (y := x₁)).prodMk
      continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable
    (hF_deriv_cont.comp ((continuous_const (y := x₁)).prodMk continuous_id)).aestronglyMeasurable
    (by
      filter_upwards [hμ_supp] with ψ hψ z₁ hz₁
      exact hM (z₁, ψ) (mk_mem_prod (Metric.ball_subset_closedBall hz₁) hψ))
    (integrable_const M)
    (Eventually.of_forall fun ψ z₁ _ ↦ by
      have hd := (hH_cd.differentiable one_ne_zero (z₁, ψ)).hasFDerivAt.comp z₁
        ((hasFDerivAt_id (𝕜 := ℝ) z₁).prodMk (hasFDerivAt_const ψ z₁))
      change HasFDerivAt (fun y ↦ H y ψ) _ z₁ at hd
      dsimp only [F_deriv]; rwa [hd.fderiv])
  have hH_eq : (fun z₁ ↦ ∫ ψ in (0 : ℝ)..(2 * Real.pi), H z₁ ψ) =
      fun z₁ ↦ ∫ ψ, H z₁ ψ ∂μ := funext fun z₁ ↦ intervalIntegral.integral_of_le Real.two_pi_pos.le
  refine ⟨∫ ψ, F_deriv x₁ ψ ∂μ, ?_, ?_⟩
  · simpa only [H, hH_eq] using hfd_int
  rw [ContinuousLinearMap.integral_apply hF_int (e i)]; dsimp only [μ]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  dsimp only [F_deriv, H]
  let y₂ := x₁ + ε • uvec ψ
  have hF_fd := (hF₂.differentiable one_ne_zero (x₁, y₂)).hasFDerivAt
  have h_arg : HasFDerivAt (fun y : Vec2 ↦ (y, y + ε • uvec ψ))
      ((ContinuousLinearMap.id ℝ Vec2).prod (ContinuousLinearMap.id ℝ Vec2)) x₁ :=
    (hasFDerivAt_id x₁).prodMk ((hasFDerivAt_id x₁).add_const (ε • uvec ψ))
  have hH_fd := (((hF_fd.comp x₁ h_arg).mul_const ((-uvec ψ).ofLp i)).mul_const ε).fderiv
  have hfd_split : fderiv ℝ (Function.uncurry F₂) (x₁, y₂) (e i, e i) =
      fderiv ℝ (fun y₁ ↦ F₂ y₁ y₂) x₁ (e i) + fderiv ℝ (fun y₂' ↦ F₂ x₁ y₂') y₂ (e i) := by
    rw [fderiv_uncurry_fst hF₂, fderiv_uncurry_snd hF₂, ← map_add]; congr 1; simp
  change fderiv ℝ (fun y ↦ (Function.uncurry F₂ ∘ fun y ↦ (y, y + ε • uvec ψ)) y *
    (-uvec ψ).ofLp i * ε) x₁ (e i) = _
  rw [hH_fd]; simp [y₂, hfd_split]; ring

private lemma fderiv_boundary_circle_coord
    (F₂ : Vec2 → Vec2 → ℝ) (hF₂ : ContDiff ℝ 1 (Function.uncurry F₂)) (ε : ℝ)
    (x₁ : Vec2) (i : Fin 2) :
    let e : Fin 2 → Vec2 := fun k ↦ EuclideanSpace.single k 1
    let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
    fderiv ℝ (fun z₁ ↦ ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        F₂ z₁ (z₁ + ε • uvec ψ) * (-uvec ψ).ofLp i * ε) x₁ (e i) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (fun y₁ ↦ F₂ y₁ (x₁ + ε • uvec ψ)) x₁ (e i) +
          fderiv ℝ (fun y₂ ↦ F₂ x₁ y₂) (x₁ + ε • uvec ψ) (e i)) *
          (-uvec ψ).ofLp i * ε := by
  obtain ⟨_, hf', heval⟩ := boundary_circle_coord_hasFDerivAt F₂ hF₂ ε x₁ i
  simpa only [hf'.fderiv] using heval

private lemma boundary_circle_coord_differentiableAt
    (F₂ : Vec2 → Vec2 → ℝ) (hF₂ : ContDiff ℝ 1 (Function.uncurry F₂)) (ε : ℝ)
    (x₁ : Vec2) (i : Fin 2) :
    DifferentiableAt ℝ (fun z₁ ↦ ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      F₂ z₁ (z₁ + ε • orientationVec (ψ : AngleCircle)) *
        (-orientationVec (ψ : AngleCircle)).ofLp i * ε) x₁ :=
  (boundary_circle_coord_hasFDerivAt F₂ hF₂ ε x₁ i).choose_spec.1.differentiableAt

/-- Full perforated-domain Fokker–Planck divergence + Reynolds transport + collision no-flux
reduction (`\cref{integrated_eq_hs}`): for `f(x₁) = ∫_{A(x₁;ε,R)} F₂(x₁, x₂) dx₂` with `F₂`
vanishing (with its gradient) on `‖x₁ - x₂‖ = R` and satisfying `SatisfiesCollisionNoFlux` on
`‖x₁ - x₂‖ = ε`, integrating `div_{x₁} J₁ + div_{x₂} J₂` over `A(x₁; ε, R)` yields
`div_{x₁}(D_T ∇_{x₁} f - v₀ f e(θ₁)) - D_T ∫_0^{2π} ⟨∇_{x₁} F₂ + ∇_{x₂} F₂, n₂(ψ)⟩ ε dψ`. -/
theorem hsPerforatedDivergenceReynolds_collisionFlux_eq
    (DT v₀ ε R : ℝ) (hε : 0 < ε) (hR : ε < R)
    (F₂ : Vec2 → Vec2 → ℝ) (hF₂ : ContDiff ℝ 2 (Function.uncurry F₂))
    (θ₁ θ₂ : AngleCircle)
    (hF₂_far : ∀ x₁ : Vec2, ∀ ψ : ℝ,
      F₂ x₁ (x₁ + R • orientationVec (ψ : AngleCircle)) = 0 ∧
      fderiv ℝ (fun z₁ ↦ F₂ z₁ (x₁ + R • orientationVec (ψ : AngleCircle))) x₁ = 0 ∧
      fderiv ℝ (fun z₂ ↦ F₂ x₁ z₂) (x₁ + R • orientationVec (ψ : AngleCircle)) = 0)
    (hbc : ∀ x₁ : Vec2, ∀ ψ : ℝ,
      let xt := orientationVec (ψ : AngleCircle)
      let x₂ := x₁ + ε • xt
      let g₁ : Vec2 := WithLp.toLp 2 fun i ↦
        fderiv ℝ (fun z₁ ↦ F₂ z₁ x₂) x₁ (EuclideanSpace.single i 1)
      let g₂ : Vec2 := WithLp.toLp 2 fun i ↦
        fderiv ℝ (fun z₂ ↦ F₂ x₁ z₂) x₂ (EuclideanSpace.single i 1)
      SatisfiesCollisionNoFlux DT v₀ g₁ g₂ (F₂ x₁ x₂) θ₁ θ₂ xt (-xt))
    (x₁ : Vec2) :
    let e : Fin 2 → Vec2 := fun i ↦ EuclideanSpace.single i 1
    let g₁ : Vec2 → Vec2 → Vec2 := fun y₁ y₂ ↦
      WithLp.toLp 2 fun i ↦ fderiv ℝ (fun z₁ ↦ F₂ z₁ y₂) y₁ (e i)
    let g₂ : Vec2 → Vec2 → Vec2 := fun y₁ y₂ ↦
      WithLp.toLp 2 fun i ↦ fderiv ℝ (fun z₂ ↦ F₂ y₁ z₂) y₂ (e i)
    let J₁ : Vec2 → Vec2 → Vec2 := fun y₁ y₂ ↦
      DT • g₁ y₁ y₂ - (v₀ * F₂ y₁ y₂) • orientationVec θ₁
    let J₂ : Vec2 → Vec2 → Vec2 := fun y₁ y₂ ↦
      DT • g₂ y₁ y₂ - (v₀ * F₂ y₁ y₂) • orientationVec θ₂
    let div₁ : Vec2 → Vec2 → ℝ := fun y₁ y₂ ↦
      ∑ i : Fin 2, fderiv ℝ (fun z₁ ↦ (J₁ z₁ y₂).ofLp i) y₁ (e i)
    let div₂ : Vec2 → Vec2 → ℝ := fun y₁ y₂ ↦
      ∑ i : Fin 2, fderiv ℝ (fun z₂ ↦ (J₂ y₁ z₂).ofLp i) y₂ (e i)
    let f_marg : Vec2 → ℝ := fun y₁ ↦
      ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        F₂ y₁ (y₁ + r • orientationVec (ψ : AngleCircle)) * r
    let J_macro : Vec2 → Vec2 := fun y₁ ↦
      DT • (WithLp.toLp 2 fun i ↦ fderiv ℝ f_marg y₁ (e i)) -
        (v₀ * f_marg y₁) • orientationVec θ₁
    (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (div₁ x₁ (x₁ + r • orientationVec (ψ : AngleCircle)) +
        div₂ x₁ (x₁ + r • orientationVec (ψ : AngleCircle))) * r) =
      (∑ i : Fin 2, fderiv ℝ (fun z₁ ↦ (J_macro z₁).ofLp i) x₁ (e i)) +
        (-DT * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ⟪g₁ x₁ (x₁ + ε • orientationVec (ψ : AngleCircle)) +
            g₂ x₁ (x₁ + ε • orientationVec (ψ : AngleCircle)),
            -orientationVec (ψ : AngleCircle)⟫ * ε) := by
  intro e g₁ g₂ J₁ J₂ div₁ div₂ f_marg J_macro
  let L := EuclideanSpace.equiv (Fin 2) ℝ
  let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
  let annInt : (Vec2 → Vec2 → Vec2) → Vec2 → Vec2 := fun J y₁ ↦
    WithLp.toLp 2 fun i ↦
      ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi), (J y₁ (y₁ + r • uvec ψ)).ofLp i * r
  have hF₂_1 : ContDiff ℝ 1 (Function.uncurry F₂) := hF₂.of_le one_le_two
  have hg₁_cd : ContDiff ℝ 1 (Function.uncurry g₁) := by
    rw [show Function.uncurry g₁ = L.symm ∘ fun p : Vec2 × Vec2 ↦ fun i : Fin 2 ↦
        fderiv ℝ (Function.uncurry F₂) p (e i, 0) from by
      ext p i; change (g₁ p.1 p.2).ofLp i = (WithLp.toLp 2 fun j ↦
        fderiv ℝ (Function.uncurry F₂) p (e j, 0)).ofLp i
      rw [WithLp.ofLp_toLp]; exact fderiv_uncurry_fst hF₂_1 p.1 p.2 (e i)]
    exact L.symm.contDiff.comp (contDiff_pi.2 fun i ↦
      ((hF₂ : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _).fderiv_right le_rfl).clm_apply
        contDiff_const)
  have hg₂_cd : ContDiff ℝ 1 (Function.uncurry g₂) := by
    rw [show Function.uncurry g₂ = L.symm ∘ fun p : Vec2 × Vec2 ↦ fun i : Fin 2 ↦
        fderiv ℝ (Function.uncurry F₂) p (0, e i) from by
      ext p i; change (g₂ p.1 p.2).ofLp i = (WithLp.toLp 2 fun j ↦
        fderiv ℝ (Function.uncurry F₂) p (0, e j)).ofLp i
      rw [WithLp.ofLp_toLp]; exact fderiv_uncurry_snd hF₂_1 p.1 p.2 (e i)]
    exact L.symm.contDiff.comp (contDiff_pi.2 fun i ↦
      ((hF₂ : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _).fderiv_right le_rfl).clm_apply
        contDiff_const)
  have hJ₁_cd : ContDiff ℝ 1 (Function.uncurry J₁) :=
    ((contDiff_const (c := DT)).smul hg₁_cd).sub
      (((contDiff_const (c := v₀)).mul hF₂_1).smul (contDiff_const (c := orientationVec θ₁)))
  have hJ₂_cd : ContDiff ℝ 1 (Function.uncurry J₂) :=
    ((contDiff_const (c := DT)).smul hg₂_cd).sub
      (((contDiff_const (c := v₀)).mul hF₂_1).smul (contDiff_const (c := orientationVec θ₂)))
  have hJ₁_far : ∀ y₁ : Vec2, ∀ ψ : ℝ, J₁ y₁ (y₁ + R • uvec ψ) = 0 := fun y₁ ψ ↦ by
    obtain ⟨hf0, hg1_0, _⟩ := hF₂_far y₁ ψ
    ext i; dsimp only [J₁, g₁, uvec]; rw [hf0, hg1_0]
    simp only [PiLp.sub_apply, PiLp.smul_apply, zero_apply, smul_zero, PiLp.zero_apply,
      mul_zero, zero_smul, sub_self]
  have hJ₂_far : ∀ y₁ : Vec2, ∀ ψ : ℝ, J₂ y₁ (y₁ + R • uvec ψ) = 0 := fun y₁ ψ ↦ by
    obtain ⟨hf0, _, hg2_0⟩ := hF₂_far y₁ ψ
    ext i; dsimp only [J₂, g₂, uvec]; rw [hf0, hg2_0]
    simp only [PiLp.sub_apply, PiLp.smul_apply, zero_apply, smul_zero, PiLp.zero_apply,
      mul_zero, zero_smul, sub_self]
  have hmain := hsPerforatedDivergenceReynolds_eq J₁ J₂ ε R hε hR hJ₁_cd hJ₂_cd
    hJ₁_far hJ₂_far x₁
  dsimp only at hmain
  have hJ1_ann : ∀ y₁ : Vec2, annInt J₁ y₁ =
      DT • annInt g₁ y₁ - (v₀ * f_marg y₁) • orientationVec θ₁ := fun y₁ ↦ by
    have hpos_r : Continuous fun p : ℝ × ℝ ↦ y₁ + p.1 • uvec p.2 :=
      continuous_const.add (continuous_fst.smul (contDiff_uvec_real.continuous.comp continuous_snd))
    have hc_g1 : ∀ i : Fin 2, Continuous fun p : ℝ × ℝ ↦
        (g₁ y₁ (y₁ + p.1 • uvec p.2)).ofLp i * p.1 := fun i ↦
      (((vec2Coord i).continuous.comp
        (hg₁_cd.continuous.comp ((continuous_const (y := y₁)).prodMk continuous_id))).comp
        hpos_r).mul continuous_fst
    have hc_F : Continuous fun p : ℝ × ℝ ↦ F₂ y₁ (y₁ + p.1 • uvec p.2) * p.1 :=
      (hF₂_1.continuous.comp ((continuous_const (y := y₁)).prodMk hpos_r)).mul continuous_fst
    ext i
    dsimp only [annInt, J₁, PiLp.sub_apply, PiLp.smul_apply]
    simp only [smul_eq_mul]
    have hsub_fn : (fun r : ℝ ↦ ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (DT * (g₁ y₁ (y₁ + r • uvec ψ)).ofLp i -
            v₀ * F₂ y₁ (y₁ + r • uvec ψ) * (orientationVec θ₁).ofLp i) * r) =
        fun r ↦ DT * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g₁ y₁ (y₁ + r • uvec ψ)).ofLp i * r) -
          (v₀ * (orientationVec θ₁).ofLp i) *
            (∫ ψ in (0 : ℝ)..(2 * Real.pi), F₂ y₁ (y₁ + r • uvec ψ) * r) := funext fun r ↦ by
      have hi1 : IntervalIntegrable (fun ψ : ℝ ↦ (g₁ y₁ (y₁ + r • uvec ψ)).ofLp i * r)
          volume 0 (2 * Real.pi) :=
        ((hc_g1 i).comp ((continuous_const (y := r)).prodMk continuous_id)).intervalIntegrable
          (μ := volume) 0 (2 * Real.pi)
      have hi2 : IntervalIntegrable (fun ψ : ℝ ↦ F₂ y₁ (y₁ + r • uvec ψ) * r)
          volume 0 (2 * Real.pi) :=
        (hc_F.comp ((continuous_const (y := r)).prodMk continuous_id)).intervalIntegrable
          (μ := volume) 0 (2 * Real.pi)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi1.const_mul DT) (hi2.const_mul _)]
      refine intervalIntegral.integral_congr fun ψ _ ↦ by ring
    change (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (DT * (g₁ y₁ (y₁ + r • uvec ψ)).ofLp i -
        v₀ * F₂ y₁ (y₁ + r • uvec ψ) * (orientationVec θ₁).ofLp i) * r) = _
    rw [hsub_fn]
    have hi_r1 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun r ψ ↦ (g₁ y₁ (y₁ + r • uvec ψ)).ofLp i * r)
      (hc_g1 i) 0 (2 * Real.pi)).intervalIntegrable (μ := volume) ε R
    have hi_r2 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun r ψ ↦ F₂ y₁ (y₁ + r • uvec ψ) * r)
      hc_F 0 (2 * Real.pi)).intervalIntegrable (μ := volume) ε R
    rw [intervalIntegral.integral_sub (hi_r1.const_mul DT) (hi_r2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [f_marg]; ring
  have hmarg_grad : ∀ (y₁ : Vec2) (i : Fin 2),
      fderiv ℝ f_marg y₁ (e i) = (annInt g₁ y₁).ofLp i +
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), F₂ y₁ (y₁ + ε • uvec ψ) * (-uvec ψ).ofLp i * ε := by
    intro y₁ i
    let J_F : Vec2 → Vec2 → Vec2 := fun z₁ z₂ ↦ WithLp.toLp 2 fun _ ↦ F₂ z₁ z₂
    have hJF_cd : ContDiff ℝ 1 (Function.uncurry J_F) :=
      L.symm.contDiff.comp (contDiff_pi.2 fun _ ↦ hF₂_1)
    have hleib := leibniz_annInt_coord J_F ε R hR hJF_cd y₁ i
    dsimp only at hleib
    have h_annF : f_marg = fun z₁ ↦
        (WithLp.toLp 2 (fun k ↦ ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (J_F z₁ (z₁ + r • uvec ψ)).ofLp k * r)).ofLp i := funext fun z₁ ↦ rfl
    rw [h_annF, hleib]
    let K_i : Vec2 → Vec2 := fun z₂ ↦ F₂ y₁ z₂ • e i
    have hKi_cd : ContDiff ℝ 1 K_i :=
      (hF₂_1.comp (contDiff_const.prodMk contDiff_id)).smul contDiff_const
    have hKi_far : ∀ ψ : ℝ, K_i (y₁ + R • uvec ψ) = 0 := fun ψ ↦ by
      dsimp only [K_i]; rw [(hF₂_far y₁ ψ).1, zero_smul]
    have hdiv2 := polar_divergence_annulus_far_zero K_i hKi_cd ε R y₁ hKi_far
    dsimp only at hdiv2
    have hdivK_eq : ∀ z₂ : Vec2,
        (∑ j : Fin 2, fderiv ℝ (fun z₂' ↦ (K_i z₂').ofLp j) z₂ (e j)) =
          fderiv ℝ (fun z₂' ↦ F₂ y₁ z₂') z₂ (e i) := fun z₂ ↦ by
      have hfd_j : ∀ j : Fin 2,
          fderiv ℝ (fun z₂' ↦ (K_i z₂').ofLp j) z₂ (e j) =
            if j = i then fderiv ℝ (fun z₂' ↦ F₂ y₁ z₂') z₂ (e j) else 0 := fun j ↦ by
        have hK_eq : (fun z₂' ↦ (K_i z₂').ofLp j) = fun z₂' ↦
            F₂ y₁ z₂' * (e i).ofLp j := funext fun z₂' ↦ by simp [K_i]
        have hslice : ContDiff ℝ 1 (fun z₂' : Vec2 ↦ F₂ y₁ z₂') :=
          hF₂_1.comp ((contDiff_const (c := y₁)).prodMk contDiff_id)
        rw [hK_eq, (hslice.differentiable one_ne_zero z₂).hasFDerivAt.mul_const ((e i).ofLp j)
          |>.fderiv]
        by_cases hji : j = i <;> simp [e, hji]
      rw [Fin.sum_univ_two, hfd_j 0, hfd_j 1]; fin_cases i <;> simp
    have hc_g : ∀ g : Vec2 → Vec2 → Vec2, ContDiff ℝ 1 (Function.uncurry g) →
        Continuous fun p : ℝ × ℝ ↦ (g y₁ (y₁ + p.1 • uvec p.2)).ofLp i * p.1 := fun g hg ↦
      ((((vec2Coord i).continuous.comp
        (hg.continuous.comp ((continuous_const (y := y₁)).prodMk continuous_id))).comp
        (continuous_const.add (continuous_fst.smul (contDiff_uvec_real.continuous.comp
          continuous_snd)))).mul continuous_fst)
    have hsplit_ann := integral_annulus_add_eq (fun z₁ z₂ ↦ (g₁ z₁ z₂).ofLp i)
      (fun z₁ z₂ ↦ (g₂ z₁ z₂).ofLp i) ε R y₁ (hc_g g₁ hg₁_cd) (hc_g g₂ hg₂_cd)
    rw [show (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (fderiv ℝ (fun z₁ ↦ (J_F z₁ (y₁ + r • uvec ψ)).ofLp i) y₁ (e i) +
            fderiv ℝ (fun z₂ ↦ (J_F y₁ z₂).ofLp i) (y₁ + r • uvec ψ) (e i)) * r) =
        ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ((g₁ y₁ (y₁ + r • uvec ψ)).ofLp i + (g₂ y₁ (y₁ + r • uvec ψ)).ofLp i) * r from rfl,
      hsplit_ann]
    have h_eq : (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (g₂ y₁ (y₁ + r • uvec ψ)).ofLp i * r) =
        ∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (∑ j : Fin 2, fderiv ℝ (fun z₂' ↦ (K_i z₂').ofLp j) (y₁ + r • uvec ψ) (e j)) * r :=
      intervalIntegral.integral_congr fun r _ ↦ intervalIntegral.integral_congr fun ψ _ ↦ by
        rw [hdivK_eq]
    rw [h_eq, hdiv2]
    refine congrArg ((annInt g₁ y₁).ofLp i + ·) (intervalIntegral.integral_congr fun ψ _ ↦ ?_)
    have h_in : ⟪K_i (y₁ + ε • uvec ψ), -uvec ψ⟫ = F₂ y₁ (y₁ + ε • uvec ψ) * (-uvec ψ).ofLp i := by
      dsimp only [K_i]; rw [inner_smul_left, conj_trivial, show ⟪e i, -uvec ψ⟫ = (-uvec ψ).ofLp i
        from by change ⟪EuclideanSpace.single i (1 : ℝ), -uvec ψ⟫ = (-uvec ψ).ofLp i
                rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]]
    rw [h_in]
  have hJ_split : ∀ y₁ : Vec2, J_macro y₁ =
      annInt J₁ y₁ + DT • WithLp.toLp 2 fun i ↦
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), F₂ y₁ (y₁ + ε • uvec ψ) * (-uvec ψ).ofLp i * ε := by
    intro y₁; rw [hJ1_ann y₁]; ext i
    simp only [J_macro, hmarg_grad y₁ i, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have hpos_ε : Continuous fun ψ : ℝ ↦ x₁ + ε • uvec ψ :=
    continuous_const.add ((continuous_const (y := ε)).smul contDiff_uvec_real.continuous)
  have hdiv_Jmacro :
      (∑ i : Fin 2, fderiv ℝ (fun z₁ ↦ (J_macro z₁).ofLp i) x₁ (e i)) =
      (∑ i : Fin 2, fderiv ℝ (fun z₁ ↦ (annInt J₁ z₁).ofLp i) x₁ (e i)) +
        DT * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ⟪g₁ x₁ (x₁ + ε • uvec ψ) + g₂ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε := by
    have h_term : ∀ i : Fin 2, fderiv ℝ (fun z₁ ↦ (J_macro z₁).ofLp i) x₁ (e i) =
        fderiv ℝ (fun z₁ ↦ (annInt J₁ z₁).ofLp i) x₁ (e i) +
          DT * fderiv ℝ (fun z₁ ↦ ∫ ψ in (0 : ℝ)..(2 * Real.pi),
            F₂ z₁ (z₁ + ε • uvec ψ) * (-uvec ψ).ofLp i * ε) x₁ (e i) := fun i ↦ by
      have ha_fd := ((annInt_coord_differentiableAt J₁ ε R hR hJ₁_cd x₁ i).hasFDerivAt.add
        ((boundary_circle_coord_differentiableAt F₂ hF₂_1 ε x₁ i).hasFDerivAt.const_mul DT))
      have hcongr : HasFDerivAt (fun z₁ ↦ (J_macro z₁).ofLp i) _ x₁ :=
        ha_fd.congr_of_eventuallyEq (Eventually.of_forall fun z₁ ↦ by
          dsimp only; rw [hJ_split z₁]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rfl)
      rw [hcongr.fderiv]; dsimp only [annInt, uvec]; simp only [add_apply, smul_apply, smul_eq_mul]
    have hi_b : ∀ i : Fin 2, IntervalIntegrable (fun ψ : ℝ ↦
        (fderiv ℝ (fun y₁ ↦ F₂ y₁ (x₁ + ε • uvec ψ)) x₁ (e i) +
          fderiv ℝ (fun y₂ ↦ F₂ x₁ y₂) (x₁ + ε • uvec ψ) (e i)) *
          (-uvec ψ).ofLp i * ε) volume 0 (2 * Real.pi) := fun i ↦
      ((((((vec2Coord i).continuous.comp (hg₁_cd.continuous.comp ((continuous_const (y :=
        x₁)).prodMk
        continuous_id))).comp hpos_ε).add (((vec2Coord i).continuous.comp (hg₂_cd.continuous.comp
        ((continuous_const (y := x₁)).prodMk continuous_id))).comp hpos_ε)).mul ((vec2Coord
        i).continuous.comp contDiff_uvec_real.continuous.neg)).mul
        (continuous_const (y := ε))).intervalIntegrable (μ := volume) _ _
    have h_sum_ψ : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ⟪g₁ x₁ (x₁ + ε • uvec ψ) + g₂ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε) =
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (fderiv ℝ (fun y₁ ↦ F₂ y₁ (x₁ + ε • uvec ψ)) x₁ (e 0) +
            fderiv ℝ (fun y₂ ↦ F₂ x₁ y₂) (x₁ + ε • uvec ψ) (e 0)) * (-uvec ψ).ofLp 0 * ε) +
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (fderiv ℝ (fun y₁ ↦ F₂ y₁ (x₁ + ε • uvec ψ)) x₁ (e 1) +
            fderiv ℝ (fun y₂ ↦ F₂ x₁ y₂) (x₁ + ε • uvec ψ) (e 1)) * (-uvec ψ).ofLp 1 * ε) := by
      rw [← intervalIntegral.integral_add (hi_b 0) (hi_b 1)]
      refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [g₁, g₂, PiLp.add_apply, RCLike.inner_apply, RCLike.conj_to_real]; ring
    rw [Fin.sum_univ_two, h_term 0, h_term 1, Fin.sum_univ_two,
      fderiv_boundary_circle_coord F₂ hF₂_1 ε x₁ 0, fderiv_boundary_circle_coord F₂ hF₂_1 ε x₁ 1,
      h_sum_ψ]; ring
  rw [hmain, hdiv_Jmacro]
  have h1 : IntervalIntegrable (fun ψ : ℝ ↦
      ⟪J₂ x₁ (x₁ + ε • uvec ψ) - J₁ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε) volume 0 (2 * Real.pi) :=
    (((((hJ₂_cd.continuous.comp ((continuous_const (y := x₁)).prodMk hpos_ε)).sub
      (hJ₁_cd.continuous.comp ((continuous_const (y := x₁)).prodMk hpos_ε))).inner
      contDiff_uvec_real.continuous.neg).mul (continuous_const (y := ε)))).intervalIntegrable
      (μ := volume) _ _
  have h2 : IntervalIntegrable (fun ψ : ℝ ↦
      DT * (⟪g₁ x₁ (x₁ + ε • uvec ψ) + g₂ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε))
      volume 0 (2 * Real.pi) :=
    (((((hg₁_cd.continuous.comp ((continuous_const (y := x₁)).prodMk hpos_ε)).add
      (hg₂_cd.continuous.comp ((continuous_const (y := x₁)).prodMk hpos_ε))).inner
      contDiff_uvec_real.continuous.neg).mul
      (continuous_const (y := ε))).const_mul DT).intervalIntegrable (μ := volume) _ _
  have h_bd_match :
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ⟪J₂ x₁ (x₁ + ε • uvec ψ) - J₁ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε) -
      DT * (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ⟪g₁ x₁ (x₁ + ε • uvec ψ) + g₂ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε) =
      -DT * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ⟪g₁ x₁ (x₁ + ε • uvec ψ) + g₂ x₁ (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε := by
    rw [← intervalIntegral.integral_const_mul DT, ← intervalIntegral.integral_const_mul (-DT),
      ← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    set xt := uvec ψ; set x₂ := x₁ + ε • xt
    have hflux := collisionBoundaryFlux_sum_eq DT v₀ (g₁ x₁ x₂) (g₂ x₁ x₂) (F₂ x₁ x₂)
      θ₁ θ₂ (n₁ := xt) (n₂ := -xt) rfl (hbc x₁ ψ)
    have h_inner_eq : ⟪J₂ x₁ x₂ - J₁ x₁ x₂, -xt⟫ - DT * ⟪g₁ x₁ x₂ + g₂ x₁ x₂, -xt⟫ =
        -DT * ⟪g₁ x₁ x₂ + g₂ x₁ x₂, -xt⟫ := by
      rw [show ⟪J₂ x₁ x₂ - J₁ x₁ x₂, -xt⟫ - DT * ⟪g₁ x₁ x₂ + g₂ x₁ x₂, -xt⟫ =
            ⟪J₂ x₁ x₂ - J₁ x₁ x₂ - DT • (g₁ x₁ x₂ + g₂ x₁ x₂), -xt⟫ from by
          symm; rw [inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real],
        show J₂ x₁ x₂ - J₁ x₁ x₂ - DT • (g₁ x₁ x₂ + g₂ x₁ x₂) =
            (DT • g₂ x₁ x₂ - (v₀ * F₂ x₁ x₂) • orientationVec θ₂) +
              ((v₀ * F₂ x₁ x₂) • orientationVec θ₁ - (2 * DT) • g₁ x₁ x₂ - DT • g₂ x₁ x₂) from by
          simp only [J₁, J₂]; ext i; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
        inner_add_left, hflux]
    rw [← mul_assoc DT, ← sub_mul, h_inner_eq, mul_assoc]
  linarith [h_bd_match]

private def hsW (DT v₀ : ℝ) (f : PhaseTorus → ℝ) (θ₁ : AngleCircle)
    (y : SpatialTorus) (θt : AngleCircle) : Vec2 :=
  (2 : ℝ) • hsVectorB f y θ₁ θt - hsVectorA DT v₀ f y θ₁ θt

private lemma hsW_coord {DT : ℝ} (hDT : DT ≠ 0) (v₀ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) (θ₁ : AngleCircle) (y : SpatialTorus) (θt : AngleCircle)
    (i : Fin 2) :
    (hsW DT v₀ f θ₁ y θt).ofLp i =
      (3 / 2 : ℝ) * (f (y, θ₁) * (phaseGradX f (y, θ₁ + θt)).ofLp i) -
        (1 / 2 : ℝ) * (f (y, θ₁ + θt) * (phaseGradX f (y, θ₁)).ofLp i) +
        (v₀ / (2 * DT)) *
          (f (y, θ₁) * f (y, θ₁ + θt) * (relOrientationVec θ₁ θt).ofLp i) := by
  simp only [hsW, hsVectorB_def, hsVectorA_def, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, spatialGrad_apply_coord]
  rw [torusPartDeriv_mul (contDiff_torusLift_slice hf θ₁)
    (contDiff_torusLift_slice hf (θ₁ + θt)) i y,
    ← phaseGradX_apply_coord f (y, θ₁) i, ← phaseGradX_apply_coord f (y, θ₁ + θt) i]
  field_simp [hDT]; ring

private lemma hsW_contDiff {DT : ℝ} (hDT : DT ≠ 0) (v₀ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (θ₁ θt : AngleCircle) (j : Fin 2) :
    ContDiff ℝ 1 (torusLift fun y ↦ (hsW DT v₀ f θ₁ y θt).ofLp j) := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  rw [show (fun y ↦ (hsW DT v₀ f θ₁ y θt).ofLp j) = fun y ↦
      (3 / 2 : ℝ) * (f (y, θ₁) * (phaseGradX f (y, θ₁ + θt)).ofLp j) -
        (1 / 2 : ℝ) * (f (y, θ₁ + θt) * (phaseGradX f (y, θ₁)).ofLp j) +
        (v₀ / (2 * DT)) *
          (f (y, θ₁) * f (y, θ₁ + θt) * (relOrientationVec θ₁ θt).ofLp j) from
    funext fun y ↦ hsW_coord hDT v₀ hf1 θ₁ y θt j]
  have hs0 := contDiff_torusLift_slice (n := 1) hf1 θ₁
  have hs1 := contDiff_torusLift_slice (n := 1) hf1 (θ₁ + θt)
  exact torusLift_contDiff_add
    (torusLift_contDiff_sub
      (torusLift_contDiff_const_mul _
        (torusLift_contDiff_mul hs0 (contDiff_torusLift_grad_slice hf (θ₁ + θt) j)))
      (torusLift_contDiff_const_mul _
        (torusLift_contDiff_mul hs1 (contDiff_torusLift_grad_slice hf θ₁ j))))
    (torusLift_contDiff_const_mul _
      (torusLift_contDiff_mul (torusLift_contDiff_mul hs0 hs1)
        (torusLift_contDiff_const ((relOrientationVec θ₁ θt).ofLp j))))

private lemma hsW_joint_continuous {DT : ℝ} (hDT : DT ≠ 0) (v₀ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) (θ₁ : AngleCircle) (i : Fin 2) :
    Continuous fun p : SpatialTorus × AngleCircle ↦ (hsW DT v₀ f θ₁ p.1 p.2).ofLp i := by
  rw [show (fun p : SpatialTorus × AngleCircle ↦ (hsW DT v₀ f θ₁ p.1 p.2).ofLp i) = fun p ↦
      (3 / 2 : ℝ) * (f (p.1, θ₁) * (phaseGradX f (p.1, θ₁ + p.2)).ofLp i) -
      (1 / 2 : ℝ) * (f (p.1, θ₁ + p.2) * (phaseGradX f (p.1, θ₁)).ofLp i) +
      (v₀ / (2 * DT)) * ((f (p.1, θ₁) * f (p.1, θ₁ + p.2)) *
        ((orientationVec θ₁).ofLp i - (orientationVec (θ₁ + p.2)).ofLp i)) from
    funext fun p ↦ by
      rw [hsW_coord hDT v₀ hf θ₁ p.1 p.2 i, relOrientationVec_apply, PiLp.sub_apply]]
  have hsh : Continuous fun p : SpatialTorus × AngleCircle ↦ (p.1, θ₁ + p.2) :=
    continuous_fst.prodMk ((continuous_const (y := θ₁)).add continuous_snd)
  have hc₀ : Continuous fun p : SpatialTorus × AngleCircle ↦ (p.1, θ₁) :=
    (continuous_fst (X := SpatialTorus) (Y := AngleCircle)).prodMk continuous_const
  have h0 := hf.continuous.comp hc₀
  have hg0 := (continuous_phaseGradX_coord hf i).comp hc₀
  have he := (continuous_orientationVec_coord i).comp ((continuous_const (y := θ₁)).add
    (continuous_snd (X := SpatialTorus) (Y := AngleCircle)))
  exact (((h0.mul ((continuous_phaseGradX_coord hf i).comp hsh)).const_mul _).sub
    (((hf.continuous.comp hsh).mul hg0).const_mul _)).add
    (((h0.mul (hf.continuous.comp hsh)).mul
      ((continuous_const (y := (orientationVec θ₁).ofLp i)).sub he)).const_mul _)

private lemma hsW_diag_deriv_continuous {DT : ℝ} (hDT : DT ≠ 0) (v₀ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (θ₁ : AngleCircle) (i : Fin 2) :
    Continuous fun p : SpatialTorus × AngleCircle ↦
      torusPartDeriv (fun y ↦ (hsW DT v₀ f θ₁ y p.2).ofLp i) i p.1 := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hpt : (fun p : SpatialTorus × AngleCircle ↦
        torusPartDeriv (fun y ↦ (hsW DT v₀ f θ₁ y p.2).ofLp i) i p.1) = fun p ↦
      (3 / 2 : ℝ) * ((phaseGradX f (p.1, θ₁)).ofLp i * (phaseGradX f (p.1, θ₁ + p.2)).ofLp i +
          f (p.1, θ₁) * torusPartDeriv (fun z ↦ (phaseGradX f (z, θ₁ + p.2)).ofLp i) i p.1) -
        (1 / 2 : ℝ) * ((phaseGradX f (p.1, θ₁ + p.2)).ofLp i * (phaseGradX f (p.1, θ₁)).ofLp i +
          f (p.1, θ₁ + p.2) * torusPartDeriv (fun z ↦ (phaseGradX f (z, θ₁)).ofLp i) i p.1) +
        (v₀ / (2 * DT)) * (((phaseGradX f (p.1, θ₁)).ofLp i * f (p.1, θ₁ + p.2) +
          f (p.1, θ₁) * (phaseGradX f (p.1, θ₁ + p.2)).ofLp i) *
          ((orientationVec θ₁).ofLp i - (orientationVec (θ₁ + p.2)).ofLp i)) :=
    funext fun p ↦ by
      have hs0 := contDiff_torusLift_slice (n := 1) hf1 θ₁
      have hs1 := contDiff_torusLift_slice (n := 1) hf1 (θ₁ + p.2)
      have hg0 := contDiff_torusLift_grad_slice hf θ₁ i
      have hg1 := contDiff_torusLift_grad_slice hf (θ₁ + p.2) i
      have hA1 := torusLift_contDiff_const_mul (3 / 2 : ℝ) (torusLift_contDiff_mul hs0 hg1)
      have hA2 := torusLift_contDiff_const_mul (1 / 2 : ℝ) (torusLift_contDiff_mul hs1 hg0)
      have hB := torusLift_contDiff_const_mul (v₀ / (2 * DT))
        (torusLift_contDiff_mul (torusLift_contDiff_mul hs0 hs1)
          (torusLift_contDiff_const ((relOrientationVec θ₁ p.2).ofLp i)))
      rw [show (fun y ↦ (hsW DT v₀ f θ₁ y p.2).ofLp i) = _ from
          funext fun y ↦ hsW_coord hDT v₀ hf1 θ₁ y p.2 i,
        torusPartDeriv_add_eq (torusLift_contDiff_sub hA1 hA2) hB,
        torusPartDeriv_sub_eq hA1 hA2,
        torusPartDeriv_const_mul_eq, torusPartDeriv_const_mul_eq, torusPartDeriv_const_mul_eq,
        torusPartDeriv_mul_const_eq, torusPartDeriv_mul hs0 hg1, torusPartDeriv_mul hs1 hg0,
        torusPartDeriv_mul hs0 hs1,
        ← phaseGradX_apply_coord f (p.1, θ₁) i, ← phaseGradX_apply_coord f (p.1, θ₁ + p.2) i,
        relOrientationVec_apply, PiLp.sub_apply]
  rw [hpt]
  have hsh : Continuous fun p : SpatialTorus × AngleCircle ↦ (p.1, θ₁ + p.2) :=
    continuous_fst.prodMk ((continuous_const (y := θ₁)).add continuous_snd)
  have hc₀ : Continuous fun p : SpatialTorus × AngleCircle ↦ (p.1, θ₁) :=
    (continuous_fst (X := SpatialTorus) (Y := AngleCircle)).prodMk continuous_const
  have hf_0 := hf1.continuous.comp hc₀
  have hf_s := hf1.continuous.comp hsh
  have hg_0 := (continuous_phaseGradX_coord hf1 i).comp hc₀
  have hg_s := (continuous_phaseGradX_coord hf1 i).comp hsh
  have hd2 := continuous_torusPartDeriv_phaseGradX_diag hf i
  have hd2_0 := hd2.comp hc₀
  have hd2_s := hd2.comp hsh
  have hrel := (continuous_const (y := (orientationVec θ₁).ofLp i)).sub
    ((continuous_orientationVec_coord i).comp ((continuous_const (y := θ₁)).add
      (continuous_snd (X := SpatialTorus) (Y := AngleCircle))))
  exact ((((hg_0.mul hg_s).add (hf_0.mul hd2_s)).const_mul _).sub
    (((hg_s.mul hg_0).add (hf_s.mul hd2_0)).const_mul _)).add
    ((((hg_0.mul hf_s).add (hf_0.mul hg_s)).mul hrel).const_mul _)

private lemma integral_angleCircle_doubleSum_orientationVec (M : Fin 2 → Fin 2 → ℝ) :
    (∫ ψ : AngleCircle, ∑ i : Fin 2, ∑ j : Fin 2,
      M i j * ((orientationVec ψ).ofLp j * (orientationVec ψ).ofLp i)) =
      Real.pi * ∑ i : Fin 2, M i i := by
  have hi_ee : ∀ i j : Fin 2, Integrable (fun ψ : AngleCircle ↦
      M i j * ((orientationVec ψ).ofLp j * (orientationVec ψ).ofLp i)) := fun i j ↦
    integrable_angle (continuous_const.mul
      ((continuous_orientationVec_coord j).mul (continuous_orientationVec_coord i)))
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi_ee i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hi_ee _ j, integral_const_mul,
    integral_orientationVec_mul, Fin.sum_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]; ring

private lemma hsContactIntegral_psi {DT : ℝ} (hDT : DT ≠ 0) (v₀ ε : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (x : SpatialTorus) (θ₁ θt : AngleCircle) :
    (∫ ψ : AngleCircle,
      ⟪spatialGrad (fun x₁ ↦ f (x₁, θ₁) * f (x₁, θ₁ + θt) +
        ε * hsInnerOrder1Sol (hsVectorA DT v₀ f x₁ θ₁ θt)
          (hsVectorB f x₁ θ₁ θt) (orientationVec ψ)) x,
        orientationVec ψ⟫) =
    ε * Real.pi * ∑ i : Fin 2, torusPartDeriv (fun x₁ ↦ (hsW DT v₀ f θ₁ x₁ θt).ofLp i) i x := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hW_sm := fun j ↦ hsW_contDiff hDT v₀ hf θ₁ θt j
  have hprod_sm : ContDiff ℝ 1 (torusLift fun y ↦ f (y, θ₁) * f (y, θ₁ + θt)) :=
    torusLift_contDiff_mul (contDiff_torusLift_slice hf1 θ₁) (contDiff_torusLift_slice hf1 (θ₁ +
      θt))
  have hinner_ψ : ∀ ψ : AngleCircle,
      ⟪spatialGrad (fun x₁ ↦ f (x₁, θ₁) * f (x₁, θ₁ + θt) +
        ε * hsInnerOrder1Sol (hsVectorA DT v₀ f x₁ θ₁ θt)
          (hsVectorB f x₁ θ₁ θt) (orientationVec ψ)) x, orientationVec ψ⟫ =
      ∑ i : Fin 2, (torusPartDeriv (fun x₁ ↦ f (x₁, θ₁) * f (x₁, θ₁ + θt)) i x) *
          (orientationVec ψ).ofLp i +
      ε * ∑ i : Fin 2, ∑ j : Fin 2,
        torusPartDeriv (fun x₁ ↦ (hsW DT v₀ f θ₁ x₁ θt).ofLp j) i x *
          ((orientationVec ψ).ofLp j * (orientationVec ψ).ofLp i) := fun ψ ↦ by
    have hW_lin : (fun x₁ : SpatialTorus ↦
          ε * hsInnerOrder1Sol (hsVectorA DT v₀ f x₁ θ₁ θt)
            (hsVectorB f x₁ θ₁ θt) (orientationVec ψ)) = fun x₁ ↦
        (ε * (orientationVec ψ).ofLp 0) * (hsW DT v₀ f θ₁ x₁ θt).ofLp 0 +
          (ε * (orientationVec ψ).ofLp 1) * (hsW DT v₀ f θ₁ x₁ θt).ofLp 1 := funext fun x₁ ↦ by
      rw [hsInnerOrder1Sol_orientationVec, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, RCLike.conj_to_real, hsW]; ring
    have hcd0 := torusLift_contDiff_const_mul (ε * (orientationVec ψ).ofLp 0) (hW_sm 0)
    have hcd1 := torusLift_contDiff_const_mul (ε * (orientationVec ψ).ofLp 1) (hW_sm 1)
    have hcd_W : ContDiff ℝ 1 (torusLift fun x₁ ↦ ε * hsInnerOrder1Sol (hsVectorA DT v₀ f x₁ θ₁ θt)
        (hsVectorB f x₁ θ₁ θt) (orientationVec ψ)) := by
          rw [hW_lin]; exact torusLift_contDiff_add hcd0 hcd1
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [spatialGrad_apply_coord, RCLike.inner_apply, RCLike.conj_to_real,
      torusPartDeriv_add_eq hprod_sm hcd_W, hW_lin,
      torusPartDeriv_add_eq hcd0 hcd1, torusPartDeriv_const_mul_eq, Fin.sum_univ_two]; ring
  simp_rw [hinner_ψ]
  have hi_e : ∀ i : Fin 2, Integrable (fun ψ : AngleCircle ↦
      torusPartDeriv (fun x₁ ↦ f (x₁, θ₁) * f (x₁, θ₁ + θt)) i x * (orientationVec ψ).ofLp i) :=
    fun i ↦ integrable_angle (continuous_const.mul (continuous_orientationVec_coord i))
  have hIa := integrable_finsetSum Finset.univ fun i _ ↦ hi_e i
  have hIb : Integrable (fun ψ : AngleCircle ↦
      ε * ∑ i : Fin 2, ∑ j : Fin 2,
        torusPartDeriv (fun x₁ ↦ (hsW DT v₀ f θ₁ x₁ θt).ofLp j) i x *
          ((orientationVec ψ).ofLp j * (orientationVec ψ).ofLp i)) :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_angle (continuous_const.mul ((continuous_orientationVec_coord j).mul
        (continuous_orientationVec_coord i)))).const_mul ε
  rw [integral_add hIa hIb, integral_finsetSum Finset.univ fun i _ ↦ hi_e i,
    integral_const_mul, integral_angleCircle_doubleSum_orientationVec]
  simp_rw [integral_const_mul, integral_orientationVec_coord, mul_zero, Finset.sum_const_zero,
    zero_add, ← mul_assoc]

private lemma hsW_integral {DT : ℝ} (hDT : DT ≠ 0) (v₀ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) (θ₁ : AngleCircle) (y : SpatialTorus) (i : Fin 2) :
    (∫ θt : AngleCircle, (hsW DT v₀ f θ₁ y θt).ofLp i) =
      (1 / (2 * DT)) *
        ((3 * DT * f (y, θ₁)) * (spatialGrad (spaceDensity f) y).ofLp i -
          (DT * spaceDensity f y) * (phaseGradX f (y, θ₁)).ofLp i +
          (v₀ * f (y, θ₁)) *
            (spaceDensity f y * (orientationVec θ₁).ofLp i - (polarisation f y).ofLp i)) := by
  have hfc1 := hf.continuous.comp ((continuous_const (y := y)).prodMk
    ((continuous_const (y := θ₁)).add continuous_id))
  have hgc1 := (continuous_phaseGradX_coord hf i).comp ((continuous_const (y := y)).prodMk
    ((continuous_const (y := θ₁)).add continuous_id))
  have hec1 := (continuous_orientationVec_coord i).comp ((continuous_const (y :=
    θ₁)).add continuous_id)
  have hθ_rho : (∫ θt : AngleCircle, f (y, θ₁ + θt)) = spaceDensity f y := by
    rw [spaceDensity_apply]; exact integral_add_left_eq_self (fun θ ↦ f (y, θ)) θ₁
  have hθ_swap : (∫ θt : AngleCircle, f (y, θ₁ + θt) * (orientationVec (θ₁ + θt)).ofLp i) =
      (polarisation f y).ofLp i := by
    rw [polarisation_apply_coord]
    exact integral_add_left_eq_self (fun θ ↦ f (y, θ) * (orientationVec θ).ofLp i) θ₁
  have hgrad_shift : (∫ θt : AngleCircle, (phaseGradX f (y, θ₁ + θt)).ofLp i) =
      (spatialGrad (spaceDensity f) y).ofLp i := by
    rw [integral_add_left_eq_self (fun θ ↦ (phaseGradX f (y, θ)).ofLp i) θ₁,
      spatialGrad_apply_coord, show spaceDensity f = fun z ↦ ∫ θ : AngleCircle, f (z, θ) from
        funext fun z ↦ spaceDensity_apply f z,
      torusPartDeriv_integral_angleCircle hf.continuous (fun θ ↦ contDiff_torusLift_slice hf θ) (by
        rw [show (fun p : SpatialTorus × AngleCircle ↦ torusPartDeriv (fun z ↦ f (z, p.2)) i p.1) =
          fun p ↦ (phaseGradX f p).ofLp i from funext fun p ↦ by rw [phaseGradX_apply_coord]]
        exact continuous_phaseGradX_coord hf i) y]
    simp_rw [phaseGradX_apply_coord]
  let a₁ : AngleCircle → ℝ := fun θt ↦ (3 / 2 : ℝ) * f (y, θ₁) * (phaseGradX f (y, θ₁ + θt)).ofLp i
  let a₂ : AngleCircle → ℝ := fun θt ↦ (1 / 2 : ℝ) * (phaseGradX f (y, θ₁)).ofLp i * f (y, θ₁ + θt)
  let b₁ : AngleCircle → ℝ := fun θt ↦ (orientationVec θ₁).ofLp i * f (y, θ₁ + θt)
  let b₂ : AngleCircle → ℝ := fun θt ↦ f (y, θ₁ + θt) * (orientationVec (θ₁ + θt)).ofLp i
  have ha₁ : Continuous a₁ := hgc1.const_mul _
  have ha₂ : Continuous a₂ := hfc1.const_mul _
  have hb₁ : Continuous b₁ := hfc1.const_mul _
  have hb₂ : Continuous b₂ := hfc1.mul hec1
  have ha_sub : Continuous fun θt ↦ a₁ θt - a₂ θt := ha₁.sub ha₂
  have hb_sub : Continuous fun θt ↦ (v₀ / (2 * DT) * f (y, θ₁)) * (b₁ θt - b₂ θt) :=
    (hb₁.sub hb₂).const_mul _
  rw [show (fun θt : AngleCircle ↦ (hsW DT v₀ f θ₁ y θt).ofLp i) =
      fun θt ↦ (a₁ θt - a₂ θt) + (v₀ / (2 * DT) * f (y, θ₁)) * (b₁ θt - b₂ θt) from
    funext fun θt ↦ by
      rw [hsW_coord hDT v₀ hf θ₁ y θt i, relOrientationVec_apply]
      simp only [a₁, a₂, b₁, b₂, PiLp.sub_apply]; ring,
    integral_add (integrable_angle ha_sub) (integrable_angle hb_sub),
    integral_sub (integrable_angle ha₁) (integrable_angle ha₂),
    integral_const_mul (v₀ / (2 * DT) * f (y, θ₁)) (fun θ ↦ b₁ θ - b₂ θ),
    integral_sub (integrable_angle hb₁) (integrable_angle hb₂)]
  simp only [a₁, a₂, b₁, b₂, integral_const_mul, hθ_rho, hθ_swap, hgrad_shift]
  field_simp [hDT]

/-- Exact evaluation of the inner-expansion contact-surface integral: for `DT ≠ 0` and
`IsSmoothPhase 2 f`, `hsContactIntegral DT v₀ ε f x θ₁` equals
`(π / 2) ε² ∇_x · (3 D_T f ∇_x ρ - D_T ρ ∇_x f + v₀ f (ρ e(θ₁) - p))`. -/
theorem hsContactIntegral_eq {DT : ℝ} (hDT : DT ≠ 0) (v₀ ε : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (x : SpatialTorus) (θ₁ : AngleCircle) :
    hsContactIntegral DT v₀ ε f x θ₁ =
      (Real.pi / 2) * ε ^ 2 *
        spatialDiv (fun y ↦
          (3 * DT * f (y, θ₁)) • spatialGrad (spaceDensity f) y -
            (DT * spaceDensity f y) • phaseGradX f (y, θ₁) +
            (v₀ * f (y, θ₁)) • (spaceDensity f y • orientationVec θ₁ - polarisation f y)) x := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hcont_dW := fun i ↦ hsW_diag_deriv_continuous hDT v₀ hf θ₁ i
  have hcomm_i : ∀ i : Fin 2,
      (∫ θt : AngleCircle, torusPartDeriv (fun y ↦ (hsW DT v₀ f θ₁ y θt).ofLp i) i x) =
        torusPartDeriv (fun y ↦ ∫ θt : AngleCircle, (hsW DT v₀ f θ₁ y θt).ofLp i) i x :=
    fun i ↦ (torusPartDeriv_integral_angleCircle (hsW_joint_continuous hDT v₀ hf1 θ₁ i)
      (fun θt ↦ hsW_contDiff hDT v₀ hf θ₁ θt i) (hcont_dW i) x).symm
  rw [hsContactIntegral_def]; simp_rw [hsContactIntegral_psi hDT v₀ ε hf x θ₁]
  have hsum_eval : (∫ θt : AngleCircle, ε * Real.pi * ∑ i : Fin 2,
      torusPartDeriv (fun x₁ ↦ (hsW DT v₀ f θ₁ x₁ θt).ofLp i) i x) =
      ε * Real.pi * ∑ i : Fin 2,
        torusPartDeriv (fun y ↦ ∫ θt : AngleCircle, (hsW DT v₀ f θ₁ y θt).ofLp i) i x := by
    have hd_slice : ∀ i : Fin 2, Continuous fun θt : AngleCircle ↦
        torusPartDeriv (fun y ↦ (hsW DT v₀ f θ₁ y θt).ofLp i) i x :=
      fun i ↦ (hcont_dW i).comp ((continuous_const (y := x)).prodMk continuous_id)
    simp_rw [Fin.sum_univ_two]
    rw [integral_const_mul, integral_add₂_angle (hd_slice 0) (hd_slice 1), hcomm_i 0, hcomm_i 1]
  have hdiv_eq : (∑ i : Fin 2, torusPartDeriv (fun y ↦ ∫ θt : AngleCircle,
        (hsW DT v₀ f θ₁ y θt).ofLp i) i x) =
      (1 / (2 * DT)) * spatialDiv (fun y ↦ (3 * DT * f (y, θ₁)) • spatialGrad (spaceDensity f) y -
        (DT * spaceDensity f y) • phaseGradX f (y, θ₁) +
        (v₀ * f (y, θ₁)) • (spaceDensity f y • orientationVec θ₁ - polarisation f y)) x := by
    rw [spatialDiv_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← torusPartDeriv_const_mul_eq]; congr 1; ext y; exact hsW_integral hDT v₀ hf1 θ₁ y i
  rw [hsum_eval, hdiv_eq]
  set S := spatialDiv (fun y ↦ (3 * DT * f (y, θ₁)) • spatialGrad (spaceDensity f) y -
    (DT * spaceDensity f y) • phaseGradX f (y, θ₁) +
    (v₀ * f (y, θ₁)) • (spaceDensity f y • orientationVec θ₁ - polarisation f y)) x
  field_simp [hDT]

private lemma spatialDiv_sub_add_smul {F₀ F₁ F₂ : SpatialTorus → Vec2}
    (h₀ : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (F₀ y).ofLp i))
    (h₁ : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (F₁ y).ofLp i))
    (h₂ : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (F₂ y).ofLp i))
    (a b c : ℝ) (x : SpatialTorus) :
    spatialDiv (fun y ↦ a • F₀ y - b • F₁ y + c • F₂ y) x =
      a * spatialDiv F₀ x - b * spatialDiv F₁ x + c * spatialDiv F₂ x := by
  simp_rw [spatialDiv_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [torusPartDeriv_add_eq (torusLift_contDiff_sub (torusLift_contDiff_const_mul a (h₀ i))
      (torusLift_contDiff_const_mul b (h₁ i))) (torusLift_contDiff_const_mul c (h₂ i)),
    torusPartDeriv_sub_eq (torusLift_contDiff_const_mul a (h₀ i))
      (torusLift_contDiff_const_mul b (h₁ i)),
    torusPartDeriv_const_mul_eq, torusPartDeriv_const_mul_eq, torusPartDeriv_const_mul_eq]

/-- Adding `(N - 1)` hard-sphere contact integrals to the free active Brownian particle operator
`-v₀ ∇ · (f e(θ)) + D_T Δ f + D_R ∂_θ² f` with volume fraction `φ = (N - 1) ε² π / 2` yields
`unrescaledModel3RHS v₀ DT DR φ f (x, θ₁)`. -/
theorem freeABPRHS_add_hsContactIntegral_eq_unrescaledModel3RHS
    (N : ℕ) {DT : ℝ} (hDT : DT ≠ 0) (DR v₀ ε : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (x : SpatialTorus) (θ₁ : AngleCircle) :
    let φ : ℝ := ((N : ℝ) - 1) * (ε ^ 2 * Real.pi / 2);
    -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) (x, θ₁) +
        DT * phaseLaplacianX f (x, θ₁) + DR * phaseLaplacianTheta f (x, θ₁) +
        ((N : ℝ) - 1) * hsContactIntegral DT v₀ ε f x θ₁ =
      unrescaledModel3RHS v₀ DT DR φ f (x, θ₁) := by
  intro φ
  rw [hsContactIntegral_eq hDT v₀ ε hf x θ₁, unrescaledModel3RHS_apply]
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hs := contDiff_torusLift_slice hf1 θ₁
  have hgf := fun i ↦ contDiff_torusLift_grad_slice hf θ₁ i
  have hρ := (isSmoothSpatial_iff 1 _).mp ((isSmoothSpatial_two_spaceDensity hf).of_le one_le_two)
  have hgρ := fun i ↦ contDiff_torusLift_grad_rho hf i
  have hp := fun i ↦ contDiff_torusLift_polarisation_coord (n := 1) hf1 i
  have hsm1 := fun i ↦ torusLift_contDiff_mul hs (hgρ i)
  have hsm2 := fun i ↦ torusLift_contDiff_mul hρ (hgf i)
  have hsm3 := fun i ↦ torusLift_contDiff_mul (torusLift_contDiff_mul hs hρ)
    (torusLift_contDiff_const ((orientationVec θ₁).ofLp i))
  have hsm4 := fun i ↦ torusLift_contDiff_mul hs (hp i)
  have hsm5 := fun i ↦ torusLift_contDiff_mul hs
    (torusLift_contDiff_const ((orientationVec θ₁).ofLp i))
  have h_lhs : spatialDiv (fun y ↦
        (3 * DT * f (y, θ₁)) • spatialGrad (spaceDensity f) y -
          (DT * spaceDensity f y) • phaseGradX f (y, θ₁) +
          (v₀ * f (y, θ₁)) • (spaceDensity f y • orientationVec θ₁ - polarisation f y)) x =
      (3 * DT) * spatialDiv (fun y ↦ f (y, θ₁) • spatialGrad (spaceDensity f) y) x -
        DT * spatialDiv (fun y ↦ spaceDensity f y • phaseGradX f (y, θ₁)) x +
        v₀ * (spatialDiv (fun y ↦ (f (y, θ₁) * spaceDensity f y) • orientationVec θ₁) x -
          spatialDiv (fun y ↦ f (y, θ₁) • polarisation f y) x) := by
    rw [show (fun y : SpatialTorus ↦
          (3 * DT * f (y, θ₁)) • spatialGrad (spaceDensity f) y -
            (DT * spaceDensity f y) • phaseGradX f (y, θ₁) +
            (v₀ * f (y, θ₁)) • (spaceDensity f y • orientationVec θ₁ - polarisation f y)) =
        fun y ↦ (3 * DT) • (f (y, θ₁) • spatialGrad (spaceDensity f) y) -
          DT • (spaceDensity f y • phaseGradX f (y, θ₁)) +
          v₀ • ((f (y, θ₁) * spaceDensity f y) • orientationVec θ₁ -
            f (y, θ₁) • polarisation f y) from by ext y i; simp; ring,
      spatialDiv_sub_add_smul hsm1 hsm2 (fun i ↦ torusLift_contDiff_sub (hsm3 i) (hsm4 i)),
      show spatialDiv (fun y ↦ (f (y, θ₁) * spaceDensity f y) • orientationVec θ₁ -
            f (y, θ₁) • polarisation f y) x =
          spatialDiv (fun y ↦ (f (y, θ₁) * spaceDensity f y) • orientationVec θ₁) x -
            spatialDiv (fun y ↦ f (y, θ₁) • polarisation f y) x from by
        rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply]
        simp_rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [Finset.sum_congr rfl fun i _ ↦ torusPartDeriv_sub_eq (hsm3 i) (hsm4 i) i x,
          Finset.sum_sub_distrib]]
  have h1 : phaseDivX (fun η ↦
        (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2 +
          (φ * f η) • polarisation f η.1) (x, θ₁) =
      phaseDivX (fun η ↦ f η • orientationVec η.2) (x, θ₁) -
        φ * spatialDiv (fun y ↦ (f (y, θ₁) * spaceDensity f y) • orientationVec θ₁) x +
        φ * spatialDiv (fun y ↦ f (y, θ₁) • polarisation f y) x := by
    rw [phaseDivX_apply, phaseDivX_apply]; dsimp only
    rw [← spatialDiv_apply (F := fun y ↦ (f (y, θ₁) * (1 - φ * spaceDensity f y)) •
          orientationVec θ₁ + (φ * f (y, θ₁)) • polarisation f y),
      ← spatialDiv_apply (F := fun y ↦ f (y, θ₁) • orientationVec θ₁),
      show (fun y : SpatialTorus ↦ (f (y, θ₁) * (1 - φ * spaceDensity f y)) • orientationVec θ₁ +
          (φ * f (y, θ₁)) • polarisation f y) =
        fun y ↦ (1 : ℝ) • (f (y, θ₁) • orientationVec θ₁) -
          φ • ((f (y, θ₁) * spaceDensity f y) • orientationVec θ₁) +
          φ • (f (y, θ₁) • polarisation f y) from by ext y i; simp; ring,
      spatialDiv_sub_add_smul hsm5 hsm3 hsm4 1 φ φ x, one_mul]
  have h2 : phaseDivX (fun η ↦ (1 - φ * spaceDensity f η.1) • phaseGradX f η +
        (3 * φ * f η) • spatialGrad (spaceDensity f) η.1) (x, θ₁) =
      phaseLaplacianX f (x, θ₁) - φ * spatialDiv (fun y ↦ spaceDensity f y •
        phaseGradX f (y, θ₁)) x + (3 * φ) * spatialDiv (fun y ↦ f (y, θ₁) •
          spatialGrad (spaceDensity f) y) x := by
    rw [phaseDivX_apply, phaseLaplacianX_apply]; dsimp only
    rw [← spatialDiv_apply (F := fun y ↦ (1 - φ * spaceDensity f y) • phaseGradX f (y, θ₁) +
          (3 * φ * f (y, θ₁)) • spatialGrad (spaceDensity f) y),
      show (∑ i : Fin 2, torusPartDeriv (torusPartDeriv (fun z ↦ f (z, θ₁)) i) i x) =
          spatialDiv (fun y ↦ phaseGradX f (y, θ₁)) x from by
        rw [spatialDiv_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [phaseGradX_apply_coord],
      show (fun y : SpatialTorus ↦ (1 - φ * spaceDensity f y) • phaseGradX f (y, θ₁) +
          (3 * φ * f (y, θ₁)) • spatialGrad (spaceDensity f) y) =
        fun y ↦ (1 : ℝ) • phaseGradX f (y, θ₁) - φ • (spaceDensity f y • phaseGradX f (y, θ₁)) +
          (3 * φ) • (f (y, θ₁) • spatialGrad (spaceDensity f) y) from by ext y i; simp; ring,
      spatialDiv_sub_add_smul hgf hsm2 hsm1 1 φ (3 * φ) x, one_mul]
  rw [h_lhs, h1, h2, ← mul_assoc ((N : ℝ) - 1),
    show ((N : ℝ) - 1) * (Real.pi / 2 * ε ^ 2) = φ from by dsimp only [φ]; ring]; ring

end Papers.arxiv_2110_07054
end
