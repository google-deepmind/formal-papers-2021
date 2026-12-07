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

public import Papers.arxiv_2110_07054.Models
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.Bornology.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Hard-Sphere Inner Asymptotics and Exterior Harmonic Dipole Problem

This module formalizes the two-particle hard-sphere collision no-flux condition, inner-coordinate
rescaled Fokker–Planck and boundary-condition transformations, first-order outer matching, and
leading-order and `O(ε)` exterior harmonic dipole problems for *Phase Separation in Systems of
Interacting Active Brownian Particles* (`arXiv:2110.07054v4`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.SatisfiesCollisionNoFlux`,
  `Papers.arxiv_2110_07054.collisionBoundaryFlux_sum_eq`: collision no-flux BC and boundary
  integrand reduction.
* `Papers.arxiv_2110_07054.relOrientationVec`,
  `Papers.arxiv_2110_07054.innerCoord_sum_spatialGrad_eq`,
  `Papers.arxiv_2110_07054.innerCoord_fokkerPlanck_eq`,
  `Papers.arxiv_2110_07054.innerCoord_collisionNoFlux_iff`,
  `Papers.arxiv_2110_07054.outerMatching_hasDerivAt`: inner-coordinate PDE/BC transformations
  and first-order outer Taylor matching.
* `Papers.arxiv_2110_07054.hsLeadingSol`,
  `Papers.arxiv_2110_07054.hsLeadingSol_exterior_problem`,
  `Papers.arxiv_2110_07054.hsVectorA`, `Papers.arxiv_2110_07054.hsVectorB`,
  `Papers.arxiv_2110_07054.hsInnerOrder1Sol`,
  `Papers.arxiv_2110_07054.harmonicAt_hsInnerOrder1Sol`,
  `Papers.arxiv_2110_07054.hsInnerOrder1Sol_radialDeriv_unit`,
  `Papers.arxiv_2110_07054.hsInnerOrder1Sol_tendsto_cobounded`,
  `Papers.arxiv_2110_07054.hsOrder1_exterior_problem`: leading-order and `O(ε)` exterior
  harmonic dipole problems.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`, Section 2.3):
  `\label{F2_eq}`, and `\label{hs_order1_sol}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter Gradient InnerProductSpace MeasureTheory Real Set Topology
open TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Perforated hard-sphere collision no-flux condition and boundary reduction -/

/-- Two-particle hard-sphere no-flux collision boundary condition on `|x₁ - x₂| = ε`:
`⟨D_T g₁ - v₀ F₂ e(θ₁), n₁⟩ + ⟨D_T g₂ - v₀ F₂ e(θ₂), n₂⟩ = 0`. -/
def SatisfiesCollisionNoFlux (DT v₀ : ℝ) (g₁ g₂ : Vec2) (F₂ : ℝ)
    (θ₁ θ₂ : AngleCircle) (n₁ n₂ : Vec2) : Prop :=
  ⟪DT • g₁ - (v₀ * F₂) • orientationVec θ₁, n₁⟫ +
    ⟪DT • g₂ - (v₀ * F₂) • orientationVec θ₂, n₂⟫ = 0

@[simp, grind =]
theorem satisfiesCollisionNoFlux_iff (DT v₀ : ℝ) (g₁ g₂ : Vec2) (F₂ : ℝ)
    (θ₁ θ₂ : AngleCircle) (n₁ n₂ : Vec2) :
    SatisfiesCollisionNoFlux DT v₀ g₁ g₂ F₂ θ₁ θ₂ n₁ n₂ ↔
      ⟪DT • g₁ - (v₀ * F₂) • orientationVec θ₁, n₁⟫ +
        ⟪DT • g₂ - (v₀ * F₂) • orientationVec θ₂, n₂⟫ = 0 := by
  rfl

/-- Exact collision-surface integrand reduction: when `n₂ = -n₁` and
`SatisfiesCollisionNoFlux DT v₀ g₁ g₂ F₂ θ₁ θ₂ n₁ n₂` holds, the sum of the divergence-theorem
flux `⟨D_T g₂ - v₀ F₂ e(θ₂), n₂⟩` and the Reynolds-transport flux
`⟨v₀ F₂ e(θ₁) - 2 D_T g₁ - D_T g₂, n₂⟩` simplifies to `-D_T ⟨g₁ + g₂, n₂⟩`. -/
theorem collisionBoundaryFlux_sum_eq (DT v₀ : ℝ) (g₁ g₂ : Vec2) (F₂ : ℝ)
    (θ₁ θ₂ : AngleCircle) {n₁ n₂ : Vec2} (hn : n₂ = -n₁)
    (hbc : SatisfiesCollisionNoFlux DT v₀ g₁ g₂ F₂ θ₁ θ₂ n₁ n₂) :
    ⟪DT • g₂ - (v₀ * F₂) • orientationVec θ₂, n₂⟫ +
        ⟪(v₀ * F₂) • orientationVec θ₁ - (2 * DT) • g₁ - DT • g₂, n₂⟫ =
      -DT * ⟪g₁ + g₂, n₂⟫ := by
  simp only [satisfiesCollisionNoFlux_iff, hn, inner_neg_right, inner_sub_left,
    inner_add_left, inner_smul_left, RCLike.conj_to_real] at hbc ⊢
  linarith

/-- Two-particle perforated configuration domain `Ω_ε² = {(x₁, x₂) : ε ≤ ‖x₁ - x₂‖}`. -/
def hsPerforatedDomain (ε : ℝ) : Set (Vec2 × Vec2) :=
  {p | ε ≤ ‖p.1 - p.2‖}

theorem hsPerforatedDomain_def (ε : ℝ) :
    hsPerforatedDomain ε = {p : Vec2 × Vec2 | ε ≤ ‖p.1 - p.2‖} := by
  rfl

@[simp, grind =]
theorem mem_hsPerforatedDomain_iff (ε : ℝ) (p : Vec2 × Vec2) :
    p ∈ hsPerforatedDomain ε ↔ ε ≤ ‖p.1 - p.2‖ := by
  rfl

/-- Perforated spatial domain `Ω(x₁) = {x₂ : ε ≤ ‖x₁ - x₂‖}` available to the second particle. -/
def hsAvailableDomain (ε : ℝ) (x₁ : Vec2) : Set Vec2 :=
  {x₂ | ε ≤ ‖x₁ - x₂‖}

theorem hsAvailableDomain_def (ε : ℝ) (x₁ : Vec2) :
    hsAvailableDomain ε x₁ = {x₂ : Vec2 | ε ≤ ‖x₁ - x₂‖} := by
  rfl

@[simp, grind =]
theorem mem_hsAvailableDomain_iff (ε : ℝ) (x₁ x₂ : Vec2) :
    x₂ ∈ hsAvailableDomain ε x₁ ↔ ε ≤ ‖x₁ - x₂‖ := by
  rfl

/-- Canonical outward unit normal `n₂` from `hsAvailableDomain ε x₁` on the collision sphere
`‖x₁ - x₂‖ = ε` (pointing into the excluded ball `B_ε(x₁)`). -/
def hsOutwardNormal₂ (x₁ x₂ : Vec2) : Vec2 :=
  (‖x₁ - x₂‖)⁻¹ • (x₁ - x₂)

theorem hsOutwardNormal₂_def (x₁ x₂ : Vec2) :
    hsOutwardNormal₂ x₁ x₂ = (‖x₁ - x₂‖)⁻¹ • (x₁ - x₂) := by
  rfl

@[simp, grind =]
theorem hsOutwardNormal₂_apply (x₁ x₂ : Vec2) :
    hsOutwardNormal₂ x₁ x₂ = (‖x₁ - x₂‖)⁻¹ • (x₁ - x₂) := by
  rfl

/-- Canonical outward unit normal `n₁ = -n₂` for particle `x₁` on the collision sphere
`‖x₁ - x₂‖ = ε`. -/
def hsOutwardNormal₁ (x₁ x₂ : Vec2) : Vec2 :=
  (‖x₁ - x₂‖)⁻¹ • (x₂ - x₁)

theorem hsOutwardNormal₁_def (x₁ x₂ : Vec2) :
    hsOutwardNormal₁ x₁ x₂ = (‖x₁ - x₂‖)⁻¹ • (x₂ - x₁) := by
  rfl

@[simp, grind =]
theorem hsOutwardNormal₁_apply (x₁ x₂ : Vec2) :
    hsOutwardNormal₁ x₁ x₂ = (‖x₁ - x₂‖)⁻¹ • (x₂ - x₁) := by
  rfl

/-- Opposite-normal relation `n₂ = -n₁` on the collision surface. -/
theorem hsOutwardNormal₂_eq_neg_hsOutwardNormal₁ (x₁ x₂ : Vec2) :
    hsOutwardNormal₂ x₁ x₂ = -hsOutwardNormal₁ x₁ x₂ := by
  simp only [hsOutwardNormal₂_apply, hsOutwardNormal₁_apply, ← smul_neg, neg_sub]

/-- In inner coordinates `x₂ = x₁ + ε x̃` with `ε > 0` and `‖x̃‖ = 1`, the outward normal
`hsOutwardNormal₂` from `hsAvailableDomain ε x₁` equals `-x̃`. -/
theorem hsOutwardNormal₂_inner (x₁ xt : Vec2) {ε : ℝ} (hε : 0 < ε) (hxt : ‖xt‖ = 1) :
    hsOutwardNormal₂ x₁ (x₁ + ε • xt) = -xt := by
  rw [hsOutwardNormal₂_apply, show x₁ - (x₁ + ε • xt) = -(ε • xt) by abel,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε, hxt, mul_one,
    smul_neg, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

/-- In inner coordinates `x₂ = x₁ + ε x̃` with `ε > 0` and `‖x̃‖ = 1`, `hsOutwardNormal₁`
equals `+x̃`. -/
theorem hsOutwardNormal₁_inner (x₁ xt : Vec2) {ε : ℝ} (hε : 0 < ε) (hxt : ‖xt‖ = 1) :
    hsOutwardNormal₁ x₁ (x₁ + ε • xt) = xt := by
  have h2 := hsOutwardNormal₂_inner x₁ xt hε hxt
  rw [hsOutwardNormal₂_eq_neg_hsOutwardNormal₁] at h2
  exact neg_inj.mp h2

/-- Simultaneous sign reversal of both normals preserves `SatisfiesCollisionNoFlux`. -/
theorem satisfiesCollisionNoFlux_neg_iff (DT v₀ : ℝ) (g₁ g₂ : Vec2) (F₂ : ℝ)
    (θ₁ θ₂ : AngleCircle) (n₁ n₂ : Vec2) :
    SatisfiesCollisionNoFlux DT v₀ g₁ g₂ F₂ θ₁ θ₂ (-n₁) (-n₂) ↔
      SatisfiesCollisionNoFlux DT v₀ g₁ g₂ F₂ θ₁ θ₂ n₁ n₂ := by
  simp only [satisfiesCollisionNoFlux_iff, inner_neg_right]
  constructor <;> intro h <;> linarith

/-! ### Inner coordinates, rescaled inner PDE, contact BC, and outer matching -/

/-- Relative orientation difference vector `ê(θ₁, θ̃) = e(θ₁) - e(θ₁ + θ̃)`. -/
def relOrientationVec (θ₁ θt : AngleCircle) : Vec2 :=
  orientationVec θ₁ - orientationVec (θ₁ + θt)

theorem relOrientationVec_def (θ₁ θt : AngleCircle) :
    relOrientationVec θ₁ θt = orientationVec θ₁ - orientationVec (θ₁ + θt) := by
  rfl

@[simp, grind =]
theorem relOrientationVec_apply (θ₁ θt : AngleCircle) :
    relOrientationVec θ₁ θt = orientationVec θ₁ - orientationVec (θ₁ + θt) := by
  rfl

private def innerCoordCLM (ε : ℝ) :
    ((Vec2 × ℝ) × (Vec2 × ℝ)) →L[ℝ] ((Vec2 × ℝ) × (Vec2 × ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ((w.1.1, w.1.2), (ε⁻¹ • (w.2.1 - w.1.1), w.2.2 - w.1.2))
      map_add' := fun a b ↦ by
        ext <;> simp [smul_add, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      map_smul' := fun c a ↦ by ext <;> simp [smul_sub, smul_comm c ε⁻¹]; ring }

@[simp]
private lemma innerCoordCLM_apply (ε : ℝ) (w : (Vec2 × ℝ) × (Vec2 × ℝ)) :
    innerCoordCLM ε w = ((w.1.1, w.1.2), (ε⁻¹ • (w.2.1 - w.1.1), w.2.2 - w.1.2)) := rfl

private lemma innerCoord_base_left (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ)
    {x₁ xt : Vec2} {θ₁ θt : ℝ}
    (hFt : DifferentiableAt ℝ (Function.uncurry Ftilde) ((x₁, θ₁), (xt, θt))) (v : Vec2) :
    fderiv ℝ (fun xt₁ ↦ Ftilde (xt₁, θ₁) (xt, θt)) x₁ v =
      fderiv ℝ (Function.uncurry Ftilde) ((x₁, θ₁), (xt, θt)) ((v, 0), (0, 0)) := by
  have hq : HasFDerivAt (fun xt₁ : Vec2 ↦ ((xt₁, θ₁), (xt, θt)))
      (((ContinuousLinearMap.id ℝ Vec2).prod 0).prod 0) x₁ :=
    ((hasFDerivAt_id x₁).prodMk (hasFDerivAt_const θ₁ x₁)).prodMk (hasFDerivAt_const _ x₁)
  rw [show (fun xt₁ : Vec2 ↦ Ftilde (xt₁, θ₁) (xt, θt)) =
      Function.uncurry Ftilde ∘ fun xt₁ ↦ ((xt₁, θ₁), (xt, θt)) from rfl,
    (hFt.hasFDerivAt.comp x₁ hq).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  congr 1

private lemma innerCoord_base_right (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ)
    {x₁ xt : Vec2} {θ₁ θt : ℝ}
    (hFt : DifferentiableAt ℝ (Function.uncurry Ftilde) ((x₁, θ₁), (xt, θt))) (v : Vec2) :
    fderiv ℝ (fun y ↦ Ftilde (x₁, θ₁) (y, θt)) xt v =
      fderiv ℝ (Function.uncurry Ftilde) ((x₁, θ₁), (xt, θt)) ((0, 0), (v, 0)) := by
  have hq : HasFDerivAt (fun y : Vec2 ↦ ((x₁, θ₁), (y, θt)))
      ((0 : Vec2 →L[ℝ] Vec2 × ℝ).prod ((ContinuousLinearMap.id ℝ Vec2).prod 0)) xt :=
    (hasFDerivAt_const _ xt).prodMk ((hasFDerivAt_id xt).prodMk (hasFDerivAt_const θt xt))
  rw [show (fun y : Vec2 ↦ Ftilde (x₁, θ₁) (y, θt)) =
      Function.uncurry Ftilde ∘ fun y ↦ ((x₁, θ₁), (y, θt)) from rfl,
    (hFt.hasFDerivAt.comp xt hq).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  congr 1

private lemma innerCoord_partial_x₁ (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ) (ε : ℝ)
    {x₁ x₂ : Vec2} {θ₁ θ₂ : ℝ}
    (hFt : DifferentiableAt ℝ (Function.uncurry Ftilde)
      ((x₁, θ₁), (ε⁻¹ • (x₂ - x₁), θ₂ - θ₁))) (v : Vec2) :
    fderiv ℝ (fun y₁ ↦ Ftilde (y₁, θ₁) (ε⁻¹ • (x₂ - y₁), θ₂ - θ₁)) x₁ v =
      fderiv ℝ (Function.uncurry Ftilde)
        ((x₁, θ₁), (ε⁻¹ • (x₂ - x₁), θ₂ - θ₁)) ((v, 0), ((-ε⁻¹ : ℝ) • v, 0)) := by
  have hq : HasFDerivAt (fun y₁ : Vec2 ↦ ((y₁, θ₁), (x₂, θ₂)))
      (((ContinuousLinearMap.id ℝ Vec2).prod 0).prod 0) x₁ :=
    ((hasFDerivAt_id x₁).prodMk (hasFDerivAt_const θ₁ x₁)).prodMk (hasFDerivAt_const _ x₁)
  rw [show (fun y₁ : Vec2 ↦ Ftilde (y₁, θ₁) (ε⁻¹ • (x₂ - y₁), θ₂ - θ₁)) =
      (Function.uncurry Ftilde ∘ innerCoordCLM ε) ∘ fun y₁ ↦ ((y₁, θ₁), (x₂, θ₂)) from rfl,
    ((hFt.hasFDerivAt.comp ((x₁, θ₁), (x₂, θ₂))
      (innerCoordCLM ε).hasFDerivAt).comp x₁ hq).fderiv]
  simp [zero_sub, smul_neg, neg_smul]

private lemma innerCoord_partial_x₂ (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ) (ε : ℝ)
    {x₁ x₂ : Vec2} {θ₁ θ₂ : ℝ}
    (hFt : DifferentiableAt ℝ (Function.uncurry Ftilde)
      ((x₁, θ₁), (ε⁻¹ • (x₂ - x₁), θ₂ - θ₁))) (v : Vec2) :
    fderiv ℝ (fun y₂ ↦ Ftilde (x₁, θ₁) (ε⁻¹ • (y₂ - x₁), θ₂ - θ₁)) x₂ v =
      fderiv ℝ (Function.uncurry Ftilde)
        ((x₁, θ₁), (ε⁻¹ • (x₂ - x₁), θ₂ - θ₁)) ((0, 0), (ε⁻¹ • v, 0)) := by
  have hq : HasFDerivAt (fun y₂ : Vec2 ↦ ((x₁, θ₁), (y₂, θ₂)))
      ((0 : Vec2 →L[ℝ] Vec2 × ℝ).prod ((ContinuousLinearMap.id ℝ Vec2).prod 0)) x₂ :=
    (hasFDerivAt_const _ x₂).prodMk ((hasFDerivAt_id x₂).prodMk (hasFDerivAt_const θ₂ x₂))
  rw [show (fun y₂ : Vec2 ↦ Ftilde (x₁, θ₁) (ε⁻¹ • (y₂ - x₁), θ₂ - θ₁)) =
      (Function.uncurry Ftilde ∘ innerCoordCLM ε) ∘ fun y₂ ↦ ((x₁, θ₁), (y₂, θ₂)) from rfl,
    ((hFt.hasFDerivAt.comp ((x₁, θ₁), (x₂, θ₂))
      (innerCoordCLM ε).hasFDerivAt).comp x₂ hq).fderiv]
  simp

/-- Chain rule along inner-coordinate pullback
`F₂(x₁, θ₁, x₂, θ₂) = F̃(x₁, θ₁, (x₂ - x₁)/ε, θ₂ - θ₁)`:
coordinate partial derivatives `∂_{x₁,i} F₂ + ∂_{x₂,i} F₂ = ∂_{x̃₁,i} F̃`. -/
theorem innerCoord_sum_spatialGrad_eq
    (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ) {ε : ℝ} (_hε : ε ≠ 0)
    (x₁ x₂ : Vec2) (θ₁ θ₂ : ℝ)
    (hFt : DifferentiableAt ℝ (Function.uncurry Ftilde)
      ((x₁, θ₁), (ε⁻¹ • (x₂ - x₁), θ₂ - θ₁))) (i : Fin 2) :
    let e_i : Vec2 := EuclideanSpace.single i 1
    let F₂ : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ := fun p₁ p₂ ↦
      Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2)
    fderiv ℝ (fun y₁ ↦ F₂ (y₁, θ₁) (x₂, θ₂)) x₁ e_i +
        fderiv ℝ (fun y₂ ↦ F₂ (x₁, θ₁) (y₂, θ₂)) x₂ e_i =
      fderiv ℝ (fun xt₁ ↦ Ftilde (xt₁, θ₁) (ε⁻¹ • (x₂ - x₁), θ₂ - θ₁)) x₁ e_i := by
  intro e_i F₂
  rw [show (fun y₁ ↦ F₂ (y₁, θ₁) (x₂, θ₂)) =
        fun y₁ ↦ Ftilde (y₁, θ₁) (ε⁻¹ • (x₂ - y₁), θ₂ - θ₁) from rfl,
    show (fun y₂ ↦ F₂ (x₁, θ₁) (y₂, θ₂)) =
        fun y₂ ↦ Ftilde (x₁, θ₁) (ε⁻¹ • (y₂ - x₁), θ₂ - θ₁) from rfl,
    innerCoord_partial_x₁ Ftilde ε hFt e_i, innerCoord_partial_x₂ Ftilde ε hFt e_i,
    innerCoord_base_left Ftilde hFt e_i, ← map_add]
  congr 1; ext <;> simp

private lemma innerCoord_second_deriv_coord
    (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ) {ε : ℝ}
    (hFt : ContDiff ℝ 2 (Function.uncurry Ftilde))
    (x₁ x₂ : Vec2) (θ₁ θ₂ : ℝ) (v₁ v₂ : (Vec2 × ℝ) × (Vec2 × ℝ)) :
    let q : (Vec2 × ℝ) × (Vec2 × ℝ) := ((x₁, θ₁), (x₂, θ₂))
    fderiv ℝ (fderiv ℝ (Function.uncurry fun p₁ p₂ : Vec2 × ℝ ↦
        Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2))) q v₁ v₂ =
      fderiv ℝ (fderiv ℝ (Function.uncurry Ftilde)) (innerCoordCLM ε q)
        (innerCoordCLM ε v₁) (innerCoordCLM ε v₂) := by
  intro q; let Lg := innerCoordCLM ε
  have hfderiv : fderiv ℝ (Function.uncurry Ftilde ∘ Lg) =
      fun w ↦ (fderiv ℝ (Function.uncurry Ftilde) (Lg w)).comp Lg := funext fun w ↦
    ((hFt.differentiable two_ne_zero (Lg w)).hasFDerivAt.comp w Lg.hasFDerivAt).fderiv
  have hdf : HasFDerivAt (fderiv ℝ (Function.uncurry Ftilde))
      (fderiv ℝ (fderiv ℝ (Function.uncurry Ftilde)) (Lg q)) (Lg q) :=
    ((hFt.fderiv_right (by norm_num)).differentiable one_ne_zero (Lg q)).hasFDerivAt
  have hd2 := ((ContinuousLinearMap.compL ℝ ((Vec2 × ℝ) × (Vec2 × ℝ))
    ((Vec2 × ℝ) × (Vec2 × ℝ)) ℝ).flip Lg).hasFDerivAt.comp q (hdf.comp q Lg.hasFDerivAt)
  rw [show Function.uncurry (fun p₁ p₂ : Vec2 × ℝ ↦
      Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2)) = Function.uncurry Ftilde ∘ Lg from rfl,
    hfderiv]
  change fderiv ℝ (⇑((ContinuousLinearMap.compL ℝ ((Vec2 × ℝ) × (Vec2 × ℝ))
      ((Vec2 × ℝ) × (Vec2 × ℝ)) ℝ).flip Lg) ∘ fderiv ℝ (Function.uncurry Ftilde) ∘ Lg)
      q v₁ v₂ = _
  rw [hd2.fderiv]; rfl

/-- Exact two-particle rescaled inner Fokker–Planck transformation: for any `C²` function
`F̃ : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ` and `F₂(x₁, θ₁, x₂, θ₂) = F̃(x₁, θ₁, (x₂ - x₁)/ε, θ₂ - θ₁)`
with `ε ≠ 0`, `ε²` times the two-particle spatial+angular Fokker–Planck RHS at `(x₁, θ₁, x₂, θ₂)`
equals the exact inner-coordinate PDE operator evaluated at `((x₁, θ₁), ((x₂ - x₁)/ε, θ₂ - θ₁))`.
-/
theorem innerCoord_fokkerPlanck_eq
    (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ) (DT DR v₀ ε : ℝ) (hε : ε ≠ 0)
    (hFt : ContDiff ℝ 2 (Function.uncurry Ftilde))
    (x₁ x₂ : Vec2) (θ₁ θ₂ : ℝ) :
    let F₂ : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ := fun p₁ p₂ ↦
      Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2)
    let p : (Vec2 × ℝ) × (Vec2 × ℝ) := ((x₁, θ₁), (ε⁻¹ • (x₂ - x₁), θ₂ - θ₁))
    let F_inner := Function.uncurry Ftilde
    let D := fderiv ℝ F_inner p
    let D2 := fderiv ℝ (fderiv ℝ F_inner) p
    let e : Fin 2 → Vec2 := fun i ↦ EuclideanSpace.single i 1
    let rhs₂ : ℝ :=
      ∑ i : Fin 2,
        (DT * fderiv ℝ (fderiv ℝ (Function.uncurry F₂)) ((x₁, θ₁), (x₂, θ₂))
            ((e i, 0), (0, 0)) ((e i, 0), (0, 0)) +
          DT * fderiv ℝ (fderiv ℝ (Function.uncurry F₂)) ((x₁, θ₁), (x₂, θ₂))
            ((0, 0), (e i, 0)) ((0, 0), (e i, 0)) -
          v₀ * (orientationVec (θ₁ : AngleCircle)).ofLp i *
            fderiv ℝ (Function.uncurry F₂) ((x₁, θ₁), (x₂, θ₂)) ((e i, 0), (0, 0)) -
          v₀ * (orientationVec (θ₂ : AngleCircle)).ofLp i *
            fderiv ℝ (Function.uncurry F₂) ((x₁, θ₁), (x₂, θ₂)) ((0, 0), (e i, 0))) +
      DR * (fderiv ℝ (fderiv ℝ (Function.uncurry F₂)) ((x₁, θ₁), (x₂, θ₂))
          ((0, 1), (0, 0)) ((0, 1), (0, 0)) +
        fderiv ℝ (fderiv ℝ (Function.uncurry F₂)) ((x₁, θ₁), (x₂, θ₂))
          ((0, 0), (0, 1)) ((0, 0), (0, 1)))
    let rhs_inner : ℝ :=
      2 * DT * ∑ i : Fin 2, D2 ((0, 0), (e i, 0)) ((0, 0), (e i, 0)) +
      ε * v₀ * ∑ i : Fin 2,
        (relOrientationVec (θ₁ : AngleCircle) ((θ₂ - θ₁ : ℝ) : AngleCircle)).ofLp i *
          D ((0, 0), (e i, 0)) -
      2 * ε * DT * ∑ i : Fin 2, D2 ((e i, 0), (0, 0)) ((0, 0), (e i, 0)) +
      ε ^ 2 * DT * ∑ i : Fin 2, D2 ((e i, 0), (0, 0)) ((e i, 0), (0, 0)) -
      ε ^ 2 * v₀ * ∑ i : Fin 2,
        (orientationVec (θ₁ : AngleCircle)).ofLp i * D ((e i, 0), (0, 0)) +
      ε ^ 2 * DR * (D2 ((0, 1), (0, 0)) ((0, 1), (0, 0)) -
        2 * D2 ((0, 1), (0, 0)) ((0, 0), (0, 1)) +
        2 * D2 ((0, 0), (0, 1)) ((0, 0), (0, 1)))
    ε ^ 2 * rhs₂ = rhs_inner := by
  intro F₂ p F_inner D D2 e rhs₂ rhs_inner
  let Lg := innerCoordCLM ε
  have hD1 : ∀ w, fderiv ℝ (Function.uncurry F₂) ((x₁, θ₁), (x₂, θ₂)) w = D (Lg w) :=
    fun w ↦ by
      rw [show Function.uncurry F₂ = Function.uncurry Ftilde ∘ Lg from rfl,
        (((hFt.differentiable two_ne_zero p).hasFDerivAt).comp ((x₁, θ₁), (x₂, θ₂))
          Lg.hasFDerivAt).fderiv]; rfl
  have hD2 : ∀ w₁ w₂, fderiv ℝ (fderiv ℝ (Function.uncurry F₂)) ((x₁, θ₁), (x₂, θ₂)) w₁ w₂ =
      D2 (Lg w₁) (Lg w₂) := innerCoord_second_deriv_coord Ftilde hFt x₁ x₂ θ₁ θ₂
  have hsymm : ∀ a b, D2 a b = D2 b a :=
    (hFt.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq
  have hrel : ∀ i : Fin 2,
      (relOrientationVec (θ₁ : AngleCircle) ((θ₂ - θ₁ : ℝ) : AngleCircle)).ofLp i =
        (orientationVec (θ₁ : AngleCircle)).ofLp i -
          (orientationVec (θ₂ : AngleCircle)).ofLp i :=
    fun i ↦ by
      rw [relOrientationVec_apply, show (θ₁ : AngleCircle) + ((θ₂ - θ₁ : ℝ) : AngleCircle) =
        (θ₂ : AngleCircle) from by rw [← QuotientAddGroup.mk_add]; congr 1; ring]; rfl
  have hL_e1 : ∀ i : Fin 2, Lg ((e i, 0), (0, 0)) =
      ((e i, 0), (0, 0)) + (-ε⁻¹ : ℝ) • ((0, 0), (e i, 0)) :=
    fun i ↦ by ext <;> simp [Lg, smul_neg]
  have hL_e2 : ∀ i : Fin 2, Lg ((0, 0), (e i, 0)) = ε⁻¹ • ((0, 0), (e i, 0)) :=
    fun i ↦ by ext <;> simp [Lg]
  have hL_t1 : Lg ((0, 1), (0, 0)) = ((0, 1), (0, 0)) - ((0, 0), (0, 1)) := by ext <;> simp [Lg]
  have hL_t2 : Lg ((0, 0), (0, 1)) = ((0, 0), (0, 1)) := by ext <;> simp [Lg]
  have hspat : ∀ i : Fin 2,
      ε ^ 2 *
        (DT * fderiv ℝ (fderiv ℝ (Function.uncurry F₂)) ((x₁, θ₁), (x₂, θ₂))
            ((e i, 0), (0, 0)) ((e i, 0), (0, 0)) +
          DT * fderiv ℝ (fderiv ℝ (Function.uncurry F₂)) ((x₁, θ₁), (x₂, θ₂))
            ((0, 0), (e i, 0)) ((0, 0), (e i, 0)) -
          v₀ * (orientationVec (θ₁ : AngleCircle)).ofLp i *
            fderiv ℝ (Function.uncurry F₂) ((x₁, θ₁), (x₂, θ₂)) ((e i, 0), (0, 0)) -
          v₀ * (orientationVec (θ₂ : AngleCircle)).ofLp i *
            fderiv ℝ (Function.uncurry F₂) ((x₁, θ₁), (x₂, θ₂)) ((0, 0), (e i, 0))) =
      2 * DT * D2 ((0, 0), (e i, 0)) ((0, 0), (e i, 0)) +
      ε * v₀ * (relOrientationVec (θ₁ : AngleCircle) ((θ₂ - θ₁ : ℝ) : AngleCircle)).ofLp i *
        D ((0, 0), (e i, 0)) -
      2 * ε * DT * D2 ((e i, 0), (0, 0)) ((0, 0), (e i, 0)) +
      ε ^ 2 * DT * D2 ((e i, 0), (0, 0)) ((e i, 0), (0, 0)) -
      ε ^ 2 * v₀ * (orientationVec (θ₁ : AngleCircle)).ofLp i * D ((e i, 0), (0, 0)) := fun i ↦ by
    rw [hD2, hD2, hD1, hD1, hL_e1 i, hL_e2 i, hrel i]
    simp only [D.map_add, D.map_smul, D2.map_add, D2.map_smul, add_apply, smul_apply,
      map_add, map_smul, smul_eq_mul, hsymm ((0, 0), (e i, 0)) ((e i, 0), (0, 0))]
    field_simp [hε]; ring
  have hang : fderiv ℝ (fderiv ℝ (Function.uncurry F₂)) ((x₁, θ₁), (x₂, θ₂))
        ((0, 1), (0, 0)) ((0, 1), (0, 0)) +
      fderiv ℝ (fderiv ℝ (Function.uncurry F₂)) ((x₁, θ₁), (x₂, θ₂))
        ((0, 0), (0, 1)) ((0, 0), (0, 1)) =
      D2 ((0, 1), (0, 0)) ((0, 1), (0, 0)) - 2 * D2 ((0, 1), (0, 0)) ((0, 0), (0, 1)) +
        2 * D2 ((0, 0), (0, 1)) ((0, 0), (0, 1)) := by
    rw [hD2, hD2, hL_t1, hL_t2, D2.map_sub]
    simp only [sub_apply, map_sub, hsymm ((0, 0), (0, 1)) ((0, 1), (0, 0))]; ring
  dsimp only [rhs₂, rhs_inner]; rw [mul_add, Finset.mul_sum, hang]
  simp_rw [hspat, Fin.sum_univ_two]; ring

/-- Inner-coordinate equivalence of the hard-sphere collision boundary condition:
for `x₂ = x₁ + ε x̃` (`ε ≠ 0`), `n₁ = -x̃`, `n₂ = x̃`, `F₂(x₁, θ₁, x₂, θ₂) = F̃(x₁, θ₁, x̃, θ̃)`,
the no-flux boundary condition holds if and only if
`2 D_T ⟨x̃, ∇_{x̃} F̃⟩ = ε ⟨x̃, D_T ∇_{x̃₁} F̃ - v₀ F̃ ê(θ₁, θ̃)⟩`. -/
theorem innerCoord_collisionNoFlux_iff
    (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ) (DT v₀ ε : ℝ) (hε : ε ≠ 0)
    (x₁ xt : Vec2) (θ₁ θt : ℝ)
    (hFt : DifferentiableAt ℝ (Function.uncurry Ftilde) ((x₁, θ₁), (xt, θt))) :
    let x₂ := x₁ + ε • xt
    let θ₂ := θ₁ + θt
    let F₂ : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ := fun p₁ p₂ ↦
      Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2)
    let g₁ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y₁ ↦ F₂ (y₁, θ₁) (x₂, θ₂)) x₁ (EuclideanSpace.single i 1)
    let g₂ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y₂ ↦ F₂ (x₁, θ₁) (y₂, θ₂)) x₂ (EuclideanSpace.single i 1)
    let grad₁ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun xt₁ ↦ Ftilde (xt₁, θ₁) (xt, θt)) x₁ (EuclideanSpace.single i 1)
    let grad_in : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y ↦ Ftilde (x₁, θ₁) (y, θt)) xt (EuclideanSpace.single i 1)
    let Fval := Ftilde (x₁, θ₁) (xt, θt)
    SatisfiesCollisionNoFlux DT v₀ g₁ g₂ Fval (θ₁ : AngleCircle) (θ₂ : AngleCircle) (-xt) xt ↔
      2 * DT * ⟪xt, grad_in⟫ =
        ε * ⟪xt, DT • grad₁ - (v₀ * Fval) •
          relOrientationVec (θ₁ : AngleCircle) (θt : AngleCircle)⟫ := by
  intro x₂ θ₂ F₂ g₁ g₂ grad₁ grad_in Fval
  have hx_diff : ε⁻¹ • (x₂ - x₁) = xt := by
    simp only [x₂, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε, one_smul]
  have hθ_diff : θ₂ - θ₁ = θt := by simp only [θ₂]; ring
  have hFt' : DifferentiableAt ℝ (Function.uncurry Ftilde)
      ((x₁, θ₁), (ε⁻¹ • (x₂ - x₁), θ₂ - θ₁)) := by rwa [hx_diff, hθ_diff]
  have hg₁_vec : g₁ = grad₁ - ε⁻¹ • grad_in := by
    ext i
    change fderiv ℝ (fun y₁ ↦ Ftilde (y₁, θ₁) (ε⁻¹ • (x₂ - y₁), θ₂ - θ₁)) x₁
        (EuclideanSpace.single i 1) = grad₁.ofLp i - ε⁻¹ * grad_in.ofLp i
    rw [innerCoord_partial_x₁ Ftilde ε hFt' (EuclideanSpace.single i 1), hx_diff, hθ_diff,
      show grad₁.ofLp i = _ from innerCoord_base_left Ftilde hFt _,
      show grad_in.ofLp i = _ from innerCoord_base_right Ftilde hFt _,
      show ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ)),
          ((-ε⁻¹ : ℝ) • EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) =
        ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ)), ((0 : Vec2), (0 : ℝ))) +
          (-ε⁻¹ : ℝ) • (((0 : Vec2), (0 : ℝ)), (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))
        from by ext <;> simp, map_add, map_smul, smul_eq_mul]; ring
  have hg₂_vec : g₂ = ε⁻¹ • grad_in := by
    ext i
    change fderiv ℝ (fun y₂ ↦ Ftilde (x₁, θ₁) (ε⁻¹ • (y₂ - x₁), θ₂ - θ₁)) x₂
        (EuclideanSpace.single i 1) = ε⁻¹ * grad_in.ofLp i
    rw [innerCoord_partial_x₂ Ftilde ε hFt' (EuclideanSpace.single i 1), hx_diff, hθ_diff,
      show grad_in.ofLp i = _ from innerCoord_base_right Ftilde hFt _,
      show (((0 : Vec2), (0 : ℝ)), (ε⁻¹ • EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) =
        ε⁻¹ • (((0 : Vec2), (0 : ℝ)), (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))
        from by ext <;> simp, map_smul, smul_eq_mul]
  have hθ_sum : (θ₂ : AngleCircle) = (θ₁ : AngleCircle) + (θt : AngleCircle) := by
    simp only [θ₂, QuotientAddGroup.mk_add]
  have he1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε
  have h1 : ⟪DT • (grad₁ - ε⁻¹ • grad_in) - (v₀ * Fval) • orientationVec (θ₁ : AngleCircle),
        -xt⟫ +
      ⟪DT • (ε⁻¹ • grad_in) -
        (v₀ * Fval) • orientationVec ((θ₁ : AngleCircle) + (θt : AngleCircle)), xt⟫ =
      -(DT * ⟪grad₁, xt⟫ - 2 * (DT * ε⁻¹) * ⟪grad_in, xt⟫ -
        v₀ * Fval * (⟪orientationVec (θ₁ : AngleCircle), xt⟫ -
          ⟪orientationVec ((θ₁ : AngleCircle) + (θt : AngleCircle)), xt⟫)) := by
    simp only [inner_neg_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring
  have h2 : ε * ⟪xt, DT • grad₁ - (v₀ * Fval) •
        (orientationVec (θ₁ : AngleCircle) -
          orientationVec ((θ₁ : AngleCircle) + (θt : AngleCircle)))⟫ =
      ε * (DT * ⟪grad₁, xt⟫ - v₀ * Fval * (⟪orientationVec (θ₁ : AngleCircle), xt⟫ -
        ⟪orientationVec ((θ₁ : AngleCircle) + (θt : AngleCircle)), xt⟫)) := by
    simp only [inner_sub_right, inner_smul_right, real_inner_comm xt _]
  rw [satisfiesCollisionNoFlux_iff, hg₁_vec, hg₂_vec, hθ_sum, relOrientationVec_apply, h1, h2]
  constructor <;> intro h
  · have hmul := congrArg (ε * ·) h
    rw [mul_zero] at hmul
    calc 2 * DT * ⟪xt, grad_in⟫
        = 2 * DT * (ε * ε⁻¹) * ⟪grad_in, xt⟫ := by rw [real_inner_comm xt grad_in, he1]; ring
      _ = _ := by linarith
  · have hmul := congrArg (ε⁻¹ * ·) h
    rw [← mul_assoc ε⁻¹ ε, inv_mul_cancel₀ hε, one_mul, real_inner_comm grad_in xt] at hmul
    linarith

/-- Collision no-flux boundary condition expressed directly in terms of the canonical outward unit
normals `hsOutwardNormal₁` (`+x̃`) and `hsOutwardNormal₂` (`-x̃`) on `‖x₁ - x₂‖ = ε`:
for `x₂ = x₁ + ε x̃` with `ε > 0` and `‖x̃‖ = 1`,
`SatisfiesCollisionNoFlux DT v₀ g₁ g₂ Fval θ₁ (θ₁ + θ̃) (hsOutwardNormal₁ x₁ x₂)`
`(hsOutwardNormal₂ x₁ x₂)` holds if and only if
`2 D_T ⟨x̃, ∇_{x̃} F̃⟩ = ε ⟨x̃, D_T ∇_{x̃₁} F̃ - v₀ F̃ ê(θ₁, θ̃)⟩`. -/
theorem innerCoord_collisionNoFlux_physical_iff
    (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ) (DT v₀ ε : ℝ) (hε : 0 < ε)
    (x₁ xt : Vec2) (hxt : ‖xt‖ = 1) (θ₁ θt : ℝ)
    (hFt : DifferentiableAt ℝ (Function.uncurry Ftilde) ((x₁, θ₁), (xt, θt))) :
    let x₂ := x₁ + ε • xt
    let θ₂ := θ₁ + θt
    let F₂ := fun p₁ p₂ : Vec2 × ℝ ↦ Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2)
    let g₁ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y₁ ↦ F₂ (y₁, θ₁) (x₂, θ₂)) x₁ (EuclideanSpace.single i 1)
    let g₂ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y₂ ↦ F₂ (x₁, θ₁) (y₂, θ₂)) x₂ (EuclideanSpace.single i 1)
    let grad₁ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun xt₁ ↦ Ftilde (xt₁, θ₁) (xt, θt)) x₁ (EuclideanSpace.single i 1)
    let grad_in : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y ↦ Ftilde (x₁, θ₁) (y, θt)) xt (EuclideanSpace.single i 1)
    let Fval := Ftilde (x₁, θ₁) (xt, θt)
    SatisfiesCollisionNoFlux DT v₀ g₁ g₂ Fval (θ₁ : AngleCircle) (θ₂ : AngleCircle)
        (hsOutwardNormal₁ x₁ x₂) (hsOutwardNormal₂ x₁ x₂) ↔
      2 * DT * ⟪xt, grad_in⟫ =
        ε * ⟪xt, DT • grad₁ - (v₀ * Fval) •
          relOrientationVec (θ₁ : AngleCircle) (θt : AngleCircle)⟫ := by
  intro x₂ θ₂ F₂ g₁ g₂ grad₁ grad_in Fval
  rw [hsOutwardNormal₁_inner x₁ xt hε hxt, hsOutwardNormal₂_inner x₁ xt hε hxt,
    ← satisfiesCollisionNoFlux_neg_iff, neg_neg]
  exact innerCoord_collisionNoFlux_iff Ftilde DT v₀ ε hε.ne' x₁ xt θ₁ θt hFt

/-- Exact equivalence between the physical-normal collision no-flux condition (using
`hsOutwardNormal₁ = +x̃`, `hsOutwardNormal₂ = -x̃`) and the sign-reversed convention `(-x̃, x̃)`. -/
theorem innerCoord_collisionNoFlux_physical_iff_existing
    (Ftilde : (Vec2 × ℝ) → (Vec2 × ℝ) → ℝ) (DT v₀ ε : ℝ) (hε : 0 < ε)
    (x₁ xt : Vec2) (hxt : ‖xt‖ = 1) (θ₁ θt : ℝ)
    (_hFt : DifferentiableAt ℝ (Function.uncurry Ftilde) ((x₁, θ₁), (xt, θt))) :
    let x₂ := x₁ + ε • xt
    let θ₂ := θ₁ + θt
    let F₂ := fun p₁ p₂ : Vec2 × ℝ ↦ Ftilde p₁ (ε⁻¹ • (p₂.1 - p₁.1), p₂.2 - p₁.2)
    let g₁ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y₁ ↦ F₂ (y₁, θ₁) (x₂, θ₂)) x₁ (EuclideanSpace.single i 1)
    let g₂ : Vec2 := WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun y₂ ↦ F₂ (x₁, θ₁) (y₂, θ₂)) x₂ (EuclideanSpace.single i 1)
    let Fval := Ftilde (x₁, θ₁) (xt, θt)
    SatisfiesCollisionNoFlux DT v₀ g₁ g₂ Fval (θ₁ : AngleCircle) (θ₂ : AngleCircle)
        (hsOutwardNormal₁ x₁ x₂) (hsOutwardNormal₂ x₁ x₂) ↔
      SatisfiesCollisionNoFlux DT v₀ g₁ g₂ Fval (θ₁ : AngleCircle) (θ₂ : AngleCircle) (-xt) xt := by
  intro x₂ θ₂ F₂ g₁ g₂ Fval
  rw [hsOutwardNormal₁_inner x₁ xt hε hxt, hsOutwardNormal₂_inner x₁ xt hε hxt,
    ← satisfiesCollisionNoFlux_neg_iff, neg_neg]

/-- Outer first-order Taylor matching: for `IsSmoothPhase 1 f`, as `ε → 0`,
`ε ↦ f(x₁, θ₁) * f(x₁ + ε x̃, θ₁ + θ̃)` has derivative
`f(x₁, θ₁) * ⟪x̃, phaseGradX f (x₁, θ₁ + θ̃)⟫` at `ε = 0`. -/
theorem outerMatching_hasDerivAt {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (x₁ : SpatialTorus) (θ₁ θt : AngleCircle) (xt : Vec2) :
    HasDerivAt (fun ε : ℝ ↦
        f (x₁, θ₁) * f (x₁ + (fun i ↦ ((ε * xt.ofLp i : ℝ) : UnitAddCircle)), θ₁ + θt))
      (f (x₁, θ₁) * ⟪xt, phaseGradX f (x₁, θ₁ + θt)⟫) 0 := by
  obtain ⟨y₁, rfl⟩ := surjective_coe x₁
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (θ₁ + θt)
  rw [← hs]
  have hslice : ContDiff ℝ 1 (torusLift fun z ↦ f (z, (s : AngleCircle))) :=
    (isSmoothSpatial_iff 1 _).1 (hf.spatialSlice (s : AngleCircle))
  have hline : HasDerivAt (fun ε : ℝ ↦ fun i : Fin 2 ↦ y₁ i + ε * xt.ofLp i)
      (fun i : Fin 2 ↦ xt.ofLp i) 0 :=
    hasDerivAt_pi.2 fun i ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (xt.ofLp i)).const_add (y₁ i)
  have hfd : HasFDerivAt (torusLift fun z ↦ f (z, (s : AngleCircle)))
      (fderiv ℝ (torusLift fun z ↦ f (z, (s : AngleCircle))) y₁)
      (fun i : Fin 2 ↦ y₁ i + (0 : ℝ) * xt.ofLp i) := by
    simpa using (hslice.differentiable one_ne_zero y₁).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 hline
  have hderiv_eq :
      fderiv ℝ (torusLift fun z ↦ f (z, (s : AngleCircle))) y₁ (fun i ↦ xt.ofLp i) =
        ⟪xt, phaseGradX f ((fun j ↦ (y₁ j : UnitAddCircle)), (s : AngleCircle))⟫ := by
    rw [show (fun i : Fin 2 ↦ xt.ofLp i) = ∑ i : Fin 2, xt.ofLp i • Pi.single i (1 : ℝ) from by
        ext j; simp [Pi.single_apply], map_sum]
    simp_rw [map_smul, smul_eq_mul,
      ← torusPartDeriv_coe_eq_fderiv (hslice.differentiable one_ne_zero y₁)]
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_two, phaseGradX_apply_coord, RCLike.inner_apply, mul_comm]
  have heq_prod : (fun ε : ℝ ↦ f ((fun j ↦ (y₁ j : UnitAddCircle)), θ₁) *
      f ((fun j ↦ (y₁ j : UnitAddCircle)) + (fun i ↦ ((ε * xt.ofLp i : ℝ) : UnitAddCircle)),
        (s : AngleCircle))) =
      fun ε : ℝ ↦ f ((fun j ↦ (y₁ j : UnitAddCircle)), θ₁) *
        ((torusLift fun z ↦ f (z, (s : AngleCircle)))
          (fun i : Fin 2 ↦ y₁ i + ε * xt.ofLp i)) := funext fun ε ↦ by
    simp only [torusLift_apply]
    refine congrArg (fun z ↦ f ((fun j ↦ (y₁ j : UnitAddCircle)), θ₁) * f (z, (s : AngleCircle)))
      (funext fun i ↦ (QuotientAddGroup.mk_add _ (y₁ i) (ε * xt.ofLp i)).symm)
  rw [heq_prod]
  exact (hcomp.const_mul (f ((fun j ↦ (y₁ j : UnitAddCircle)), θ₁))).congr_deriv
    (by rw [hderiv_eq])

/-- First-order outer matched expansion
`F_out(x₁, θ₁, x₂, θ₂) = f(x₁, θ₁) f(x₂, θ₂) + ε F_out^{(1)}(x₁, θ₁, x₂, θ₂)`. -/
def hsOuterExpansion (f : PhaseTorus → ℝ)
    (Fout₁ : SpatialTorus → AngleCircle → SpatialTorus → AngleCircle → ℝ)
    (ε : ℝ) (x₁ : SpatialTorus) (θ₁ : AngleCircle)
    (x₂ : SpatialTorus) (θ₂ : AngleCircle) : ℝ :=
  f (x₁, θ₁) * f (x₂, θ₂) + ε * Fout₁ x₁ θ₁ x₂ θ₂

theorem hsOuterExpansion_def (f : PhaseTorus → ℝ)
    (Fout₁ : SpatialTorus → AngleCircle → SpatialTorus → AngleCircle → ℝ) :
    hsOuterExpansion f Fout₁ = fun ε x₁ θ₁ x₂ θ₂ ↦
      f (x₁, θ₁) * f (x₂, θ₂) + ε * Fout₁ x₁ θ₁ x₂ θ₂ := by
  rfl

@[simp, grind =]
theorem hsOuterExpansion_apply (f : PhaseTorus → ℝ)
    (Fout₁ : SpatialTorus → AngleCircle → SpatialTorus → AngleCircle → ℝ)
    (ε : ℝ) (x₁ : SpatialTorus) (θ₁ : AngleCircle)
    (x₂ : SpatialTorus) (θ₂ : AngleCircle) :
    hsOuterExpansion f Fout₁ ε x₁ θ₁ x₂ θ₂ =
      f (x₁, θ₁) * f (x₂, θ₂) + ε * Fout₁ x₁ θ₁ x₂ θ₂ := by
  rfl

/-- Full first-order outer Taylor matching including `F_out^{(1)}`: for `IsSmoothPhase 1 f` and
continuous `F_out^{(1)}` in its second spatial argument, as `ε → 0`,
`ε ↦ hsOuterExpansion f F_out^{(1)} ε x₁ θ₁ (x₁ + ε x̃) (θ₁ + θ̃)` has derivative at `ε = 0`
equal to
`f(x₁, θ₁) * ⟪x̃, phaseGradX f (x₁, θ₁ + θ̃)⟫ + F_out^{(1)}(x₁, θ₁, x₁, θ₁ + θ̃)`. -/
theorem outerMatching_withOrder1_hasDerivAt {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (Fout₁ : SpatialTorus → AngleCircle → SpatialTorus → AngleCircle → ℝ)
    (x₁ : SpatialTorus) (θ₁ θt : AngleCircle) (xt : Vec2)
    (hFout₁ : Continuous fun x₂ : SpatialTorus ↦ Fout₁ x₁ θ₁ x₂ (θ₁ + θt)) :
    HasDerivAt (fun ε : ℝ ↦
        hsOuterExpansion f Fout₁ ε x₁ θ₁
          (x₁ + (fun i ↦ ((ε * xt.ofLp i : ℝ) : UnitAddCircle))) (θ₁ + θt))
      (f (x₁, θ₁) * ⟪xt, phaseGradX f (x₁, θ₁ + θt)⟫ + Fout₁ x₁ θ₁ x₁ (θ₁ + θt)) 0 := by
  have h0 := outerMatching_hasDerivAt hf x₁ θ₁ θt xt
  let g : ℝ → ℝ := fun ε ↦
    Fout₁ x₁ θ₁ (x₁ + (fun i ↦ ((ε * xt.ofLp i : ℝ) : UnitAddCircle))) (θ₁ + θt)
  have hg_cont : Continuous g := by
    refine hFout₁.comp (continuous_const.add (continuous_pi fun i ↦ ?_))
    exact continuous_quotient_mk'.comp (continuous_id.mul continuous_const)
  have hg0 : g 0 = Fout₁ x₁ θ₁ x₁ (θ₁ + θt) := by
    dsimp only [g]
    have hz : (fun i : Fin 2 ↦ (((0 : ℝ) * xt.ofLp i : ℝ) : UnitAddCircle)) = 0 := by
      ext i; simp
    rw [hz, add_zero]
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε * g ε) (Fout₁ x₁ θ₁ x₁ (θ₁ + θt)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto g (𝓝[≠] 0) (𝓝 (Fout₁ x₁ θ₁ x₁ (θ₁ + θt))) :=
      (hg0 ▸ hg_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ (g ε) hε]
  exact (h0.add h1).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ by
    simp [hsOuterExpansion_apply, g])

/-- Vanishing of the `O(ε)` matching residual when `F̃^{(1)}` matches the `O(ε)` outer coefficient
`f(x₁, θ₁) * ⟪x̃, phaseGradX f (x₁, θ₁ + θ̃)⟫ + F_out^{(1)}(x₁, θ₁, x₁, θ₁ + θ̃)`. -/
theorem outerMatching_innerCoeff_vanishes_of_match {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (Fout₁ : SpatialTorus → AngleCircle → SpatialTorus → AngleCircle → ℝ)
    (x₁ : SpatialTorus) (θ₁ θt : AngleCircle) (xt : Vec2)
    (hFout₁ : Continuous fun x₂ : SpatialTorus ↦ Fout₁ x₁ θ₁ x₂ (θ₁ + θt))
    (Ftilde₀ Ftilde₁ : ℝ)
    (_h0 : Ftilde₀ = f (x₁, θ₁) * f (x₁, θ₁ + θt))
    (h1 : Ftilde₁ = f (x₁, θ₁) * ⟪xt, phaseGradX f (x₁, θ₁ + θt)⟫ +
      Fout₁ x₁ θ₁ x₁ (θ₁ + θt)) :
    HasDerivAt (fun ε : ℝ ↦
        hsOuterExpansion f Fout₁ ε x₁ θ₁
          (x₁ + (fun i ↦ ((ε * xt.ofLp i : ℝ) : UnitAddCircle))) (θ₁ + θt) -
        (Ftilde₀ + ε * Ftilde₁))
      0 0 := by
  have hout := outerMatching_withOrder1_hasDerivAt hf Fout₁ x₁ θ₁ θt xt hFout₁
  have hin : HasDerivAt (fun ε : ℝ ↦ Ftilde₀ + ε * Ftilde₁) Ftilde₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const Ftilde₁).const_add Ftilde₀
  have hsub := hout.sub hin
  rw [← h1, sub_self] at hsub
  exact hsub

/-- Algebraic parity cancellation: any function `g : Vec2 → ℝ` that is even (`g (-x) = g x`, such as
a spatially constant `O(ε)` outer correction `F_out^{(1)}(x₁, θ₁, x₁, θ₁ + θ̃)`) has zero
first-moment projection `∫ ψ, g (orientationVec ψ) • orientationVec ψ = 0` on the unit collision
circle. -/
theorem integral_orientationVec_smul_even_eq_zero {g : Vec2 → ℝ} (_hg_cont : Continuous g)
    (hg_even : ∀ x : Vec2, g (-x) = g x) :
    (∫ ψ : AngleCircle, g (orientationVec ψ) • orientationVec ψ) = 0 := by
  let shift : AngleCircle := (Real.pi : ℝ)
  have hshift : ∀ ψ : AngleCircle, orientationVec (ψ + shift) = -orientationVec ψ := by
    intro ψ
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have hadd : (s : AngleCircle) + shift = ((s + Real.pi : ℝ) : AngleCircle) := by
      simp [shift, QuotientAddGroup.mk_add]
    ext i
    rw [hadd]
    fin_cases i
    · simp only [Fin.zero_eta, orientationVec_coe_zero, PiLp.neg_apply]
      exact Real.cos_add_pi s
    · simp only [Fin.mk_one, orientationVec_coe_one, PiLp.neg_apply]
      exact Real.sin_add_pi s
  have h_inv : (∫ ψ : AngleCircle, g (orientationVec ψ) • orientationVec ψ) =
      ∫ ψ : AngleCircle, g (orientationVec (ψ + shift)) • orientationVec (ψ + shift) := by
    simpa [add_comm] using
      (integral_add_left_eq_self (fun ψ : AngleCircle ↦ g (orientationVec ψ) • orientationVec ψ)
        shift).symm
  have h_neg : (∫ ψ : AngleCircle, g (orientationVec (ψ + shift)) • orientationVec (ψ + shift)) =
      -(∫ ψ : AngleCircle, g (orientationVec ψ) • orientationVec ψ) := by
    simp_rw [hshift, hg_even, smul_neg, integral_neg]
  have h_eq : (∫ ψ : AngleCircle, g (orientationVec ψ) • orientationVec ψ) =
      -(∫ ψ : AngleCircle, g (orientationVec ψ) • orientationVec ψ) := h_inv.trans h_neg
  have h2 : (2 : ℝ) • (∫ ψ : AngleCircle, g (orientationVec ψ) • orientationVec ψ) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h_eq
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Leading-order and `O(ε)` exterior harmonic dipole problems -/

/-- Leading-order inner solution `F̃^{(0)}(x̃) = f(x₁, θ₁) f(x₁, θ₁ + θ̃)` (constant in `x̃`). -/
def hsLeadingSol (f : PhaseTorus → ℝ) (x₁ : SpatialTorus) (θ₁ θt : AngleCircle) : Vec2 → ℝ :=
  fun _ ↦ f (x₁, θ₁) * f (x₁, θ₁ + θt)

theorem hsLeadingSol_def (f : PhaseTorus → ℝ) (x₁ : SpatialTorus) (θ₁ θt : AngleCircle) :
    hsLeadingSol f x₁ θ₁ θt = fun _ ↦ f (x₁, θ₁) * f (x₁, θ₁ + θt) := by rfl

@[simp, grind =]
theorem hsLeadingSol_apply (f : PhaseTorus → ℝ) (x₁ : SpatialTorus)
    (θ₁ θt : AngleCircle) (xt : Vec2) :
    hsLeadingSol f x₁ θ₁ θt xt = f (x₁, θ₁) * f (x₁, θ₁ + θt) := by rfl

/-- Leading-order exterior problem: `hsLeadingSol` is harmonic everywhere on `Vec2`, has zero
radial derivative on `‖x̃‖ = 1`, and tends to `f(x₁, θ₁) f(x₁, θ₁ + θ̃)` along
`Filter.cobounded Vec2`. -/
theorem hsLeadingSol_exterior_problem (f : PhaseTorus → ℝ) (x₁ : SpatialTorus)
    (θ₁ θt : AngleCircle) :
    (∀ xt : Vec2, HarmonicAt (hsLeadingSol f x₁ θ₁ θt) xt) ∧
      (∀ xt : Vec2, ‖xt‖ = 1 → fderiv ℝ (hsLeadingSol f x₁ θ₁ θt) xt xt = 0) ∧
      Tendsto (hsLeadingSol f x₁ θ₁ θt) (Bornology.cobounded Vec2)
        (𝓝 (f (x₁, θ₁) * f (x₁, θ₁ + θt))) := by
  refine ⟨fun xt ↦ ?_, fun xt _ ↦ ?_, ?_⟩
  · rw [hsLeadingSol_def]; exact harmonicAt_const _
  · rw [hsLeadingSol_def]
    simp only [show (fun _ : Vec2 ↦ f (x₁, θ₁) * f (x₁, θ₁ + θt)) =
      Function.const Vec2 _ from rfl, fderiv_const]; simp
  · rw [hsLeadingSol_def]; exact tendsto_const_nhds

/-- Hard-sphere `O(ε)` inner Neumann vector
`A(x₁, θ₁, θ̃) = (1 / (2 D_T)) (D_T ∇_{x₁}(f f⁺) - v₀ f f⁺ ê(θ₁, θ̃))`. -/
def hsVectorA (DT v₀ : ℝ) (f : PhaseTorus → ℝ) (x₁ : SpatialTorus)
    (θ₁ θt : AngleCircle) : Vec2 :=
  (1 / (2 * DT)) • (DT • spatialGrad (fun y ↦ f (y, θ₁) * f (y, θ₁ + θt)) x₁ -
    (v₀ * f (x₁, θ₁) * f (x₁, θ₁ + θt)) • relOrientationVec θ₁ θt)

theorem hsVectorA_def (DT v₀ : ℝ) (f : PhaseTorus → ℝ) (x₁ : SpatialTorus)
    (θ₁ θt : AngleCircle) :
    hsVectorA DT v₀ f x₁ θ₁ θt =
      (1 / (2 * DT)) • (DT • spatialGrad (fun y ↦ f (y, θ₁) * f (y, θ₁ + θt)) x₁ -
        (v₀ * f (x₁, θ₁) * f (x₁, θ₁ + θt)) • relOrientationVec θ₁ θt) := by rfl

/-- Hard-sphere `O(ε)` far-field dipole vector `B(x₁, θ₁, θ̃) = f(x₁, θ₁) ∇_{x₁} f(x₁, θ₁ + θ̃)`. -/
def hsVectorB (f : PhaseTorus → ℝ) (x₁ : SpatialTorus) (θ₁ θt : AngleCircle) : Vec2 :=
  f (x₁, θ₁) • phaseGradX f (x₁, θ₁ + θt)

theorem hsVectorB_def (f : PhaseTorus → ℝ) (x₁ : SpatialTorus) (θ₁ θt : AngleCircle) :
    hsVectorB f x₁ θ₁ θt = f (x₁, θ₁) • phaseGradX f (x₁, θ₁ + θt) := by rfl

/-- Exact `O(ε)` exterior harmonic dipole profile
`F̃^{(1)}(x̃) = ⟨x̃, A⟩ + ⟨x̃ + ‖x̃‖⁻² x̃, B - A⟩`. -/
def hsInnerOrder1Sol (A B xt : Vec2) : ℝ :=
  ⟪xt, A⟫ + ⟪xt + (‖xt‖ ^ 2)⁻¹ • xt, B - A⟫

theorem hsInnerOrder1Sol_def (A B : Vec2) :
    hsInnerOrder1Sol A B = fun xt ↦ ⟪xt, A⟫ + ⟪xt + (‖xt‖ ^ 2)⁻¹ • xt, B - A⟫ := by rfl

@[simp, grind =]
theorem hsInnerOrder1Sol_apply (A B xt : Vec2) :
    hsInnerOrder1Sol A B xt = ⟪xt, A⟫ + ⟪xt + (‖xt‖ ^ 2)⁻¹ • xt, B - A⟫ := by rfl

private lemma harmonicAt_inner_right (v xt : Vec2) : HarmonicAt (fun y : Vec2 ↦ ⟪y, v⟫) xt := by
  rw [show (fun y : Vec2 ↦ ⟪y, v⟫) = fun y ↦ (innerSL ℝ v) y from
    funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm]]
  refine ⟨(innerSL ℝ v).contDiff.contDiffAt, Filter.Eventually.of_forall fun y ↦ ?_⟩
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  simp only [bilinearIteratedFDerivTwo, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    show fderiv ℝ (innerSL ℝ v) = fun _ ↦ innerSL ℝ v from
      funext fun z ↦ (innerSL ℝ v).hasFDerivAt.fderiv,
    show (fun _ : Vec2 ↦ innerSL ℝ v) = Function.const Vec2 (innerSL ℝ v) from rfl,
    fderiv_const]; simp

private def vec2EquivComplex : Vec2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

@[simp]
private lemma vec2EquivComplex_apply (x : Vec2) :
    vec2EquivComplex x = (x.ofLp 0 : ℂ) + (x.ofLp 1 : ℂ) * Complex.I := rfl

private lemma harmonicAt_coord_div_normSq (i : Fin 2) {xt : Vec2} (hx : xt ≠ 0) :
    HarmonicAt (fun y : Vec2 ↦ y.ofLp i / ‖y‖ ^ 2) xt := by
  have hz : vec2EquivComplex xt ≠ 0 :=
    fun h0 ↦ hx (vec2EquivComplex.injective (by simpa using h0))
  have h_inv_an : AnalyticAt ℂ (fun z : ℂ ↦ z⁻¹) (vec2EquivComplex xt) := analyticAt_id.inv hz
  have hnorm : ∀ y : Vec2, ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hcomp := (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff vec2EquivComplex).2
      h_inv_an.harmonicAt_re
    rwa [show (fun y : Vec2 ↦ y.ofLp 0 / ‖y‖ ^ 2) =
        (fun z : ℂ ↦ (z⁻¹).re) ∘ vec2EquivComplex from funext fun y ↦ by
      simp [Complex.inv_re, Complex.normSq_add_mul_I, hnorm y]]
  · have hcomp := ((TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff vec2EquivComplex).2
      h_inv_an.harmonicAt_im).neg
    rwa [show (fun y : Vec2 ↦ y.ofLp 1 / ‖y‖ ^ 2) =
        -((fun z : ℂ ↦ (z⁻¹).im) ∘ vec2EquivComplex) from funext fun y ↦ by
      simp [Complex.inv_im, Complex.normSq_add_mul_I, hnorm y]; ring]

/-- **Harmonicity (`0 = Δ_{x̃} F̃^{(1)}`)**: for any `A, B : Vec2` and every `x̃ ≠ 0`,
`hsInnerOrder1Sol A B` is harmonic at `x̃`. -/
theorem harmonicAt_hsInnerOrder1Sol (A B : Vec2) {xt : Vec2} (hx : xt ≠ 0) :
    HarmonicAt (hsInnerOrder1Sol A B) xt := by
  rw [show hsInnerOrder1Sol A B = (fun y : Vec2 ↦ ⟪y, B⟫) +
      (fun y : Vec2 ↦ ((B.ofLp 0 - A.ofLp 0) • (fun z : Vec2 ↦ z.ofLp 0 / ‖z‖ ^ 2)) y +
        ((B.ofLp 1 - A.ofLp 1) • (fun z : Vec2 ↦ z.ofLp 1 / ‖z‖ ^ 2)) y) from funext fun y ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsInnerOrder1Sol_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
      PiLp.sub_apply]; ring]
  exact (harmonicAt_inner_right B xt).add
    (((harmonicAt_coord_div_normSq 0 hx).const_smul).add
      ((harmonicAt_coord_div_normSq 1 hx).const_smul))

/-- Exact Fréchet derivative of `hsInnerOrder1Sol A B` on `Vec2 \ {0}`. -/
theorem hsInnerOrder1Sol_hasFDerivAt (A B : Vec2) {xt : Vec2} (hx : xt ≠ 0) :
    HasFDerivAt (hsInnerOrder1Sol A B)
      (innerSL ℝ B + (‖xt‖ ^ 2)⁻¹ • innerSL ℝ (B - A) -
        (2 * ⟪xt, B - A⟫ / ‖xt‖ ^ 4) • innerSL ℝ xt) xt := by
  have h1 : HasFDerivAt (fun y : Vec2 ↦ ⟪y, B⟫) (innerSL ℝ B) xt := by
    rw [show (fun y : Vec2 ↦ ⟪y, B⟫) = fun y ↦ (innerSL ℝ B) y from
      funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ B).hasFDerivAt
  have hnorm_pos : 0 < ‖xt‖ := norm_pos_iff.mpr hx
  have hden : HasFDerivAt (fun y : Vec2 ↦ (‖y‖ ^ 2)⁻¹)
      ((-2 / ‖xt‖ ^ 4) • innerSL ℝ xt) xt :=
    ((hasFDerivAt_inv (pow_ne_zero 2 hnorm_pos.ne')).comp xt
      (hasStrictFDerivAt_norm_sq xt).hasFDerivAt).congr_fderiv (by
        ext v; simp; field_simp [hnorm_pos.ne'])
  have hnum : HasFDerivAt (fun y : Vec2 ↦ ⟪y, B - A⟫) (innerSL ℝ (B - A)) xt := by
    rw [show (fun y : Vec2 ↦ ⟪y, B - A⟫) = fun y ↦ (innerSL ℝ (B - A)) y from
      funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ (B - A)).hasFDerivAt
  have hdip : HasFDerivAt (fun y : Vec2 ↦ (‖y‖ ^ 2)⁻¹ * ⟪y, B - A⟫)
      ((‖xt‖ ^ 2)⁻¹ • innerSL ℝ (B - A) - (2 * ⟪xt, B - A⟫ / ‖xt‖ ^ 4) • innerSL ℝ xt) xt :=
    (hden.mul hnum).congr_fderiv (by
      ext v; simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm (B - A) xt]; ring)
  rw [show hsInnerOrder1Sol A B = fun y : Vec2 ↦ ⟪y, B⟫ + (‖y‖ ^ 2)⁻¹ * ⟪y, B - A⟫ from
    funext fun y ↦ by
      simp only [hsInnerOrder1Sol_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have : ⟪y, A⟫ + ⟪y, B - A⟫ = ⟪y, B⟫ := by rw [inner_sub_right]; ring
      linarith]
  exact (h1.add hdip).congr_fderiv (by ext v; simp; ring)

/-- **Unit-circle Neumann BC (`x̃ · ∇_{x̃} F̃^{(1)} = x̃ · A` on `‖x̃‖ = 1`)**: for every
`A, B : Vec2` and every `x̃ : Vec2` with `‖x̃‖ = 1`, both the directional derivative
`fderiv ℝ (hsInnerOrder1Sol A B) x̃ x̃` and `⟪x̃, gradient (hsInnerOrder1Sol A B) x̃⟫` equal
`⟪x̃, A⟫`. -/
theorem hsInnerOrder1Sol_radialDeriv_unit (A B : Vec2) {xt : Vec2} (hx : ‖xt‖ = 1) :
    fderiv ℝ (hsInnerOrder1Sol A B) xt xt = ⟪xt, A⟫ ∧
      ⟪xt, gradient (hsInnerOrder1Sol A B) xt⟫ = ⟪xt, A⟫ := by
  have hx0 : xt ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; norm_num at hx
  have hfd : fderiv ℝ (hsInnerOrder1Sol A B) xt xt = ⟪xt, A⟫ := by
    rw [(hsInnerOrder1Sol_hasFDerivAt A B hx0).fderiv]
    simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hx, one_pow,
      inv_one, one_mul, div_one, real_inner_self_eq_norm_sq, real_inner_comm xt B,
      real_inner_comm xt (B - A), inner_sub_right]; ring
  exact ⟨hfd, by rw [inner_gradient_right, RCLike.conj_to_real, hfd]⟩

/-- **Far-field asymptotic matching (`F̃^{(1)}(x̃) ~ x̃ · B` as `‖x̃‖ → ∞`)**:
`hsInnerOrder1Sol A B x̃ - ⟪x̃, B⟫ → 0` along `Bornology.cobounded Vec2`. -/
theorem hsInnerOrder1Sol_tendsto_cobounded (A B : Vec2) :
    Tendsto (fun xt : Vec2 ↦ hsInnerOrder1Sol A B xt - ⟪xt, B⟫)
      (Bornology.cobounded Vec2) (𝓝 0) := by
  rw [show (fun xt : Vec2 ↦ hsInnerOrder1Sol A B xt - ⟪xt, B⟫) =
      fun xt ↦ ⟪(‖xt‖ ^ 2)⁻¹ • xt, B - A⟫ from funext fun xt ↦ by
    simp only [hsInnerOrder1Sol_apply, inner_add_left, inner_sub_right]; ring]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa [mul_zero] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_norm_cobounded_atTop).const_mul ‖B - A‖))
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with xt hxt
  have hxpos : 0 < ‖xt‖ := lt_of_lt_of_le one_pos hxt
  calc ‖⟪(‖xt‖ ^ 2)⁻¹ • xt, B - A⟫‖
      ≤ ‖(‖xt‖ ^ 2)⁻¹ • xt‖ * ‖B - A‖ := norm_inner_le_norm _ _
    _ = ‖B - A‖ * ‖xt‖⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg _), sq, mul_inv]
        field_simp [hxpos.ne']

/-- Complete `O(ε)` exterior harmonic dipole problem: `hsInnerOrder1Sol A B` is harmonic on
`Vec2 \ {0}`, satisfies the unit-circle Neumann condition `x̃ · ∇_{x̃} F̃^{(1)} = x̃ · A`, and
satisfies far-field matching `F̃^{(1)}(x̃) - ⟨x̃, B⟩ → 0` as `‖x̃‖ → ∞`. -/
theorem hsOrder1_exterior_problem (A B : Vec2) :
    (∀ xt : Vec2, xt ≠ 0 → HarmonicAt (hsInnerOrder1Sol A B) xt) ∧
      (∀ xt : Vec2, ‖xt‖ = 1 →
        fderiv ℝ (hsInnerOrder1Sol A B) xt xt = ⟪xt, A⟫ ∧
        ⟪xt, gradient (hsInnerOrder1Sol A B) xt⟫ = ⟪xt, A⟫) ∧
      Tendsto (fun xt : Vec2 ↦ hsInnerOrder1Sol A B xt - ⟪xt, B⟫)
        (Bornology.cobounded Vec2) (𝓝 0) :=
  ⟨fun _ hx ↦ harmonicAt_hsInnerOrder1Sol A B hx,
    fun _ hx ↦ hsInnerOrder1Sol_radialDeriv_unit A B hx,
    hsInnerOrder1Sol_tendsto_cobounded A B⟩

/-! ### Torus and angular calculus helpers -/

/-- `C^n` smoothness on `ℝ` of each coordinate of `orientationVec (s : AngleCircle)`. -/
theorem contDiff_orientationVec_coe (i : Fin 2) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun s : ℝ ↦ (orientationVec (s : AngleCircle)).ofLp i := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp_rw [orientationVec_coe_zero]; exact Real.contDiff_cos
  · simp_rw [orientationVec_coe_one]; exact Real.contDiff_sin

/-- Every continuous function on `AngleCircle` is Bochner integrable with respect to `volume`. -/
theorem integrable_angle {g : AngleCircle → ℝ} (hg : Continuous g) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Linearity of integration over `AngleCircle` for sums of continuous functions. -/
theorem integral_add₂_angle {g₁ g₂ : AngleCircle → ℝ}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    (∫ θ : AngleCircle, g₁ θ + g₂ θ) = (∫ θ : AngleCircle, g₁ θ) + ∫ θ : AngleCircle, g₂ θ :=
  integral_add (integrable_angle h₁) (integrable_angle h₂)

/-- Constant functions on `SpatialTorus` have `C^n` periodic lifts. -/
theorem torusLift_contDiff_const {n : WithTop ℕ∞} (c : ℝ) :
    ContDiff ℝ n (torusLift fun _ : SpatialTorus ↦ c) := by
  rw [show torusLift (fun _ : SpatialTorus ↦ c) = fun _ ↦ c from
    funext fun _ ↦ by simp [torusLift_apply]]
  exact contDiff_const

/-- Addition preserves `C^n` regularity of `torusLift`. -/
theorem torusLift_contDiff_add {n : WithTop ℕ∞} {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ n (torusLift a)) (hb : ContDiff ℝ n (torusLift b)) :
    ContDiff ℝ n (torusLift fun y ↦ a y + b y) := by
  rw [show torusLift (fun y ↦ a y + b y) = fun z ↦ torusLift a z + torusLift b z from
    funext fun _ ↦ by simp [torusLift_apply]]
  exact ha.add hb

/-- Subtraction preserves `C^n` regularity of `torusLift`. -/
theorem torusLift_contDiff_sub {n : WithTop ℕ∞} {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ n (torusLift a)) (hb : ContDiff ℝ n (torusLift b)) :
    ContDiff ℝ n (torusLift fun y ↦ a y - b y) := by
  rw [show torusLift (fun y ↦ a y - b y) = fun z ↦ torusLift a z - torusLift b z from
    funext fun _ ↦ by simp [torusLift_apply]]
  exact ha.sub hb

/-- Pointwise multiplication preserves `C^n` regularity of `torusLift`. -/
theorem torusLift_contDiff_mul {n : WithTop ℕ∞} {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ n (torusLift a)) (hb : ContDiff ℝ n (torusLift b)) :
    ContDiff ℝ n (torusLift fun y ↦ a y * b y) := by
  rw [show torusLift (fun y ↦ a y * b y) = fun z ↦ torusLift a z * torusLift b z from
    funext fun _ ↦ by simp [torusLift_apply]]
  exact ha.mul hb

/-- Left constant multiplication preserves `C^n` regularity of `torusLift`. -/
theorem torusLift_contDiff_const_mul {n : WithTop ℕ∞} (c : ℝ) {a : SpatialTorus → ℝ}
    (ha : ContDiff ℝ n (torusLift a)) :
    ContDiff ℝ n (torusLift fun y ↦ c * a y) := by
  rw [show torusLift (fun y ↦ c * a y) = fun z ↦ c * torusLift a z from
    funext fun _ ↦ by simp [torusLift_apply]]
  exact contDiff_const.mul ha

/-- Additivity of `torusPartDeriv` on `C¹` functions on `SpatialTorus`. -/
theorem torusPartDeriv_add_eq {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) (hb : ContDiff ℝ 1 (torusLift b))
    (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ a y + b y) i x = torusPartDeriv a i x + torusPartDeriv b i x := by
  simpa only [torusPartDeriv_apply, Pi.add_def, QuotientAddGroup.mk_zero, Pi.single_zero,
    add_zero] using
    ((hasDerivAt_torus_single ha i x 0).add (hasDerivAt_torus_single hb i x 0)).deriv

/-- Subtractivity of `torusPartDeriv` on `C¹` functions on `SpatialTorus`. -/
theorem torusPartDeriv_sub_eq {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) (hb : ContDiff ℝ 1 (torusLift b))
    (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ a y - b y) i x = torusPartDeriv a i x - torusPartDeriv b i x := by
  simpa only [torusPartDeriv_apply, Pi.sub_def, QuotientAddGroup.mk_zero, Pi.single_zero,
    add_zero] using
    ((hasDerivAt_torus_single ha i x 0).sub (hasDerivAt_torus_single hb i x 0)).deriv

/-- Left constant-scaling linearity of `torusPartDeriv`. -/
theorem torusPartDeriv_const_mul_eq (c : ℝ) (a : SpatialTorus → ℝ) (i : Fin 2)
    (x : SpatialTorus) : torusPartDeriv (fun y ↦ c * a y) i x = c * torusPartDeriv a i x := by
  rw [torusPartDeriv_apply, torusPartDeriv_apply]; exact deriv_const_mul_field c

/-- Right constant-scaling linearity of `torusPartDeriv`. -/
theorem torusPartDeriv_mul_const_eq (a : SpatialTorus → ℝ) (c : ℝ) (i : Fin 2)
    (x : SpatialTorus) : torusPartDeriv (fun y ↦ a y * c) i x = torusPartDeriv a i x * c := by
  rw [torusPartDeriv_apply, torusPartDeriv_apply]; exact deriv_mul_const_field c

/-- Spatial slice regularity for `C^n` phase-space functions. -/
theorem contDiff_torusLift_slice {n : WithTop ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (θ : AngleCircle) : ContDiff ℝ n (torusLift fun x ↦ f (x, θ)) :=
  (isSmoothSpatial_iff n _).mp (hf.spatialSlice θ)

/-- Spatial `C¹` regularity of `torusPartDeriv a j` for `C²` functions on `SpatialTorus`. -/
theorem contDiff_torusLift_torusPartDeriv {a : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 2 (torusLift a)) (j : Fin 2) :
    ContDiff ℝ 1 (torusLift fun y ↦ torusPartDeriv a j y) := by
  rw [show torusLift (fun y ↦ torusPartDeriv a j y) =
      fun w ↦ fderiv ℝ (torusLift a) w (Pi.single j 1) from funext fun w ↦ by
    rw [torusLift_apply, torusPartDeriv_coe_eq_fderiv (ha.differentiable two_ne_zero w)]]
  exact ((ha : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _).fderiv_right le_rfl).clm_apply
    contDiff_const

/-- Spatial `C¹` regularity of each coordinate of `phaseGradX f (·, θ)` for `C²` densities `f`. -/
theorem contDiff_torusLift_grad_slice {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (θ : AngleCircle) (j : Fin 2) :
    ContDiff ℝ 1 (torusLift fun y ↦ (phaseGradX f (y, θ)).ofLp j) := by
  simpa only [phaseGradX_apply_coord] using
    contDiff_torusLift_torusPartDeriv (contDiff_torusLift_slice hf θ) j

/-- Spatial `C²` regularity of `spaceDensity f` for `C²` phase-space densities `f`. -/
theorem isSmoothSpatial_two_spaceDensity {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    IsSmoothSpatial 2 (spaceDensity f) := by
  rw [isSmoothSpatial_iff, show torusLift (spaceDensity f) =
      fun y : Fin 2 → ℝ ↦ ∫ s in Ioc (0 : ℝ) (2 * Real.pi), phaseLift f (y, s) from by
    ext y; rw [torusLift_apply, spaceDensity_apply,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
        (fun θ ↦ f ((fun i ↦ (y i : UnitAddCircle)), θ)), zero_add,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp_rw [phaseLift_apply]]
  exact ContDiff.parametric_integral (n := (2 : ℕ∞)) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne ((isSmoothPhase_iff 2 f).mp hf)

/-- Spatial `C^n` regularity of each coordinate of `polarisation f` for `C^n` densities `f`. -/
theorem contDiff_torusLift_polarisation_coord {n : ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase (n : WithTop ℕ∞) f) (j : Fin 2) :
    ContDiff ℝ n (torusLift fun y ↦ (polarisation f y).ofLp j) := by
  rw [show torusLift (fun y ↦ (polarisation f y).ofLp j) =
      fun z : Fin 2 → ℝ ↦ ∫ s in Ioc (0 : ℝ) (2 * Real.pi),
        phaseLift f (z, s) * (orientationVec (s : AngleCircle)).ofLp j from by
    ext z; rw [torusLift_apply, polarisation_apply_coord,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
        (fun θ ↦ f ((fun k ↦ (z k : UnitAddCircle)), θ) * (orientationVec θ).ofLp j),
      zero_add, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp_rw [phaseLift_apply]]
  exact ContDiff.parametric_integral (n := n) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne (((isSmoothPhase_iff _ f).mp hf).mul
      ((contDiff_orientationVec_coe j).comp contDiff_snd))

/-- Spatial `C¹` regularity of each coordinate of `spatialGrad (spaceDensity f)` for `C²`
densities `f`. -/
theorem contDiff_torusLift_grad_rho {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (i : Fin 2) :
    ContDiff ℝ 1 (torusLift fun y ↦ (spatialGrad (spaceDensity f) y).ofLp i) := by
  simpa only [spatialGrad_apply_coord] using
    contDiff_torusLift_torusPartDeriv
      ((isSmoothSpatial_iff 2 _).mp (isSmoothSpatial_two_spaceDensity hf)) i

private lemma phaseLift_secondDeriv_eval {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (i : Fin 2) (y₀ : Fin 2 → ℝ) (s : ℝ) :
    torusPartDeriv (fun z ↦ (phaseGradX f (z, (s : AngleCircle))).ofLp i) i
        (fun k ↦ (y₀ k : UnitAddCircle)) =
      fderiv ℝ (fderiv ℝ (phaseLift f)) (y₀, s) (Pi.single i 1, 0) (Pi.single i 1, 0) := by
  have hf2' : ContDiff ℝ 2 (phaseLift f) := (isSmoothPhase_iff 2 f).mp hf
  let e_i : (Fin 2 → ℝ) × ℝ := (Pi.single i 1, 0)
  have h1_eval : ∀ w : Fin 2 → ℝ,
      (phaseGradX f ((fun k ↦ (w k : UnitAddCircle)), (s : AngleCircle))).ofLp i =
        fderiv ℝ (phaseLift f) (w, s) e_i := fun w ↦ by
    have h2 : HasFDerivAt (fun r : Fin 2 → ℝ ↦ phaseLift f (r, s))
        ((fderiv ℝ (phaseLift f) (w, s)).comp ((ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).prod 0)) w :=
      ((hf2'.differentiable two_ne_zero (w, s)).hasFDerivAt).comp w
        ((hasFDerivAt_id w).prodMk (hasFDerivAt_const s w))
    have hcomp_lift : torusLift (fun z ↦ f (z, (s : AngleCircle))) =
        fun r : Fin 2 → ℝ ↦ phaseLift f (r, s) :=
      funext fun _ ↦ by simp [torusLift_apply, phaseLift_apply]
    rw [phaseGradX_apply_coord,
      torusPartDeriv_coe_eq_fderiv (by rw [hcomp_lift]; exact h2.differentiableAt),
      hcomp_lift, h2.fderiv]; rfl
  have hcomp_slice : torusLift (fun z ↦ (phaseGradX f (z, (s : AngleCircle))).ofLp i) =
      fun w ↦ fderiv ℝ (phaseLift f) (w, s) e_i :=
    funext fun w ↦ by rw [torusLift_apply, h1_eval w]
  have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (phaseLift f) := hf2'
  have hfd_p : HasFDerivAt (fun w : Fin 2 → ℝ ↦ fderiv ℝ (phaseLift f) (w, s))
      ((fderiv ℝ (fderiv ℝ (phaseLift f)) (y₀, s)).comp
        (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ)) y₀ :=
    (((hf'.fderiv_right le_rfl).differentiable one_ne_zero (y₀, s)).hasFDerivAt).comp y₀
      ((hasFDerivAt_id y₀).prodMk (hasFDerivAt_const s y₀))
  have hfd_e := (ContinuousLinearMap.apply ℝ ℝ e_i).hasFDerivAt.comp y₀ hfd_p
  rw [torusPartDeriv_coe_eq_fderiv (by rw [hcomp_slice]; exact hfd_e.differentiableAt),
    hcomp_slice,
    show (fun w : Fin 2 → ℝ ↦ fderiv ℝ (phaseLift f) (w, s) e_i) =
      (ContinuousLinearMap.apply ℝ ℝ e_i) ∘ fun w ↦ fderiv ℝ (phaseLift f) (w, s) from rfl,
    hfd_e.fderiv]; rfl

/-- Commutation of `torusPartDeriv` with integration over `AngleCircle`. -/
theorem torusPartDeriv_integral_angleCircle {g : SpatialTorus → AngleCircle → ℝ}
    (hg_cont : Continuous (fun p : SpatialTorus × AngleCircle ↦ g p.1 p.2))
    (hg_sm : ∀ θ : AngleCircle, ContDiff ℝ 1 (torusLift fun x ↦ g x θ)) {i : Fin 2}
    (hg'_cont : Continuous fun p : SpatialTorus × AngleCircle ↦
      torusPartDeriv (fun x ↦ g x p.2) i p.1) (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ ∫ θ : AngleCircle, g y θ) i x =
      ∫ θ : AngleCircle, torusPartDeriv (fun y ↦ g y θ) i x := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg'_cont.continuousOn
  let F : ℝ → AngleCircle → ℝ := fun s θ ↦ g (x + Pi.single i (s : UnitAddCircle)) θ
  let F' : ℝ → AngleCircle → ℝ :=
    fun s θ ↦ torusPartDeriv (fun y ↦ g y θ) i (x + Pi.single i (s : UnitAddCircle))
  have hFt : ∀ s : ℝ, Continuous (F s) :=
    fun s ↦ hg_cont.comp (continuous_const.prodMk continuous_id)
  have hF'0 : Continuous (F' 0) := hg'_cont.comp (continuous_const.prodMk continuous_id)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (α := AngleCircle) (μ := volume) (F := F) (F' := F') (x₀ := (0 : ℝ)) (bound := fun _ ↦ M)
    (s := univ) Filter.univ_mem (Eventually.of_forall fun s ↦ (hFt s).aestronglyMeasurable)
    (integrable_angle (hFt 0)) hF'0.aestronglyMeasurable
    (Eventually.of_forall fun θ s _ ↦ hM (_, θ) (mem_univ _)) (integrable_const M)
    (Eventually.of_forall fun θ s _ ↦ hasDerivAt_torus_single (hg_sm θ) i x s)).2
  rw [torusPartDeriv_apply, show (fun s : ℝ ↦ ∫ θ : AngleCircle,
    g (x + Pi.single i (s : UnitAddCircle)) θ) = fun s ↦ ∫ θ : AngleCircle, F s θ from rfl,
    hd.deriv]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); dsimp only [F']; simp

/-- Joint continuity on `SpatialTorus × AngleCircle` of the diagonal second partial derivative
`∂_{x_i} (∇_x f)_i` for `C²` densities `f`. -/
theorem continuous_torusPartDeriv_phaseGradX_diag {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (i : Fin 2) :
    Continuous fun p : SpatialTorus × AngleCircle ↦
      torusPartDeriv (fun y ↦ (phaseGradX f (y, p.2)).ofLp i) i p.1 := by
  have hq : IsOpenQuotientMap (fun q : (Fin 2 → ℝ) × ℝ ↦
      ((fun k ↦ (q.1 k : UnitAddCircle), (q.2 : AngleCircle)) : SpatialTorus × AngleCircle)) :=
    isOpenQuotientMap_coe.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  refine hq.isQuotientMap.continuous_iff.2 ?_
  rw [show ((fun p : SpatialTorus × AngleCircle ↦
        torusPartDeriv (fun y ↦ (phaseGradX f (y, p.2)).ofLp i) i p.1) ∘
        fun q : (Fin 2 → ℝ) × ℝ ↦
          ((fun k ↦ (q.1 k : UnitAddCircle), (q.2 : AngleCircle)) :
            SpatialTorus × AngleCircle)) =
      fun q : (Fin 2 → ℝ) × ℝ ↦
        fderiv ℝ (fderiv ℝ (phaseLift f)) q (Pi.single i 1, 0) (Pi.single i 1, 0) from
    funext fun q ↦ phaseLift_secondDeriv_eval hf i q.1 q.2]
  have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (phaseLift f) := (isSmoothPhase_iff 2 f).mp hf
  exact ((hf'.fderiv_right le_rfl).continuous_fderiv one_ne_zero |>.clm_apply
    continuous_const).clm_apply continuous_const

/-! ### 2D polar annulus divergence and calculus helpers -/

/-- Directional derivative of `z ↦ ⟪K z, w⟫` for `C¹` maps `K : Vec2 → Vec2`. -/
theorem fderiv_inner_right_const {K_fn : Vec2 → Vec2} (hK : ContDiff ℝ 1 K_fn)
    (y w v : Vec2) :
    fderiv ℝ (fun z ↦ ⟪K_fn z, w⟫) y v = ⟪fderiv ℝ K_fn y v, w⟫ := by
  have hfn : (fun z ↦ ⟪K_fn z, w⟫) = (innerSL ℝ w) ∘ K_fn :=
    funext fun z ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [hfn,
    ((innerSL ℝ w).hasFDerivAt.comp y (hK.differentiable one_ne_zero y).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]

/-- Partial Fréchet derivative with respect to the first `Vec2` argument. -/
theorem fderiv_uncurry_fst {K : Vec2 → Vec2 → ℝ} (hK : ContDiff ℝ 1 (Function.uncurry K))
    (y₁ y₂ v : Vec2) :
    fderiv ℝ (fun z₁ ↦ K z₁ y₂) y₁ v = fderiv ℝ (Function.uncurry K) (y₁, y₂) (v, 0) := by
  have hd := (hK.differentiable one_ne_zero (y₁, y₂)).hasFDerivAt.comp y₁
    ((hasFDerivAt_id (𝕜 := ℝ) y₁).prodMk (hasFDerivAt_const y₂ y₁))
  change fderiv ℝ (Function.uncurry K ∘ fun z₁ ↦ (id z₁, y₂)) y₁ v = _
  rw [hd.fderiv]; rfl

/-- Partial Fréchet derivative with respect to the second `Vec2` argument. -/
theorem fderiv_uncurry_snd {K : Vec2 → Vec2 → ℝ} (hK : ContDiff ℝ 1 (Function.uncurry K))
    (y₁ y₂ v : Vec2) :
    fderiv ℝ (fun z₂ ↦ K y₁ z₂) y₂ v = fderiv ℝ (Function.uncurry K) (y₁, y₂) (0, v) := by
  have hd := (hK.differentiable one_ne_zero (y₁, y₂)).hasFDerivAt.comp y₂
    ((hasFDerivAt_const y₁ y₂).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₂))
  change fderiv ℝ (Function.uncurry K ∘ Prod.mk y₁) y₂ v = _
  rw [hd.fderiv]; rfl

/-- `C¹` smoothness on `ℝ` of the unit orientation vector `ψ ↦ orientationVec (ψ : AngleCircle)`. -/
theorem contDiff_uvec_real :
    ContDiff ℝ 1 (fun ψ : ℝ ↦ orientationVec (ψ : AngleCircle)) := by
  let L : Vec2 ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have hpi : ContDiff ℝ 1 (fun (ψ : ℝ) (i : Fin 2) ↦ (orientationVec (ψ : AngleCircle)).ofLp i) :=
    contDiff_pi.2 fun i ↦ contDiff_orientationVec_coe i
  change ContDiff ℝ 1 (L.symm ∘ fun (ψ : ℝ) (i : Fin 2) ↦
    (orientationVec (ψ : AngleCircle)).ofLp i)
  exact L.symm.contDiff.comp hpi

private lemma polar_uvec_hasDerivAt (ψ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ orientationVec (s : AngleCircle))
      (WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ]) ψ := by
  let L : Vec2 ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let uvec : ℝ → Vec2 := fun s ↦ orientationVec (s : AngleCircle)
  let tvec : Vec2 := WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ]
  have hL : HasDerivAt (fun s : ℝ ↦ L (uvec s)) (L tvec) ψ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa only [Fin.zero_eta, L, PiLp.continuousLinearEquiv_apply, uvec,
        orientationVec_coe_zero, tvec, WithLp.ofLp_toLp, Matrix.cons_val_zero] using
        Real.hasDerivAt_cos ψ
    · simpa only [Fin.mk_one, L, PiLp.continuousLinearEquiv_apply, uvec,
        orientationVec_coe_one, tvec, WithLp.ofLp_toLp, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using Real.hasDerivAt_sin ψ
  have hc := L.symm.hasFDerivAt.comp_hasDerivAt ψ hL
  have h1 : (⇑L.symm ∘ fun s ↦ L (uvec s)) = uvec := funext fun s ↦ L.symm_apply_apply (uvec s)
  have h2 : (L.symm : (Fin 2 → ℝ) →L[ℝ] Vec2) (L tvec) = tvec := L.symm_apply_apply tvec
  rwa [h1, h2] at hc

private lemma polar_tvec_hasDerivAt (ψ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![-Real.sin s, Real.cos s] : Vec2))
      (-orientationVec (ψ : AngleCircle)) ψ := by
  let L : Vec2 ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let tvec : ℝ → Vec2 := fun s ↦ WithLp.toLp 2 ![-Real.sin s, Real.cos s]
  let neg_u : Vec2 := -orientationVec (ψ : AngleCircle)
  have hL : HasDerivAt (fun s : ℝ ↦ L (tvec s)) (L neg_u) ψ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · have hneg : HasDerivAt (fun s : ℝ ↦ -Real.sin s) (-Real.cos ψ) ψ :=
        (Real.hasDerivAt_sin ψ).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      simpa only [Fin.zero_eta, L, PiLp.continuousLinearEquiv_apply, tvec, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, neg_u, PiLp.neg_apply, orientationVec_coe_zero] using hneg
    · simpa only [Fin.mk_one, L, PiLp.continuousLinearEquiv_apply, tvec, WithLp.ofLp_toLp,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_u, PiLp.neg_apply,
        orientationVec_coe_one] using Real.hasDerivAt_cos ψ
  have hc := L.symm.hasFDerivAt.comp_hasDerivAt ψ hL
  have h1 : (⇑L.symm ∘ fun s ↦ L (tvec s)) = tvec := funext fun s ↦ L.symm_apply_apply (tvec s)
  have h2 : (L.symm : (Fin 2 → ℝ) →L[ℝ] Vec2) (L neg_u) = neg_u := L.symm_apply_apply neg_u
  rwa [h1, h2] at hc

private lemma polar_div_integrand_eq
    (K_fn : Vec2 → Vec2) (hK : ContDiff ℝ 1 K_fn) (x₁ : Vec2) (r ψ : ℝ) :
    let e : Fin 2 → Vec2 := fun i ↦ EuclideanSpace.single i 1
    let uvec : Vec2 := orientationVec (ψ : AngleCircle)
    let tvec : Vec2 := WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ]
    let divK : Vec2 → ℝ := fun y₂ ↦ ∑ i : Fin 2, fderiv ℝ (fun z₂ ↦ (K_fn z₂).ofLp i) y₂ (e i)
    divK (x₁ + r • uvec) * r =
      (fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec⟫) (x₁ + r • uvec) uvec) * r +
      fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, tvec⟫) (x₁ + r • uvec) (r • tvec) := by
  intro e uvec tvec divK
  let L : Vec2 ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let coordCLM : Fin 2 → Vec2 →L[ℝ] ℝ :=
    fun i ↦ (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
  let y := x₁ + r • uvec
  let G : Vec2 →L[ℝ] Vec2 := fderiv ℝ K_fn y
  have hG_diff : DifferentiableAt ℝ K_fn y := hK.differentiable one_ne_zero y
  have hcoord_fd : ∀ i : Fin 2, fderiv ℝ (fun z₂ ↦ (K_fn z₂).ofLp i) y = (coordCLM i).comp G :=
    fun i ↦ ((coordCLM i).hasFDerivAt.comp y hG_diff.hasFDerivAt).fderiv
  have hdiv_eq : divK y = ⟪G (e 0), e 0⟫ + ⟪G (e 1), e 1⟫ := by
    have he_in : ∀ i : Fin 2, ((coordCLM i).comp G) (e i) = ⟪G (e i), e i⟫ := fun i ↦ by
      change (G (e i)).ofLp i = ⟪G (e i), EuclideanSpace.single i (1 : ℝ)⟫
      rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    dsimp only [divK]
    rw [Fin.sum_univ_two, hcoord_fd 0, hcoord_fd 1, he_in 0, he_in 1]
  have hu_decomp : uvec = Real.cos ψ • e 0 + Real.sin ψ • e 1 := by
    ext k; fin_cases k <;>
      simp [uvec, e, EuclideanSpace.single, orientationVec_coe_zero, orientationVec_coe_one]
  have ht_decomp : tvec = (-Real.sin ψ) • e 0 + Real.cos ψ • e 1 := by
    ext k; fin_cases k <;> simp [tvec, e, EuclideanSpace.single]
  have htrace : ⟪G uvec, uvec⟫ + ⟪G tvec, tvec⟫ =
      (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * (⟪G (e 0), e 0⟫ + ⟪G (e 1), e 1⟫) := by
    rw [hu_decomp, ht_decomp, G.map_add, G.map_add, G.map_smul, G.map_smul, G.map_smul,
      G.map_smul]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  rw [fderiv_inner_right_const hK, fderiv_inner_right_const hK, G.map_smul, inner_smul_left,
    RCLike.conj_to_real, hdiv_eq]
  change (⟪G (e 0), e 0⟫ + ⟪G (e 1), e 1⟫) * r = ⟪G uvec, uvec⟫ * r + r * ⟪G tvec, tvec⟫
  rw [mul_comm r ⟪G tvec, tvec⟫, ← add_mul, htrace, Real.cos_sq_add_sin_sq ψ, one_mul]

private lemma polar_tvec_contDiff :
    ContDiff ℝ 1 (fun ψ : ℝ ↦ (WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ] : Vec2)) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact Real.contDiff_sin.neg
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact Real.contDiff_cos)

private lemma polar_ang_integral_zero
    (K_fn : Vec2 → Vec2) (hK : ContDiff ℝ 1 K_fn) (x₁ : Vec2) (r : ℝ) :
    let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
    let tvec : ℝ → Vec2 := fun ψ ↦ WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ]
    (∫ ψ in (0 : ℝ)..(2 * Real.pi),
      fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, tvec ψ⟫) (x₁ + r • uvec ψ) (r • tvec ψ) -
        ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) = 0 := by
  intro uvec tvec
  have huvec_cd : ContDiff ℝ 1 uvec := contDiff_uvec_real
  have htvec_cd : ContDiff ℝ 1 tvec := polar_tvec_contDiff
  let F_ang : ℝ → ℝ := fun ψ ↦ ⟪K_fn (x₁ + r • uvec ψ), tvec ψ⟫
  have hF_ang_deriv : ∀ ψ : ℝ,
      HasDerivAt F_ang
        (fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, tvec ψ⟫) (x₁ + r • uvec ψ) (r • tvec ψ) -
          ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) ψ := fun ψ ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ x₁ + r • uvec s) (r • tvec ψ) ψ :=
      (((polar_uvec_hasDerivAt ψ).const_smul r).const_add x₁).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hK_deriv : HasDerivAt (fun s : ℝ ↦ K_fn (x₁ + r • uvec s))
        (fderiv ℝ K_fn (x₁ + r • uvec ψ) (r • tvec ψ)) ψ :=
      (hK.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ψ hpath
    rw [fderiv_inner_right_const hK]
    refine (hK_deriv.inner ℝ (polar_tvec_hasDerivAt ψ)).congr_deriv ?_
    rw [inner_neg_right, sub_eq_add_neg, add_comm]
  have hderiv_cont : Continuous (fun ψ : ℝ ↦
      fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, tvec ψ⟫) (x₁ + r • uvec ψ) (r • tvec ψ) -
        ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) := by
    rw [show (fun ψ : ℝ ↦
          fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, tvec ψ⟫) (x₁ + r • uvec ψ) (r • tvec ψ) -
            ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) =
        fun ψ ↦ ⟪fderiv ℝ K_fn (x₁ + r • uvec ψ) (r • tvec ψ), tvec ψ⟫ -
          ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫ from
      funext fun ψ ↦ by rw [fderiv_inner_right_const hK]]
    have hpos_r : Continuous fun ψ : ℝ ↦ x₁ + r • uvec ψ :=
      continuous_const.add ((continuous_const (y := r)).smul huvec_cd.continuous)
    have hd_r : Continuous fun ψ : ℝ ↦ fderiv ℝ K_fn (x₁ + r • uvec ψ) (r • tvec ψ) :=
      ((hK.continuous_fderiv one_ne_zero).comp hpos_r).clm_apply
        ((continuous_const (y := r)).smul htvec_cd.continuous)
    exact (hd_r.inner htvec_cd.continuous).sub
      ((hK.continuous.comp hpos_r).inner huvec_cd.continuous)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ψ _ ↦ hF_ang_deriv ψ) (hderiv_cont.intervalIntegrable _ _)]
  have hu2pi : uvec (2 * Real.pi) = uvec 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, uvec, orientationVec_coe_zero, Real.cos_two_pi, Real.cos_zero]
    · simp only [Fin.mk_one, uvec, orientationVec_coe_one, Real.sin_two_pi, Real.sin_zero]
  have ht2pi : tvec (2 * Real.pi) = tvec 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, tvec, Matrix.cons_val_zero, Real.sin_two_pi, Real.sin_zero,
        neg_zero]
    · simp only [Fin.mk_one, tvec, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_two_pi,
        Real.cos_zero]
  dsimp only [F_ang]; rw [hu2pi, ht2pi, sub_self]

/-- 2D divergence theorem in polar coordinates on an annulus `[ε, R] × [0, 2π]` centered at `x₁`. -/
theorem polar_divergence_annulus_eq
    (K_fn : Vec2 → Vec2) (hK : ContDiff ℝ 1 K_fn) (ε R : ℝ) (x₁ : Vec2) :
    let e : Fin 2 → Vec2 := fun i ↦ EuclideanSpace.single i 1
    let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
    let divK : Vec2 → ℝ := fun y₂ ↦ ∑ i : Fin 2, fderiv ℝ (fun z₂ ↦ (K_fn z₂).ofLp i) y₂ (e i)
    (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi), divK (x₁ + r • uvec ψ) * r) =
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), ⟪K_fn (x₁ + R • uvec ψ), uvec ψ⟫ * R) -
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ⟪K_fn (x₁ + ε • uvec ψ), uvec ψ⟫ * ε := by
  intro e uvec divK
  let tvec : ℝ → Vec2 := fun ψ ↦ WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ]
  have huvec_cd : ContDiff ℝ 1 uvec := contDiff_uvec_real
  let F_rad : ℝ → ℝ → ℝ := fun r ψ ↦ ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫ * r
  have hcont_joint : Continuous fun p : ℝ × ℝ ↦
      fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec p.2⟫) (x₁ + p.1 • uvec p.2) (uvec p.2) * p.1 +
        ⟪K_fn (x₁ + p.1 • uvec p.2), uvec p.2⟫ := by
    rw [show (fun p : ℝ × ℝ ↦
          fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec p.2⟫) (x₁ + p.1 • uvec p.2) (uvec p.2) * p.1 +
            ⟪K_fn (x₁ + p.1 • uvec p.2), uvec p.2⟫) =
        fun p : ℝ × ℝ ↦
          ⟪fderiv ℝ K_fn (x₁ + p.1 • uvec p.2) (uvec p.2), uvec p.2⟫ * p.1 +
            ⟪K_fn (x₁ + p.1 • uvec p.2), uvec p.2⟫ from
      funext fun p ↦ by rw [fderiv_inner_right_const hK]]
    have hpos : Continuous fun p : ℝ × ℝ ↦ x₁ + p.1 • uvec p.2 :=
      continuous_const.add (continuous_fst.smul (huvec_cd.continuous.comp continuous_snd))
    have hd : Continuous fun p : ℝ × ℝ ↦ fderiv ℝ K_fn (x₁ + p.1 • uvec p.2) (uvec p.2) :=
      ((hK.continuous_fderiv one_ne_zero).comp hpos).clm_apply
        (huvec_cd.continuous.comp continuous_snd)
    exact ((hd.inner (huvec_cd.continuous.comp continuous_snd)).mul continuous_fst).add
      ((hK.continuous.comp hpos).inner (huvec_cd.continuous.comp continuous_snd))
  have hinner_psi : ∀ r : ℝ,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), divK (x₁ + r • uvec ψ) * r) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec ψ⟫) (x₁ + r • uvec ψ) (uvec ψ) * r +
          ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫ := fun r ↦ by
    have h1 : IntervalIntegrable (fun ψ : ℝ ↦
        fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec ψ⟫) (x₁ + r • uvec ψ) (uvec ψ) * r +
          ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) volume 0 (2 * Real.pi) :=
      (hcont_joint.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have htvec_cd : ContDiff ℝ 1 tvec := polar_tvec_contDiff
    have h2 : IntervalIntegrable (fun ψ : ℝ ↦
        fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, tvec ψ⟫) (x₁ + r • uvec ψ) (r • tvec ψ) -
          ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) volume 0 (2 * Real.pi) := by
      rw [show (fun ψ : ℝ ↦
            fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, tvec ψ⟫) (x₁ + r • uvec ψ) (r • tvec ψ) -
              ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) =
          fun ψ ↦ ⟪fderiv ℝ K_fn (x₁ + r • uvec ψ) (r • tvec ψ), tvec ψ⟫ -
            ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫ from
        funext fun ψ ↦ by rw [fderiv_inner_right_const hK]]
      have hpos_r : Continuous fun ψ : ℝ ↦ x₁ + r • uvec ψ :=
        continuous_const.add ((continuous_const (y := r)).smul huvec_cd.continuous)
      have hd_r : Continuous fun ψ : ℝ ↦ fderiv ℝ K_fn (x₁ + r • uvec ψ) (r • tvec ψ) :=
        ((hK.continuous_fderiv one_ne_zero).comp hpos_r).clm_apply
          ((continuous_const (y := r)).smul htvec_cd.continuous)
      exact ((hd_r.inner htvec_cd.continuous).sub
        ((hK.continuous.comp hpos_r).inner huvec_cd.continuous)).intervalIntegrable _ _
    have hsum : (fun ψ : ℝ ↦ divK (x₁ + r • uvec ψ) * r) =
        fun ψ ↦
          (fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec ψ⟫) (x₁ + r • uvec ψ) (uvec ψ) * r +
            ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) +
          (fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, tvec ψ⟫) (x₁ + r • uvec ψ) (r • tvec ψ) -
            ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) :=
      funext fun ψ ↦ by rw [polar_div_integrand_eq K_fn hK x₁ r ψ]; ring
    rw [hsum, intervalIntegral.integral_add h1 h2, polar_ang_integral_zero K_fn hK x₁ r, add_zero]
  have hFrad_deriv : ∀ r ψ : ℝ,
      HasDerivAt (fun s : ℝ ↦ F_rad s ψ)
        (fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec ψ⟫) (x₁ + r • uvec ψ) (uvec ψ) * r +
          ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) r := fun r ψ ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ x₁ + s • uvec ψ) (uvec ψ) r :=
      (((hasDerivAt_id r).smul_const (uvec ψ)).const_add x₁).congr_deriv (one_smul ℝ (uvec ψ))
    have hK_deriv : HasDerivAt (fun s : ℝ ↦ ⟪K_fn (x₁ + s • uvec ψ), uvec ψ⟫)
        (fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec ψ⟫) (x₁ + r • uvec ψ) (uvec ψ)) r :=
      ((hK.inner ℝ contDiff_const).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hpath
    change HasDerivAt ((fun s ↦ ⟪K_fn (x₁ + s • uvec ψ), uvec ψ⟫) * id) _ r
    exact (hK_deriv.mul (hasDerivAt_id r)).congr_deriv (by simp only [id_eq, mul_one])
  simp_rw [hinner_psi]
  have h_swap_int : IntegrableOn (Function.uncurry fun r ψ ↦
      fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec ψ⟫) (x₁ + r • uvec ψ) (uvec ψ) * r +
        ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) (Set.uIoc ε R ×ˢ Set.uIoc 0 (2 * Real.pi)) :=
    (hcont_joint.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap h_swap_int]
  have h_sub_psi : ∀ ψ : ℝ,
      (∫ r in ε..R,
        fderiv ℝ (fun z₂ ↦ ⟪K_fn z₂, uvec ψ⟫) (x₁ + r • uvec ψ) (uvec ψ) * r +
          ⟪K_fn (x₁ + r • uvec ψ), uvec ψ⟫) =
      F_rad R ψ - F_rad ε ψ := fun ψ ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hFrad_deriv r ψ)
      ((hcont_joint.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  simp_rw [h_sub_psi]
  have hIF : ∀ ρ : ℝ, IntervalIntegrable (F_rad ρ) volume 0 (2 * Real.pi) := fun ρ ↦
    ((hK.continuous.comp (continuous_const.add
      ((continuous_const (y := ρ)).smul huvec_cd.continuous))).inner huvec_cd.continuous |>.mul
      continuous_const).intervalIntegrable _ _
  exact intervalIntegral.integral_sub (hIF R) (hIF ε)

/-- 2D polar annulus divergence theorem when `K_fn` vanishes on the outer circle `‖x₂ - x₁‖ = R`. -/
theorem polar_divergence_annulus_far_zero
    (K_fn : Vec2 → Vec2) (hK : ContDiff ℝ 1 K_fn) (ε R : ℝ) (x₁ : Vec2)
    (hK_far : ∀ ψ : ℝ, K_fn (x₁ + R • orientationVec (ψ : AngleCircle)) = 0) :
    let e : Fin 2 → Vec2 := fun i ↦ EuclideanSpace.single i 1
    let uvec : ℝ → Vec2 := fun ψ ↦ orientationVec (ψ : AngleCircle)
    let divK : Vec2 → ℝ := fun y₂ ↦ ∑ i : Fin 2, fderiv ℝ (fun z₂ ↦ (K_fn z₂).ofLp i) y₂ (e i)
    (∫ r in ε..R, ∫ ψ in (0 : ℝ)..(2 * Real.pi), divK (x₁ + r • uvec ψ) * r) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ⟪K_fn (x₁ + ε • uvec ψ), -uvec ψ⟫ * ε := by
  intro e uvec divK
  have hp := polar_divergence_annulus_eq K_fn hK ε R x₁
  have hR0 : (∫ ψ in (0 : ℝ)..(2 * Real.pi), ⟪K_fn (x₁ + R • uvec ψ), uvec ψ⟫ * R) = 0 := by
    simp [uvec, hK_far]
  rw [hp, hR0, zero_sub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  rw [inner_neg_right, neg_mul]

/-- Continuity in `y₂` of the partial derivative `∂_{x₁,i} (J₁)ᵢ(x₁, y₂)` for `C¹` `J₁`. -/
theorem div1_term_continuous {J₁ : Vec2 → Vec2 → Vec2}
    (hJ₁ : ContDiff ℝ 1 (Function.uncurry J₁)) (x₁ : Vec2) (i : Fin 2) :
    Continuous fun y₂ : Vec2 ↦
      fderiv ℝ (fun z₁ ↦ (J₁ z₁ y₂).ofLp i) x₁ (EuclideanSpace.single i 1) := by
  have hcomp : ContDiff ℝ 1 fun p : Vec2 × Vec2 ↦ (J₁ p.1 p.2).ofLp i :=
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff.comp hJ₁
  have hfd : Continuous fun y₂ : Vec2 ↦
      fderiv ℝ (fun q : Vec2 × Vec2 ↦ (J₁ q.1 q.2).ofLp i) (x₁, y₂) :=
    (hcomp.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)
  rw [show (fun y₂ : Vec2 ↦
        fderiv ℝ (fun z₁ ↦ (J₁ z₁ y₂).ofLp i) x₁ (EuclideanSpace.single i 1)) =
      fun y₂ : Vec2 ↦ fderiv ℝ (fun q : Vec2 × Vec2 ↦ (J₁ q.1 q.2).ofLp i) (x₁, y₂)
        (EuclideanSpace.single i 1, 0) from
    funext fun y₂ ↦
      fderiv_uncurry_fst (K := fun z₁ z₂ ↦ (J₁ z₁ z₂).ofLp i) hcomp x₁ y₂
        (EuclideanSpace.single i 1)]
  exact hfd.clm_apply continuous_const

/-- Continuity of the partial derivative `∂_{x₂,i} (K)ᵢ(y₂)` for `C¹` `K : Vec2 → Vec2`. -/
theorem div2_term_continuous {K_fn : Vec2 → Vec2}
    (hK : ContDiff ℝ 1 K_fn) (i : Fin 2) :
    Continuous fun y₂ : Vec2 ↦
      fderiv ℝ (fun z₂ ↦ (K_fn z₂).ofLp i) y₂ (EuclideanSpace.single i 1) :=
  (((ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff.comp
    hK).continuous_fderiv one_ne_zero |>.clm_apply continuous_const

end Papers.arxiv_2110_07054
end
