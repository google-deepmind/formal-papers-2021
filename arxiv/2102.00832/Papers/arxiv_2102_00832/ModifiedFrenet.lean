module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hermann Karcher, Ekkehard-H. Tjaden,
   "ccc-Autoevolutes", arXiv:2102.00832 (v2), https://arxiv.org/abs/2102.00832. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Modified Frenet System, Half-Period Congruence, and Symmetry Normals for ccc-Autoevolutes

This module formalizes Tjaden's modified Frenet equations, smooth velocity profiles, half-period
curve-evolute congruence, midpoint-curve congruence, and $180^\circ$ symmetry-normal rotations
from Hermann Karcher and Ekkehard-H. Tjaden, *ccc-Autoevolutes*, `arXiv:2102.00832v2`, under
standard Lean axioms.

1. **Modified Frenet system and global $C^\infty$ integration**: for curvature $\kappa$ and
   velocity profile $v : \mathbb{R} \to \mathbb{R}$, `modifiedFrenetGen` encodes
   `InnerProductGeometry.frenetMatrix3 (κ * v t) (κ / v t)` and `modifiedFrenetFrame` integrates it
   globally on $\mathbb{R}$ via `TauCeti.dysonSeriesLeft`. Integrating $v(s) T(s)$ defines
   `modifiedFrenetCurve`, which has speed $v(t)$, Frenet frame $(T, N, B)$, constant curvature
   $\kappa$, and torsion $\tau(t) = \kappa / v(t)^2$.
2. **Autoevolute velocity profiles and explicit Fourier families**: `IsAutoevoluteVelocity`
   captures $C^\infty$ smoothness, strict positivity, $2\pi$-periodicity, half-period reciprocity
   $v(t + \pi) = v(t)^{-1}$, and evenness at $t^* = \pi/2$, implying evenness at all
   $t_n^* = \pi/2 + n\pi$ ($n \in \mathbb{Z}$). Both `algVelocity` and `expVelocity` built from
   `fourierProfile` satisfy `IsAutoevoluteVelocity`.
3. **Half-period congruence of curve, evolute, and middle curve**: under $v(t + \pi) = v(t)^{-1}$,
   proper $\mathrm{SO}(3)$ alignment yields a rigid motion carrying $c(t)$ onto
   $c(t + \pi) + \kappa^{-1} N(t + \pi)$, a companion rigid motion carrying
   $c(t) + \kappa^{-1} N(t)$ onto $c(t + \pi)$, and congruence of both halves of the middle curve
   $m(t) = c(t) + (2\kappa)^{-1} N(t)$ under the same rigid motion.
4. **$180^\circ$ rotations around symmetry normals**: `rotPiAround n` is a proper ($\det = 1$)
   involutive rotation around $n$. At any symmetry parameter $t^*$ with $v(t^* - u) = v(t^* + u)$,
   `symmetryNormalRot (c t*) (N t*)` maps $c$, its evolute, and its middle curve onto themselves
   with reversed offset $t^* + u \mapsto t^* - u$.

## Main declarations

- `modifiedFrenetGen`, `modifiedFrenetFrame`, `modifiedFrenetCurve`, `canonicalAutoevoluteCurve`:
  modified Frenet generator, Dyson-series frame, integrated space curve, and canonical curve.
- `isRightHandedFrame3_modifiedFrenetFrame`, `frenetCurvature_modifiedFrenetCurve`,
  `frenetTorsion_modifiedFrenetCurve`: global frame preservation, constant curvature $\kappa$, and
  torsion $\kappa / v(t)^2$.
- `IsAutoevoluteVelocity`, `fourierProfile`, `algVelocity`, `expVelocity`,
  `isAutoevoluteVelocity_algVelocity`, `isAutoevoluteVelocity_expVelocity`: autoevolute velocity
  predicate and algebraic/exponential Fourier families.
- `halfPeriodRot`, `halfPeriodTrans`, `modifiedFrenetCurve_evolute_shift_pi_eq_rigidMotion`,
  `exists_rigidMotion_evolute_eq_shift_pi`, `modifiedFrenetCurve_midpoint_shift_pi_eq_rigidMotion`:
  proper $\mathrm{SO}(3)$ half-period congruences for curve, evolute, and middle curve.
- `rotPiAround`, `det_rotPiAround`, `symmetryNormalRot`,
  `symmetryNormalRot_modifiedFrenetCurve`, `symmetryNormalRot_modifiedFrenetCurve_evolute`,
  `symmetryNormalRot_modifiedFrenetCurve_midpoint`: $180^\circ$ symmetry-normal reflections.

## Source correspondence

- `\label{eq:frenet3}` (`autoevolute3.tex`, lines 140–174): `modifiedFrenetGen`,
  `modifiedFrenetFrame`, `hasDerivAt_modifiedFrenetFrame_zero`,
  `hasDerivAt_modifiedFrenetFrame_one`, `hasDerivAt_modifiedFrenetFrame_two`,
  `isRightHandedFrame3_modifiedFrenetFrame`, `modifiedFrenetCurve`, `canonicalAutoevoluteCurve`,
  `norm_deriv_modifiedFrenetCurve`, `curveTangent_modifiedFrenetCurve`,
  `principalNormal_modifiedFrenetCurve`, `curveBinormal_modifiedFrenetCurve`,
  `frenetCurvature_modifiedFrenetCurve`, `frenetTorsion_modifiedFrenetCurve`.
- Velocity profiles and symmetry points (`autoevolute3.tex`, lines 153–178):
  `IsAutoevoluteVelocity`, `fourierProfile`, `algVelocity`, `expVelocity`,
  `isAutoevoluteVelocity_algVelocity`, `isAutoevoluteVelocity_expVelocity`, `symmetryParam`,
  `IsAutoevoluteVelocity.even_at_symmetryParam`,
  `frenetTorsion_modifiedFrenetCurve_even_at_symmetryParam`.
- Half-period congruence (`autoevolute3.tex`, lines 146–155): `halfPeriodRot`,
  `det_halfPeriodRot`, `halfPeriodTrans`, `modifiedFrenetCurve_evolute_shift_pi_eq_rigidMotion`,
  `modifiedFrenetCurve_evolute_eq_inv_rigidMotion_shift_pi`,
  `exists_rigidMotion_evolute_eq_shift_pi`, `modifiedFrenetCurve_midpoint_shift_pi_eq_rigidMotion`.
- $180^\circ$ symmetry-normal rotations (`autoevolute3.tex`, lines 178–182): `rotPiAround`,
  `rotPiAround_apply`, `det_rotPiAround`, `symmetryNormalRot`,
  `symmetryNormalRot_modifiedFrenetCurve`, `symmetryNormalRot_modifiedFrenetCurve_evolute`,
  `symmetryNormalRot_modifiedFrenetCurve_midpoint`,
  `symmetryNormalRot_modifiedFrenetCurve_at_symmetryParam`,
  `image_symmetryNormalRot_range_modifiedFrenetCurve`.

## Formalization notes

None.
-/

@[expose] public section

open InnerProductGeometry Set intervalIntegral
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2102_00832

section ModifiedFrenetSystem

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma contDiff_primitive_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {f : ℝ → E} (hf : ContDiff ℝ n f) (a : ℝ) :
    ContDiff ℝ (n + 1) (fun t ↦ ∫ s in a..t, f s) := by
  refine contDiff_succ_iff_deriv.mpr ⟨fun t ↦ ?_, by simp, ?_⟩
  · exact (hf.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt
  · have hd : deriv (fun t ↦ ∫ s in a..t, f s) = f :=
      funext fun t ↦ (hf.continuous.integral_hasStrictDerivAt a t).hasDerivAt.deriv
    rwa [hd]

private lemma eq_of_hasDerivAt_zero_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t₁ t₂ : ℝ) : f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t₁ t₂

/-- The canonical initial right-handed orthonormal frame $(e_0, e_1, e_2)$ in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def stdFrame3 : Fin 3 → ℝ³ := fun i ↦ EuclideanSpace.basisFun (Fin 3) ℝ i

lemma stdFrame3_def (i : Fin 3) : stdFrame3 i = EuclideanSpace.basisFun (Fin 3) ℝ i := rfl

/-- `stdFrame3` forms a right-handed orthonormal frame in $\mathbb{R}^3$. -/
theorem isRightHandedFrame3_stdFrame3 :
    IsRightHandedFrame3 (stdFrame3 0) (stdFrame3 1) (stdFrame3 2) :=
  isRightHandedFrame3_basisFun

/-- Bounded linear operator on triples `Fin 3 → ℝ³` encoding `frenetMatrix3 α β`. -/
noncomputable def frenetLinearGen (α β : ℝ) : (Fin 3 → ℝ³) →L[ℝ] (Fin 3 → ℝ³) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin 3, frenetMatrix3 α β i j • ContinuousLinearMap.proj (R := ℝ) j

lemma frenetLinearGen_def (α β : ℝ) :
    frenetLinearGen α β =
      ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin 3, frenetMatrix3 α β i j • ContinuousLinearMap.proj (R := ℝ) j := rfl

lemma frenetLinearGen_apply (α β : ℝ) (X : Fin 3 → ℝ³) (i : Fin 3) :
    frenetLinearGen α β X i = ∑ j : Fin 3, frenetMatrix3 α β i j • X j := by
  simp [frenetLinearGen_def]

@[simp, grind =] lemma frenetLinearGen_apply_zero (α β : ℝ) (X : Fin 3 → ℝ³) :
    frenetLinearGen α β X 0 = α • X 1 := by simp [frenetLinearGen_apply, Fin.sum_univ_three]

@[simp, grind =] lemma frenetLinearGen_apply_one (α β : ℝ) (X : Fin 3 → ℝ³) :
    frenetLinearGen α β X 1 = (-α) • X 0 + β • X 2 := by
  simp [frenetLinearGen_apply, Fin.sum_univ_three]

@[simp, grind =] lemma frenetLinearGen_apply_two (α β : ℝ) (X : Fin 3 → ℝ³) :
    frenetLinearGen α β X 2 = (-β) • X 1 := by simp [frenetLinearGen_apply, Fin.sum_univ_three]

/-- Time-dependent bounded linear generator of Tjaden's modified Frenet system at curvature
$\kappa$ and velocity profile $v : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def modifiedFrenetGen (κ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    (Fin 3 → ℝ³) →L[ℝ] (Fin 3 → ℝ³) :=
  frenetLinearGen (κ * v t) (κ / v t)

lemma modifiedFrenetGen_def (κ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    modifiedFrenetGen κ v t = frenetLinearGen (κ * v t) (κ / v t) := rfl

lemma modifiedFrenetGen_apply (κ : ℝ) (v : ℝ → ℝ) (t : ℝ) (X : Fin 3 → ℝ³) (i : Fin 3) :
    modifiedFrenetGen κ v t X i = ∑ j : Fin 3, frenetMatrix3 (κ * v t) (κ / v t) i j • X j := by
  rw [modifiedFrenetGen_def, frenetLinearGen_apply]

@[simp, grind =] lemma modifiedFrenetGen_apply_zero (κ : ℝ) (v : ℝ → ℝ) (t : ℝ) (X : Fin 3 → ℝ³) :
    modifiedFrenetGen κ v t X 0 = (κ * v t) • X 1 := by simp [modifiedFrenetGen_def]

@[simp, grind =] lemma modifiedFrenetGen_apply_one (κ : ℝ) (v : ℝ → ℝ) (t : ℝ) (X : Fin 3 → ℝ³) :
    modifiedFrenetGen κ v t X 1 = -(κ * v t) • X 0 + (κ / v t) • X 2 := by
  simp [modifiedFrenetGen_def, neg_smul]

@[simp, grind =] lemma modifiedFrenetGen_apply_two (κ : ℝ) (v : ℝ → ℝ) (t : ℝ) (X : Fin 3 → ℝ³) :
    modifiedFrenetGen κ v t X 2 = -(κ / v t) • X 1 := by simp [modifiedFrenetGen_def, neg_smul]

private lemma frenetLinearGen_eq_smul_add (α β : ℝ) :
    frenetLinearGen α β = α • frenetLinearGen 1 0 + β • frenetLinearGen 0 1 := by
  ext X i k; fin_cases i <;> simp [frenetLinearGen_apply, Fin.sum_univ_three]

/-- Smoothness of `modifiedFrenetGen κ v` for a $C^n$ strictly positive velocity profile `v`. -/
theorem contDiff_modifiedFrenetGen {n : WithTop ℕ∞} (κ : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ n v) (hpos : ∀ t, 0 < v t) :
    ContDiff ℝ n (modifiedFrenetGen κ v) := by
  have heq : modifiedFrenetGen κ v =
      fun t ↦ (κ * v t) • frenetLinearGen 1 0 + (κ / v t) • frenetLinearGen 0 1 :=
    funext fun t ↦ by rw [modifiedFrenetGen_def, frenetLinearGen_eq_smul_add]
  rw [heq]
  exact ((contDiff_const.mul hv).smul contDiff_const).add
    ((contDiff_const.div hv fun t ↦ (hpos t).ne').smul contDiff_const)

/-- Continuity of `modifiedFrenetGen κ v` for a continuous nonvanishing velocity profile `v`. -/
theorem continuous_modifiedFrenetGen (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) :
    Continuous (modifiedFrenetGen κ v) := by
  have heq : modifiedFrenetGen κ v =
      fun t ↦ (κ * v t) • frenetLinearGen 1 0 + (κ / v t) • frenetLinearGen 0 1 :=
    funext fun t ↦ by rw [modifiedFrenetGen_def, frenetLinearGen_eq_smul_add]
  rw [heq]
  exact ((continuous_const.mul hv).smul continuous_const).add
    ((continuous_const.div hv hne).smul continuous_const)

/-- Global solution $(T(t), N(t), B(t))$ on $\mathbb{R}$ of Tjaden's modified Frenet system with
initial triple `X₀` at parameter `t₀`, defined via `TauCeti.dysonSeriesLeft`. -/
noncomputable def modifiedFrenetFrame (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³)
    (t : ℝ) : Fin 3 → ℝ³ :=
  TauCeti.dysonSeriesLeft (fun s ↦ modifiedFrenetGen κ v (t₀ + s)) (t - t₀) X₀

lemma modifiedFrenetFrame_def (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    modifiedFrenetFrame κ v t₀ X₀ t =
      TauCeti.dysonSeriesLeft (fun s ↦ modifiedFrenetGen κ v (t₀ + s)) (t - t₀) X₀ := rfl

@[simp, grind =]
theorem modifiedFrenetFrame_self (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) :
    modifiedFrenetFrame κ v t₀ X₀ t₀ = X₀ := by simp [modifiedFrenetFrame_def]

/-- The moving frame `modifiedFrenetFrame κ v t₀ X₀` satisfies $X'(t) = M(t)(X(t))$ on
$\mathbb{R}$. -/
theorem hasDerivAt_modifiedFrenetFrame (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    HasDerivAt (modifiedFrenetFrame κ v t₀ X₀)
      (modifiedFrenetGen κ v t (modifiedFrenetFrame κ v t₀ X₀ t)) t := by
  have hM : Continuous fun s ↦ modifiedFrenetGen κ v (t₀ + s) :=
    (continuous_modifiedFrenetGen κ hv hne).comp (continuous_const.add continuous_id)
  have hcomp := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM X₀ (t - t₀)).comp_sub_const t t₀
  rwa [add_sub_cancel] at hcomp

/-- Continuity of `modifiedFrenetFrame κ v t₀ X₀` on $\mathbb{R}$. -/
theorem continuous_modifiedFrenetFrame (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) :
    Continuous (modifiedFrenetFrame κ v t₀ X₀) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_modifiedFrenetFrame κ hv hne t₀ X₀ t).continuousAt

/-- First equation of Tjaden's modified Frenet system: $\dot{T}(t) = (\kappa v(t)) N(t)$. -/
theorem hasDerivAt_modifiedFrenetFrame_zero (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    HasDerivAt (fun s ↦ modifiedFrenetFrame κ v t₀ X₀ s 0)
      ((κ * v t) • modifiedFrenetFrame κ v t₀ X₀ t 1) t := by
  simpa using hasDerivAt_pi.mp (hasDerivAt_modifiedFrenetFrame κ hv hne t₀ X₀ t) 0

/-- Second equation of Tjaden's modified Frenet system:
$\dot{N}(t) = -(\kappa v(t)) T(t) + (\kappa / v(t)) B(t)$. -/
theorem hasDerivAt_modifiedFrenetFrame_one (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    HasDerivAt (fun s ↦ modifiedFrenetFrame κ v t₀ X₀ s 1)
      (-(κ * v t) • modifiedFrenetFrame κ v t₀ X₀ t 0 +
        (κ / v t) • modifiedFrenetFrame κ v t₀ X₀ t 2) t := by
  simpa using hasDerivAt_pi.mp (hasDerivAt_modifiedFrenetFrame κ hv hne t₀ X₀ t) 1

/-- Third equation of Tjaden's modified Frenet system: $\dot{B}(t) = -(\kappa / v(t)) N(t)$. -/
theorem hasDerivAt_modifiedFrenetFrame_two (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    HasDerivAt (fun s ↦ modifiedFrenetFrame κ v t₀ X₀ s 2)
      (-(κ / v t) • modifiedFrenetFrame κ v t₀ X₀ t 1) t := by
  simpa using hasDerivAt_pi.mp (hasDerivAt_modifiedFrenetFrame κ hv hne t₀ X₀ t) 2

/-- Global uniqueness on $\mathbb{R}$ for solutions of Tjaden's modified Frenet system. -/
theorem eq_modifiedFrenetFrame_of_hasDerivAt (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) {Y : ℝ → Fin 3 → ℝ³}
    (hY0 : ∀ t, HasDerivAt (fun s ↦ Y s 0) ((κ * v t) • Y t 1) t)
    (hY1 : ∀ t, HasDerivAt (fun s ↦ Y s 1) (-(κ * v t) • Y t 0 + (κ / v t) • Y t 2) t)
    (hY2 : ∀ t, HasDerivAt (fun s ↦ Y s 2) (-(κ / v t) • Y t 1) t) (t₀ t : ℝ) :
    Y t = modifiedFrenetFrame κ v t₀ (Y t₀) t := by
  have hM : Continuous fun s ↦ modifiedFrenetGen κ v (t₀ + s) :=
    (continuous_modifiedFrenetGen κ hv hne).comp (continuous_const.add continuous_id)
  have hY : ∀ r, HasDerivAt Y (modifiedFrenetGen κ v r (Y r)) r := fun r ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using hY0 r
    · simpa using hY1 r
    · simpa using hY2 r
  have hshift : ∀ s, HasDerivAt (fun u ↦ Y (t₀ + u))
      (modifiedFrenetGen κ v (t₀ + s) (Y (t₀ + s))) s := fun s ↦
    (hY (t₀ + s)).comp_const_add t₀ s
  simpa [modifiedFrenetFrame_def, add_sub_cancel] using
    TauCeti.eq_dysonSeriesLeft_apply hM hshift (t - t₀)

/-- Changing the basepoint of `modifiedFrenetFrame`: starting at `(t₁, X(t₁))` recovers `X(t)`. -/
theorem modifiedFrenetFrame_trans (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ t₁ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    modifiedFrenetFrame κ v t₁ (modifiedFrenetFrame κ v t₀ X₀ t₁) t =
      modifiedFrenetFrame κ v t₀ X₀ t :=
  (eq_modifiedFrenetFrame_of_hasDerivAt κ hv hne
    (hasDerivAt_modifiedFrenetFrame_zero κ hv hne t₀ X₀)
    (hasDerivAt_modifiedFrenetFrame_one κ hv hne t₀ X₀)
    (hasDerivAt_modifiedFrenetFrame_two κ hv hne t₀ X₀) t₁ t).symm

/-- Equivariance of `modifiedFrenetFrame` under ambient continuous linear maps on $\mathbb{R}^3$. -/
theorem map_modifiedFrenetFrame (L : ℝ³ →L[ℝ] ℝ³) (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) (i : Fin 3) :
    L (modifiedFrenetFrame κ v t₀ X₀ t i) =
      modifiedFrenetFrame κ v t₀ (fun j ↦ L (X₀ j)) t i := by
  let Lpi : (Fin 3 → ℝ³) →L[ℝ] (Fin 3 → ℝ³) :=
    ContinuousLinearMap.pi fun j ↦ L.comp (ContinuousLinearMap.proj (R := ℝ) j)
  let Y : ℝ → Fin 3 → ℝ³ := fun s ↦ Lpi (modifiedFrenetFrame κ v t₀ X₀ s)
  have hYd : ∀ s, HasDerivAt Y (Lpi (modifiedFrenetGen κ v s
      (modifiedFrenetFrame κ v t₀ X₀ s))) s := fun s ↦
    Lpi.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_modifiedFrenetFrame κ hv hne t₀ X₀ s)
  have hY0 : ∀ s, HasDerivAt (fun r ↦ Y r 0) ((κ * v s) • Y s 1) s := fun s ↦ by
    simpa [Y, Lpi, map_smul] using hasDerivAt_pi.mp (hYd s) 0
  have hY1 : ∀ s, HasDerivAt (fun r ↦ Y r 1) (-(κ * v s) • Y s 0 + (κ / v s) • Y s 2) s :=
    fun s ↦ by simpa [Y, Lpi, map_add, map_neg, map_smul] using hasDerivAt_pi.mp (hYd s) 1
  have hY2 : ∀ s, HasDerivAt (fun r ↦ Y r 2) (-(κ / v s) • Y s 1) s := fun s ↦ by
    simpa [Y, Lpi, map_neg, map_smul] using hasDerivAt_pi.mp (hYd s) 2
  simpa [Y, Lpi, modifiedFrenetFrame_self] using
    congrFun (eq_modifiedFrenetFrame_of_hasDerivAt κ hv hne hY0 hY1 hY2 t₀ t) i

/-- If $v$ is $C^n$ ($n \in \mathbb{N}$) and strictly positive, then
`modifiedFrenetFrame κ v t₀ X₀` is $C^{n + 1}$. -/
theorem contDiff_modifiedFrenetFrame_succ {n : ℕ} (κ : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ n v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) :
    ContDiff ℝ (n + 1) (modifiedFrenetFrame κ v t₀ X₀) := by
  have hgen : ContDiff ℝ n (fun s ↦ modifiedFrenetGen κ v (t₀ + s)) :=
    (contDiff_modifiedFrenetGen κ hv hpos).comp (contDiff_const.add contDiff_id)
  exact ((TauCeti.contDiff_dysonSeriesLeft hgen).comp
    (contDiff_id.sub contDiff_const)).clm_apply contDiff_const

/-- If $v$ is $C^\infty$ and strictly positive, then `modifiedFrenetFrame κ v t₀ X₀` is
$C^\infty$. -/
theorem contDiff_top_modifiedFrenetFrame (κ : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) :
    ContDiff ℝ ∞ (modifiedFrenetFrame κ v t₀ X₀) := by
  rw [contDiff_infty]; intro n
  exact (contDiff_modifiedFrenetFrame_succ (n := n) κ (hv.of_le (by simp)) hpos t₀ X₀).of_le
    (by exact_mod_cast Nat.le_succ n)

private lemma sum_inner_modifiedFrenetFrame_eq (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) (u w : ℝ³) :
    ∑ i : Fin 3, ⟪modifiedFrenetFrame κ v t₀ X₀ t i, u⟫ *
        ⟪modifiedFrenetFrame κ v t₀ X₀ t i, w⟫ = ∑ i : Fin 3, ⟪X₀ i, u⟫ * ⟪X₀ i, w⟫ := by
  let X := modifiedFrenetFrame κ v t₀ X₀
  let φ : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, ⟪X s i, u⟫ * ⟪X s i, w⟫
  have hφ : ∀ s, HasDerivAt φ 0 s := fun s ↦ by
    have hd0 := hasDerivAt_modifiedFrenetFrame_zero κ hv hne t₀ X₀ s
    have hd1 := hasDerivAt_modifiedFrenetFrame_one κ hv hne t₀ X₀ s
    have hd2 := hasDerivAt_modifiedFrenetFrame_two κ hv hne t₀ X₀ s
    have hsum : φ = fun r ↦ ⟪X r 0, u⟫ * ⟪X r 0, w⟫ +
        ⟪X r 1, u⟫ * ⟪X r 1, w⟫ + ⟪X r 2, u⟫ * ⟪X r 2, w⟫ := by
      ext r; simp [φ, Fin.sum_univ_three, add_assoc]
    rw [hsum]
    refine ((((hd0.inner ℝ (hasDerivAt_const s u)).mul (hd0.inner ℝ (hasDerivAt_const s w))).add
      ((hd1.inner ℝ (hasDerivAt_const s u)).mul (hd1.inner ℝ (hasDerivAt_const s w)))).add
      ((hd2.inner ℝ (hasDerivAt_const s u)).mul (hd2.inner ℝ (hasDerivAt_const s w)))).congr_deriv
      ?_
    simp only [inner_zero_right, inner_add_left, real_inner_smul_left]; ring
  simpa [φ, X] using eq_of_hasDerivAt_zero_all hφ t t₀

private lemma tripleProduct3_modifiedFrenetFrame_eq (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    tripleProduct3 (modifiedFrenetFrame κ v t₀ X₀ t 0)
      (modifiedFrenetFrame κ v t₀ X₀ t 1) (modifiedFrenetFrame κ v t₀ X₀ t 2) =
    tripleProduct3 (X₀ 0) (X₀ 1) (X₀ 2) := by
  let X := modifiedFrenetFrame κ v t₀ X₀
  let ψ : ℝ → ℝ := fun s ↦ ⟪X s 0, cross3 (X s 1) (X s 2)⟫
  have hψ : ∀ s, HasDerivAt ψ 0 s := fun s ↦ by
    have htr := (hasDerivAt_modifiedFrenetFrame_zero κ hv hne t₀ X₀ s).inner ℝ
      (hasDerivAt_cross3 (hasDerivAt_modifiedFrenetFrame_one κ hv hne t₀ X₀ s)
        (hasDerivAt_modifiedFrenetFrame_two κ hv hne t₀ X₀ s))
    change HasDerivAt ψ _ s at htr
    refine htr.congr_deriv ?_
    rw [cross3_add_left]
    simp only [neg_smul, cross3_neg_left, cross3_neg_right, cross3_smul_left, cross3_smul_right,
      cross3_self, smul_zero, add_zero, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, inner_self_cross3, mul_zero, neg_zero]
  simpa [ψ, X, ← tripleProduct3_def] using eq_of_hasDerivAt_zero_all hψ t t₀

/-- Global preservation of right-handed orthonormality: if $(X_0(0), X_0(1), X_0(2))$ is a
right-handed orthonormal frame (`IsRightHandedFrame3`), then
`modifiedFrenetFrame κ v t₀ X₀ t` remains a right-handed orthonormal frame for all
$t \in \mathbb{R}$. -/
theorem isRightHandedFrame3_modifiedFrenetFrame (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    IsRightHandedFrame3 (modifiedFrenetFrame κ v t₀ X₀ t 0)
      (modifiedFrenetFrame κ v t₀ X₀ t 1) (modifiedFrenetFrame κ v t₀ X₀ t 2) := by
  let X := modifiedFrenetFrame κ v t₀ X₀ t
  have hparseval : ∀ u w : ℝ³, ∑ i : Fin 3, ⟪X i, u⟫ * ⟪X i, w⟫ = ⟪u, w⟫ := fun u w ↦ by
    rw [sum_inner_modifiedFrenetFrame_eq κ hv hne t₀ X₀ t u w, Fin.sum_univ_three]
    have hinner := congrArg (fun z ↦ ⟪z, w⟫) (hX₀.eq_inner_smul_add u)
    simp only [inner_add_left, real_inner_smul_left] at hinner; exact hinner.symm
  have hnorm_le : ∀ i : Fin 3, ‖X i‖ ^ 2 ≤ 1 := fun i ↦ by
    by_cases hXi : X i = 0
    · simp [hXi]
    · have hp := hparseval (X i) (X i)
      rw [real_inner_self_eq_norm_sq] at hp
      have hle : ⟪X i, X i⟫ * ⟪X i, X i⟫ ≤ ∑ j : Fin 3, ⟪X j, X i⟫ * ⟪X j, X i⟫ :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ⟪X j, X i⟫) (Finset.mem_univ i)
      rw [hp, real_inner_self_eq_norm_sq] at hle
      have hpos : 0 < ‖X i‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hXi)
      nlinarith
  have htrace : ∑ i : Fin 3, ‖X i‖ ^ 2 = 3 := by
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    have h1 : ∀ i : Fin 3, ‖X i‖ ^ 2 = ∑ k : Fin 3, ⟪X i, e k⟫ ^ 2 := fun i ↦ by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm, EuclideanSpace.basisFun_inner, Real.norm_eq_abs, sq_abs]
    simp_rw [h1, sq]; rw [Finset.sum_comm]
    have h2 : ∀ k : Fin 3, ∑ i : Fin 3, ⟪X i, e k⟫ * ⟪X i, e k⟫ = 1 := fun k ↦ by
      rw [hparseval (e k) (e k), real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]
    simp [h2]
  have hsum3 : ‖X 0‖ ^ 2 + ‖X 1‖ ^ 2 + ‖X 2‖ ^ 2 = 3 := by
    simpa [Fin.sum_univ_three, add_assoc] using htrace
  have hn0_sq : ‖X 0‖ ^ 2 = 1 := by linarith [hnorm_le 0, hnorm_le 1, hnorm_le 2]
  have hn1_sq : ‖X 1‖ ^ 2 = 1 := by linarith [hnorm_le 0, hnorm_le 1, hnorm_le 2]
  have hn2_sq : ‖X 2‖ ^ 2 = 1 := by linarith [hnorm_le 0, hnorm_le 1, hnorm_le 2]
  have hn0 : ‖X 0‖ = 1 := by nlinarith [norm_nonneg (X 0)]
  have hn1 : ‖X 1‖ = 1 := by nlinarith [norm_nonneg (X 1)]
  have hp0 := hparseval (X 0) (X 0)
  rw [Fin.sum_univ_three, real_inner_self_eq_norm_sq, hn0_sq] at hp0
  have h01 : ⟪X 0, X 1⟫ = 0 := by
    rw [real_inner_comm]; nlinarith [sq_nonneg ⟪X 1, X 0⟫, sq_nonneg ⟪X 2, X 0⟫]
  have htri : tripleProduct3 (X 0) (X 1) (X 2) = 1 := by
    rw [tripleProduct3_modifiedFrenetFrame_eq κ hv hne t₀ X₀ t, hX₀.tripleProduct3_eq_one]
  have hcr_norm : ‖cross3 (X 0) (X 1)‖ = 1 := by
    rw [norm_cross3_of_inner_eq_zero h01, hn0, hn1, mul_one]
  have hinner_b : ⟪X 2, cross3 (X 0) (X 1)⟫ = 1 := by
    rw [real_inner_comm, ← tripleProduct3_eq_inner_cross3_left, htri]
  have hsub_sq : ‖X 2 - cross3 (X 0) (X 1)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hn2_sq, hcr_norm, one_pow, hinner_b]; ring
  rw [isRightHandedFrame3_iff]
  exact ⟨hn0, hn1, h01, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))⟩

/-! ### Integrated Space Curve and Classical Frenet–Serret Invariants -/

/-- The integrated space curve $c(t) = c_0 + \int_{t_0}^t v(s) T(s)\,ds$ in $\mathbb{R}^3$. -/
noncomputable def modifiedFrenetCurve (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (c₀ : ℝ³)
    (X₀ : Fin 3 → ℝ³) (t : ℝ) : ℝ³ :=
  c₀ + ∫ s in t₀..t, v s • modifiedFrenetFrame κ v t₀ X₀ s 0

lemma modifiedFrenetCurve_def (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (c₀ : ℝ³)
    (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    modifiedFrenetCurve κ v t₀ c₀ X₀ t =
      c₀ + ∫ s in t₀..t, v s • modifiedFrenetFrame κ v t₀ X₀ s 0 := rfl

@[simp, grind =]
theorem modifiedFrenetCurve_self (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (c₀ : ℝ³) (X₀ : Fin 3 → ℝ³) :
    modifiedFrenetCurve κ v t₀ c₀ X₀ t₀ = c₀ := by simp [modifiedFrenetCurve_def]

/-- Canonical specialization starting at $t_0 = 0$, $c_0 = 0$, and `stdFrame3`. -/
noncomputable def canonicalAutoevoluteCurve (κ : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ³ :=
  modifiedFrenetCurve κ v 0 0 stdFrame3 t

lemma canonicalAutoevoluteCurve_def (κ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    canonicalAutoevoluteCurve κ v t = modifiedFrenetCurve κ v 0 0 stdFrame3 t := rfl

@[simp, grind =]
theorem canonicalAutoevoluteCurve_zero (κ : ℝ) (v : ℝ → ℝ) :
    canonicalAutoevoluteCurve κ v 0 = 0 := by simp [canonicalAutoevoluteCurve_def]

/-- First derivative (`HasDerivAt`) of `modifiedFrenetCurve`: $\dot{c}(t) = v(t) T(t)$. -/
theorem hasDerivAt_modifiedFrenetCurve (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (c₀ : ℝ³)
    (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    HasDerivAt (modifiedFrenetCurve κ v t₀ c₀ X₀)
      (v t • modifiedFrenetFrame κ v t₀ X₀ t 0) t := by
  have hcont : Continuous fun s ↦ v s • modifiedFrenetFrame κ v t₀ X₀ s 0 :=
    hv.smul ((continuous_apply 0).comp (continuous_modifiedFrenetFrame κ hv hne t₀ X₀))
  exact (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add c₀

/-- Velocity formula (`deriv` form) for `modifiedFrenetCurve`: $c'(t) = v(t) T(t)$. -/
theorem deriv_modifiedFrenetCurve (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (c₀ : ℝ³)
    (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    deriv (modifiedFrenetCurve κ v t₀ c₀ X₀) t = v t • modifiedFrenetFrame κ v t₀ X₀ t 0 :=
  (hasDerivAt_modifiedFrenetCurve κ hv hne t₀ c₀ X₀ t).deriv

/-- Changing the basepoint of `modifiedFrenetCurve` from `t₀` to `t₁` preserves the curve. -/
theorem modifiedFrenetCurve_trans (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ t₁ : ℝ) (c₀ : ℝ³)
    (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    modifiedFrenetCurve κ v t₁ (modifiedFrenetCurve κ v t₀ c₀ X₀ t₁)
        (modifiedFrenetFrame κ v t₀ X₀ t₁) t =
      modifiedFrenetCurve κ v t₀ c₀ X₀ t := by
  let c₁ := modifiedFrenetCurve κ v t₁ (modifiedFrenetCurve κ v t₀ c₀ X₀ t₁)
    (modifiedFrenetFrame κ v t₀ X₀ t₁)
  let c₂ := modifiedFrenetCurve κ v t₀ c₀ X₀
  have hdiff : ∀ s, HasDerivAt (fun r ↦ c₁ r - c₂ r) 0 s := fun s ↦ by
    refine ((hasDerivAt_modifiedFrenetCurve κ hv hne t₁ (c₂ t₁)
      (modifiedFrenetFrame κ v t₀ X₀ t₁) s).sub
      (hasDerivAt_modifiedFrenetCurve κ hv hne t₀ c₀ X₀ s)).congr_deriv ?_
    rw [modifiedFrenetFrame_trans κ hv hne t₀ t₁ X₀ s, sub_self]
  exact sub_eq_zero.mp ((eq_of_hasDerivAt_zero_all hdiff t t₁).trans (by simp [c₁, c₂]))

/-- If $v$ is $C^n$ ($n \in \mathbb{N}$) and strictly positive, then
`modifiedFrenetCurve κ v t₀ c₀ X₀` is $C^{n + 1}$. -/
theorem contDiff_modifiedFrenetCurve_succ {n : ℕ} (κ : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ n v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) (X₀ : Fin 3 → ℝ³) :
    ContDiff ℝ (n + 1) (modifiedFrenetCurve κ v t₀ c₀ X₀) := by
  have hT : ContDiff ℝ n (fun s ↦ modifiedFrenetFrame κ v t₀ X₀ s 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).contDiff.comp
      (contDiff_modifiedFrenetFrame_succ κ hv hpos t₀ X₀)).of_le (by exact_mod_cast Nat.le_succ n)
  exact contDiff_const.add (contDiff_primitive_of_contDiff (hv.smul hT) t₀)

/-- If $v$ is $C^\infty$ and strictly positive, then `modifiedFrenetCurve κ v t₀ c₀ X₀` is
$C^\infty$. -/
theorem contDiff_top_modifiedFrenetCurve (κ : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) (X₀ : Fin 3 → ℝ³) :
    ContDiff ℝ ∞ (modifiedFrenetCurve κ v t₀ c₀ X₀) := by
  rw [contDiff_infty]; intro n
  exact (contDiff_modifiedFrenetCurve_succ (n := n) κ (hv.of_le (by simp)) hpos t₀ c₀ X₀).of_le
    (by exact_mod_cast Nat.le_succ n)

/-- Speed identity $|\dot{c}(t)| = v(t)$ for strictly positive $v$. -/
theorem norm_deriv_modifiedFrenetCurve (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    ‖deriv (modifiedFrenetCurve κ v t₀ c₀ X₀) t‖ = v t := by
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hf := isRightHandedFrame3_modifiedFrenetFrame κ hv hne t₀ hX₀ t
  rw [deriv_modifiedFrenetCurve κ hv hne t₀ c₀ X₀ t, norm_smul, hf.norm_t, mul_one,
    Real.norm_of_nonneg (hpos t).le]

/-- Regularity $\dot{c}(t) \neq 0$ everywhere for strictly positive $v$. -/
theorem deriv_modifiedFrenetCurve_ne_zero (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    deriv (modifiedFrenetCurve κ v t₀ c₀ X₀) t ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_deriv_modifiedFrenetCurve κ hv hpos t₀ c₀ hX₀ t]
  exact (hpos t).ne'

/-- `curveTangent` of `modifiedFrenetCurve` equals $T(t)$. -/
theorem curveTangent_modifiedFrenetCurve (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    curveTangent (modifiedFrenetCurve κ v t₀ c₀ X₀) t = modifiedFrenetFrame κ v t₀ X₀ t 0 := by
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  rw [curveTangent_def, norm_deriv_modifiedFrenetCurve κ hv hpos t₀ c₀ hX₀ t,
    deriv_modifiedFrenetCurve κ hv hne t₀ c₀ X₀ t, smul_smul, inv_mul_cancel₀ (hpos t).ne',
    one_smul]

/-- Second derivative (`HasDerivAt`) of `modifiedFrenetCurve`:
$\ddot{c}(t) = \dot{v}(t) T(t) + (\kappa v(t)^2) N(t)$. -/
theorem hasDerivAt_deriv_modifiedFrenetCurve (κ : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³)
    (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    HasDerivAt (deriv (modifiedFrenetCurve κ v t₀ c₀ X₀))
      (deriv v t • modifiedFrenetFrame κ v t₀ X₀ t 0 +
        (κ * v t ^ 2) • modifiedFrenetFrame κ v t₀ X₀ t 1) t := by
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hd_eq : deriv (modifiedFrenetCurve κ v t₀ c₀ X₀) =
      fun s ↦ v s • modifiedFrenetFrame κ v t₀ X₀ s 0 :=
    funext fun s ↦ deriv_modifiedFrenetCurve κ hv.continuous hne t₀ c₀ X₀ s
  rw [hd_eq]
  refine ((hv.differentiable one_ne_zero t).hasDerivAt.smul
    (hasDerivAt_modifiedFrenetFrame_zero κ hv.continuous hne t₀ X₀ t)).congr_deriv ?_
  rw [smul_smul, add_comm]; congr 2; ring

/-- Second derivative formula (`deriv`) for `modifiedFrenetCurve`. -/
theorem deriv_deriv_modifiedFrenetCurve (κ : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³)
    (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    deriv (deriv (modifiedFrenetCurve κ v t₀ c₀ X₀)) t =
      deriv v t • modifiedFrenetFrame κ v t₀ X₀ t 0 +
        (κ * v t ^ 2) • modifiedFrenetFrame κ v t₀ X₀ t 1 :=
  (hasDerivAt_deriv_modifiedFrenetCurve κ hv hpos t₀ c₀ X₀ t).deriv

/-- Normal acceleration `curveNormalAccel` of `modifiedFrenetCurve`:
$(\ddot{c}(t))^\perp = (\kappa v(t)^2) N(t)$. -/
theorem curveNormalAccel_modifiedFrenetCurve (κ : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    curveNormalAccel (modifiedFrenetCurve κ v t₀ c₀ X₀) t =
      (κ * v t ^ 2) • modifiedFrenetFrame κ v t₀ X₀ t 1 := by
  have hvt : 0 < v t := hpos t
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hf := isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hne t₀ hX₀ t
  rw [curveNormalAccel_def, norm_deriv_modifiedFrenetCurve κ hv.continuous hpos t₀ c₀ hX₀ t,
    deriv_deriv_modifiedFrenetCurve κ hv hpos t₀ c₀ X₀ t,
    deriv_modifiedFrenetCurve κ hv.continuous hne t₀ c₀ X₀ t,
    inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hf.inner_t_t, hf.inner_n_t,
    mul_one, mul_zero, mul_zero, add_zero, smul_smul, smul_smul]
  have hcoef : ((v t ^ 2)⁻¹ * (deriv v t * v t)) * v t = deriv v t := by field_simp [hvt.ne']
  rw [hcoef, add_sub_cancel_left]

/-- Nonvanishing normal acceleration for $\kappa > 0$ and strictly positive $C^1$ velocity $v$. -/
theorem curveNormalAccel_modifiedFrenetCurve_ne_zero {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    curveNormalAccel (modifiedFrenetCurve κ v t₀ c₀ X₀) t ≠ 0 := by
  have hvt : 0 < v t := hpos t
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hf := isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hne t₀ hX₀ t
  rw [← norm_ne_zero_iff, curveNormalAccel_modifiedFrenetCurve κ hv hpos t₀ c₀ hX₀ t,
    norm_smul, hf.norm_n, mul_one, Real.norm_of_nonneg (by positivity)]
  positivity

/-- **Constant curvature**: for $\kappa > 0$ and strictly positive $C^1$ velocity $v$,
`modifiedFrenetCurve` has constant Frenet curvature $\kappa$ everywhere on $\mathbb{R}$. -/
theorem frenetCurvature_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    frenetCurvature (modifiedFrenetCurve κ v t₀ c₀ X₀) t = κ := by
  have hvt : 0 < v t := hpos t
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hf := isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hne t₀ hX₀ t
  rw [frenetCurvature_def, norm_deriv_modifiedFrenetCurve κ hv.continuous hpos t₀ c₀ hX₀ t,
    curveNormalAccel_modifiedFrenetCurve κ hv hpos t₀ c₀ hX₀ t,
    norm_smul, hf.norm_n, mul_one, Real.norm_of_nonneg (by positivity)]
  field_simp [hvt.ne']

/-- `principalNormal` of `modifiedFrenetCurve` equals $N(t)$ for $\kappa > 0$. -/
theorem principalNormal_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    principalNormal (modifiedFrenetCurve κ v t₀ c₀ X₀) t =
      modifiedFrenetFrame κ v t₀ X₀ t 1 := by
  have hvt : 0 < v t := hpos t
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hf := isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hne t₀ hX₀ t
  rw [principalNormal_def, curveNormalAccel_modifiedFrenetCurve κ hv hpos t₀ c₀ hX₀ t,
    norm_smul, hf.norm_n, mul_one, Real.norm_of_nonneg (by positivity), smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- `curveBinormal` of `modifiedFrenetCurve` equals $B(t)$ for $\kappa > 0$. -/
theorem curveBinormal_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    curveBinormal (modifiedFrenetCurve κ v t₀ c₀ X₀) t = modifiedFrenetFrame κ v t₀ X₀ t 2 := by
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hf := isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hne t₀ hX₀ t
  rw [curveBinormal_eq_cross3, curveTangent_modifiedFrenetCurve κ hv.continuous hpos t₀ c₀ hX₀ t,
    principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t, hf.cross3_t_n]

/-- **Torsion formula**: for $\kappa > 0$ and strictly positive $C^1$ velocity $v$,
`modifiedFrenetCurve` has Frenet torsion $\tau(t) = \kappa / v(t)^2$ everywhere on $\mathbb{R}$. -/
theorem frenetTorsion_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    frenetTorsion (modifiedFrenetCurve κ v t₀ c₀ X₀) t = κ / v t ^ 2 := by
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hf := isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hne t₀ hX₀ t
  have hB_eq : curveBinormal (modifiedFrenetCurve κ v t₀ c₀ X₀) =
      fun s ↦ modifiedFrenetFrame κ v t₀ X₀ s 2 :=
    funext fun s ↦ curveBinormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ s
  have hB_deriv : deriv (curveBinormal (modifiedFrenetCurve κ v t₀ c₀ X₀)) t =
      -(κ / v t) • modifiedFrenetFrame κ v t₀ X₀ t 1 := by
    rw [hB_eq]; exact (hasDerivAt_modifiedFrenetFrame_two κ hv.continuous hne t₀ X₀ t).deriv
  rw [frenetTorsion_def, norm_deriv_modifiedFrenetCurve κ hv.continuous hpos t₀ c₀ hX₀ t,
    hB_deriv, principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t,
    real_inner_smul_left, hf.inner_n_n, mul_one]
  have hv0 : v t ≠ 0 := (hpos t).ne'; field_simp [hv0]

end ModifiedFrenetSystem

/-! ### Autoevolute Velocity Profiles and Explicit Fourier Families -/

section VelocityProfiles

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The $n$-th symmetry parameter $t_n^* = \pi / 2 + n \pi$ ($n \in \mathbb{Z}$). -/
noncomputable def symmetryParam (n : ℤ) : ℝ := Real.pi / 2 + n * Real.pi

lemma symmetryParam_def (n : ℤ) : symmetryParam n = Real.pi / 2 + n * Real.pi := rfl

@[simp, grind =] lemma symmetryParam_zero : symmetryParam 0 = Real.pi / 2 := by
  simp [symmetryParam_def]

lemma symmetryParam_succ (n : ℤ) : symmetryParam (n + 1) = symmetryParam n + Real.pi := by
  rw [symmetryParam_def, symmetryParam_def]; push_cast; ring

/-- An **autoevolute velocity profile** $v : \mathbb{R} \to \mathbb{R}$ is $C^\infty$, strictly
positive, $2\pi$-periodic, satisfies $v(t + \pi) = v(t)^{-1}$, and is even about $\pi / 2$. -/
def IsAutoevoluteVelocity (v : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ (∀ t, 0 < v t) ∧ Function.Periodic v (2 * Real.pi) ∧
    (∀ t, v (t + Real.pi) = (v t)⁻¹) ∧ ∀ u, v (Real.pi / 2 - u) = v (Real.pi / 2 + u)

lemma isAutoevoluteVelocity_def (v : ℝ → ℝ) :
    IsAutoevoluteVelocity v ↔
      ContDiff ℝ ∞ v ∧ (∀ t, 0 < v t) ∧ Function.Periodic v (2 * Real.pi) ∧
        (∀ t, v (t + Real.pi) = (v t)⁻¹) ∧ ∀ u, v (Real.pi / 2 - u) = v (Real.pi / 2 + u) :=
  Iff.rfl

@[simp, grind =] lemma isAutoevoluteVelocity_iff (v : ℝ → ℝ) :
    IsAutoevoluteVelocity v ↔
      ContDiff ℝ ∞ v ∧ (∀ t, 0 < v t) ∧ Function.Periodic v (2 * Real.pi) ∧
        (∀ t, v (t + Real.pi) = (v t)⁻¹) ∧ ∀ u, v (Real.pi / 2 - u) = v (Real.pi / 2 + u) :=
  Iff.rfl

namespace IsAutoevoluteVelocity

theorem contDiff_top {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) : ContDiff ℝ ∞ v := hv.1
theorem contDiff_coe {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) (n : ℕ∞) :
    ContDiff ℝ n v := hv.1.of_le (by simp)
theorem contDiff_one {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) : ContDiff ℝ 1 v :=
  hv.1.of_le (by simp)
theorem continuous {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) : Continuous v := hv.1.continuous
theorem pos {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) (t : ℝ) : 0 < v t := hv.2.1 t
theorem ne_zero {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) (t : ℝ) : v t ≠ 0 := (hv.pos t).ne'
theorem periodic {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) :
    Function.Periodic v (2 * Real.pi) := hv.2.2.1
theorem add_pi {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) (t : ℝ) :
    v (t + Real.pi) = (v t)⁻¹ := hv.2.2.2.1 t
theorem sub_pi {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) (t : ℝ) :
    v (t - Real.pi) = (v t)⁻¹ := by
  have h := congrArg Inv.inv (hv.add_pi (t - Real.pi))
  simpa [sub_add_cancel] using h.symm
theorem even_pi_div_two {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) (u : ℝ) :
    v (Real.pi / 2 - u) = v (Real.pi / 2 + u) := hv.2.2.2.2 u

/-- **Evenness relative to all symmetry parameters**: $v(t_n^* - u) = v(t_n^* + u)$ for every
$n \in \mathbb{Z}$ and $u \in \mathbb{R}$. -/
theorem even_at_symmetryParam {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v) (n : ℤ) (u : ℝ) :
    v (symmetryParam n - u) = v (symmetryParam n + u) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : symmetryParam (k + k) - u = (Real.pi / 2 - u) + k * (2 * Real.pi) := by
      rw [symmetryParam_def]; push_cast; ring
    have h2 : symmetryParam (k + k) + u = (Real.pi / 2 + u) + k * (2 * Real.pi) := by
      rw [symmetryParam_def]; push_cast; ring
    rw [h1, h2, hv.periodic.int_mul k, hv.periodic.int_mul k, hv.even_pi_div_two]
  · have h1 : symmetryParam (2 * k + 1) - u =
        ((Real.pi / 2 - u) + Real.pi) + k * (2 * Real.pi) := by
      rw [symmetryParam_def]; push_cast; ring
    have h2 : symmetryParam (2 * k + 1) + u =
        ((Real.pi / 2 + u) + Real.pi) + k * (2 * Real.pi) := by
      rw [symmetryParam_def]; push_cast; ring
    rw [h1, h2, hv.periodic.int_mul k, hv.periodic.int_mul k, hv.add_pi, hv.add_pi,
      hv.even_pi_div_two]

end IsAutoevoluteVelocity

/-- **Evenness of Frenet torsion at all symmetry parameters**: $\tau(t_n^* - u) = \tau(t_n^* + u)$
for all $n \in \mathbb{Z}$ and $u \in \mathbb{R}$. -/
theorem frenetTorsion_modifiedFrenetCurve_even_at_symmetryParam {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (n : ℤ) (u : ℝ) :
    frenetTorsion (modifiedFrenetCurve κ v t₀ c₀ X₀) (symmetryParam n - u) =
      frenetTorsion (modifiedFrenetCurve κ v t₀ c₀ X₀) (symmetryParam n + u) := by
  rw [frenetTorsion_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀,
    frenetTorsion_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀,
    hv.even_at_symmetryParam n u]

/-- **Half-period torsion product**: $\tau(t + \pi) \tau(t) = \kappa^2$ when
$v(t + \pi) = v(t)^{-1}$. -/
theorem frenetTorsion_modifiedFrenetCurve_mul_add_pi {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    frenetTorsion (modifiedFrenetCurve κ v t₀ c₀ X₀) (t + Real.pi) *
        frenetTorsion (modifiedFrenetCurve κ v t₀ c₀ X₀) t = κ ^ 2 := by
  rw [frenetTorsion_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀,
    frenetTorsion_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀, hrecip t]
  have hv0 : v t ≠ 0 := (hpos t).ne'; field_simp [hv0]

/-- Two-parameter odd-harmonic Fourier profile $h(t) = a (\sin t + b_3 \sin(3 t))$. -/
noncomputable def fourierProfile (a b₃ t : ℝ) : ℝ := a * (Real.sin t + b₃ * Real.sin (3 * t))

lemma fourierProfile_def (a b₃ t : ℝ) :
    fourierProfile a b₃ t = a * (Real.sin t + b₃ * Real.sin (3 * t)) := rfl

theorem contDiff_fourierProfile (a b₃ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fourierProfile a b₃) := by
  rw [funext (fourierProfile_def a b₃)]
  exact contDiff_const.mul (Real.contDiff_sin.add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))

@[simp, grind =]
theorem fourierProfile_add_pi (a b₃ t : ℝ) :
    fourierProfile a b₃ (t + Real.pi) = -fourierProfile a b₃ t := by
  rw [fourierProfile_def, fourierProfile_def, Real.sin_add_pi]
  have h3 : 3 * (t + Real.pi) = (3 * t + Real.pi) + 2 * Real.pi := by ring
  rw [h3, Real.sin_add_two_pi, Real.sin_add_pi]; ring

theorem periodic_fourierProfile (a b₃ : ℝ) :
    Function.Periodic (fourierProfile a b₃) (2 * Real.pi) := fun t ↦ by
  have h : t + 2 * Real.pi = (t + Real.pi) + Real.pi := by ring
  rw [h, fourierProfile_add_pi, fourierProfile_add_pi, neg_neg]

theorem fourierProfile_even_pi_div_two (a b₃ u : ℝ) :
    fourierProfile a b₃ (Real.pi / 2 - u) = fourierProfile a b₃ (Real.pi / 2 + u) := by
  rw [fourierProfile_def, fourierProfile_def]
  have h1R : Real.sin (Real.pi / 2 + u) = Real.cos u := by rw [add_comm, Real.sin_add_pi_div_two]
  have h3L : Real.sin (3 * (Real.pi / 2 - u)) = -Real.cos (3 * u) := by
    have harg : 3 * (Real.pi / 2 - u) = (Real.pi / 2 - 3 * u) + Real.pi := by ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have h3R : Real.sin (3 * (Real.pi / 2 + u)) = -Real.cos (3 * u) := by
    have harg : 3 * (Real.pi / 2 + u) = (3 * u + Real.pi / 2) + Real.pi := by ring
    rw [harg, Real.sin_add_pi, Real.sin_add_pi_div_two]
  rw [Real.sin_pi_div_two_sub, h1R, h3L, h3R]

/-- Algebraic autoevolute velocity family $v(t) = \sqrt{1 + h(t)^2} - h(t)$. -/
noncomputable def algVelocity (a b₃ t : ℝ) : ℝ :=
  √(1 + fourierProfile a b₃ t ^ 2) - fourierProfile a b₃ t

lemma algVelocity_def (a b₃ t : ℝ) :
    algVelocity a b₃ t = √(1 + fourierProfile a b₃ t ^ 2) - fourierProfile a b₃ t := rfl

/-- Exponential autoevolute velocity family $v(t) = \exp(h(t))$. -/
noncomputable def expVelocity (a b₃ t : ℝ) : ℝ := Real.exp (fourierProfile a b₃ t)

lemma expVelocity_def (a b₃ t : ℝ) : expVelocity a b₃ t = Real.exp (fourierProfile a b₃ t) := rfl

private lemma sqrt_one_add_sq_sub_mul_add (x : ℝ) :
    (√(1 + x ^ 2) - x) * (√(1 + x ^ 2) + x) = 1 := by
  have hsq : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
  linear_combination hsq

private lemma sqrt_one_add_sq_sub_pos (x : ℝ) : 0 < √(1 + x ^ 2) - x := by
  have hsum : 0 < √(1 + x ^ 2) + x := by
    by_cases hx : 0 ≤ x
    · linarith [Real.sqrt_pos.mpr (show 0 < 1 + x ^ 2 by positivity)]
    · push Not at hx
      have hsq : -x < √(1 + x ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ -x)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      linarith
  nlinarith [sqrt_one_add_sq_sub_mul_add x]

/-- For all $a, b_3 \in \mathbb{R}$, `algVelocity a b₃` is an `IsAutoevoluteVelocity`. -/
theorem isAutoevoluteVelocity_algVelocity (a b₃ : ℝ) :
    IsAutoevoluteVelocity (algVelocity a b₃) := by
  refine ⟨?_, fun t ↦ sqrt_one_add_sq_sub_pos _,
    fun t ↦ by simp only [algVelocity_def, periodic_fourierProfile a b₃ t], fun t ↦ ?_,
    fun u ↦ by simp only [algVelocity_def, fourierProfile_even_pi_div_two a b₃ u]⟩
  · rw [funext (algVelocity_def a b₃)]
    exact ((contDiff_const.add ((contDiff_fourierProfile a b₃).pow 2)).sqrt
      fun t ↦ by positivity).sub (contDiff_fourierProfile a b₃)
  · rw [algVelocity_def, algVelocity_def, fourierProfile_add_pi, neg_sq, sub_neg_eq_add]
    exact eq_inv_of_mul_eq_one_right (sqrt_one_add_sq_sub_mul_add _)

/-- For all $a, b_3 \in \mathbb{R}$, `expVelocity a b₃` is an `IsAutoevoluteVelocity`. -/
theorem isAutoevoluteVelocity_expVelocity (a b₃ : ℝ) :
    IsAutoevoluteVelocity (expVelocity a b₃) := by
  refine ⟨?_, fun _ ↦ Real.exp_pos _,
    fun t ↦ by simp only [expVelocity_def, periodic_fourierProfile a b₃ t],
    fun t ↦ by rw [expVelocity_def, expVelocity_def, fourierProfile_add_pi, Real.exp_neg],
    fun u ↦ by simp only [expVelocity_def, fourierProfile_even_pi_div_two a b₃ u]⟩
  rw [funext (expVelocity_def a b₃)]
  exact Real.contDiff_exp.comp (contDiff_fourierProfile a b₃)

/-- Positive non-vacuity witness for `IsAutoevoluteVelocity` with non-constant velocity. -/
theorem exists_nonconst_isAutoevoluteVelocity :
    ∃ v : ℝ → ℝ, IsAutoevoluteVelocity v ∧ v 0 ≠ v (Real.pi / 2) := by
  refine ⟨expVelocity 1 0, isAutoevoluteVelocity_expVelocity 1 0, ?_⟩
  simp only [expVelocity_def, fourierProfile_def, Real.sin_zero, mul_zero, add_zero, Real.exp_zero,
    Real.sin_pi_div_two, zero_mul, one_mul, ne_eq]
  exact Real.one_lt_exp_iff.mpr one_pos |>.ne

/-- Negative witness showing `IsAutoevoluteVelocity` is non-tautological. -/
theorem not_isAutoevoluteVelocity_const_two :
    ¬ IsAutoevoluteVelocity (fun _ ↦ (2 : ℝ)) := fun h ↦ by
  have hpi := h.add_pi 0; norm_num at hpi

end VelocityProfiles

/-! ### Half-Period Congruence of Curve, Evolute, and Middle Curve -/

section HalfPeriodCongruence

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- If $(t, n, b)$ is a right-handed orthonormal frame, then so is $(b, -n, t)$. -/
theorem isRightHandedFrame3_binormal_neg_normal_tangent {t n b : ℝ³}
    (hf : IsRightHandedFrame3 t n b) : IsRightHandedFrame3 b (-n) t := by
  rw [isRightHandedFrame3_iff]
  refine ⟨hf.norm_b, by rw [norm_neg, hf.norm_n],
    by rw [inner_neg_right, hf.inner_b_n, neg_zero],
    by rw [cross3_neg_right, hf.cross3_b_n, neg_neg]⟩

/-- Under $v(t + \pi) = v(t)^{-1}$, the shifted frame $(B(t+\pi), -N(t+\pi), T(t+\pi))$ solves the
exact same modified Frenet system as $(T(t), N(t), B(t))$. -/
theorem shifted_evoluteFrame_eq_modifiedFrenetFrame (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ t₁ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    let X := modifiedFrenetFrame κ v t₀ X₀
    ![X (t + Real.pi) 2, -X (t + Real.pi) 1, X (t + Real.pi) 0] =
      modifiedFrenetFrame κ v t₁
        ![X (t₁ + Real.pi) 2, -X (t₁ + Real.pi) 1, X (t₁ + Real.pi) 0] t := by
  intro X
  let Y : ℝ → Fin 3 → ℝ³ := fun s ↦ ![X (s + Real.pi) 2, -X (s + Real.pi) 1, X (s + Real.pi) 0]
  have hdiv_pi : ∀ s, κ / v (s + Real.pi) = κ * v s := fun s ↦ by rw [hrecip s, div_inv_eq_mul]
  have hmul_pi : ∀ s, κ * v (s + Real.pi) = κ / v s := fun s ↦ by rw [hrecip s, div_eq_mul_inv]
  have hY0 : ∀ s, HasDerivAt (fun r ↦ Y r 0) ((κ * v s) • Y s 1) s := fun s ↦ by
    refine ((hasDerivAt_modifiedFrenetFrame_two κ hv hne t₀ X₀ (s + Real.pi)).comp_add_const
      s Real.pi).congr_deriv ?_
    dsimp only [Y, X]; simp [hdiv_pi s]
  have hY1 : ∀ s, HasDerivAt (fun r ↦ Y r 1) (-(κ * v s) • Y s 0 + (κ / v s) • Y s 2) s :=
    fun s ↦ by
      refine (((hasDerivAt_modifiedFrenetFrame_one κ hv hne t₀ X₀
        (s + Real.pi)).comp_add_const s Real.pi).neg).congr_deriv ?_
      dsimp only [Y, X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val, hdiv_pi s, hmul_pi s,
        neg_add_rev, neg_smul, neg_neg]
  have hY2 : ∀ s, HasDerivAt (fun r ↦ Y r 2) (-(κ / v s) • Y s 1) s := fun s ↦ by
    refine ((hasDerivAt_modifiedFrenetFrame_zero κ hv hne t₀ X₀ (s + Real.pi)).comp_add_const
      s Real.pi).congr_deriv ?_
    dsimp only [Y, X]; simp [hmul_pi s]
  exact eq_modifiedFrenetFrame_of_hasDerivAt κ hv hne hY0 hY1 hY2 t₁ t

/-- Proper orthogonal rotation $\rho \in \mathrm{SO}(3)$ aligning $(T(t_1), N(t_1), B(t_1))$ with
$(B(t_1 + \pi), -N(t_1 + \pi), T(t_1 + \pi))$. -/
noncomputable def halfPeriodRot (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ t₁ : ℝ) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  (isRightHandedFrame3_modifiedFrenetFrame κ hv hne t₀ hX₀ t₁).equiv
    (isRightHandedFrame3_binormal_neg_normal_tangent
      (isRightHandedFrame3_modifiedFrenetFrame κ hv hne t₀ hX₀ (t₁ + Real.pi)))

lemma halfPeriodRot_def (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ t₁ : ℝ) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) :
    halfPeriodRot κ hv hne t₀ t₁ hX₀ =
      (isRightHandedFrame3_modifiedFrenetFrame κ hv hne t₀ hX₀ t₁).equiv
        (isRightHandedFrame3_binormal_neg_normal_tangent
          (isRightHandedFrame3_modifiedFrenetFrame κ hv hne t₀ hX₀ (t₁ + Real.pi))) := rfl

@[simp, grind =]
theorem det_halfPeriodRot (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ t₁ : ℝ) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) :
    (halfPeriodRot κ hv hne t₀ t₁ hX₀).toLinearMap.det = 1 :=
  IsRightHandedFrame3.det_equiv_eq_one _ _

/-- Translation vector $b = \tilde{c}(t_1 + \pi) - \rho(c(t_1))$ pairing with `halfPeriodRot`. -/
noncomputable def halfPeriodTrans (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ t₁ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) : ℝ³ :=
  (modifiedFrenetCurve κ v t₀ c₀ X₀ (t₁ + Real.pi) +
      κ⁻¹ • modifiedFrenetFrame κ v t₀ X₀ (t₁ + Real.pi) 1) -
    halfPeriodRot κ hv hne t₀ t₁ hX₀ (modifiedFrenetCurve κ v t₀ c₀ X₀ t₁)

lemma halfPeriodTrans_def (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ t₁ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) :
    halfPeriodTrans κ hv hne t₀ t₁ c₀ hX₀ =
      (modifiedFrenetCurve κ v t₀ c₀ X₀ (t₁ + Real.pi) +
          κ⁻¹ • modifiedFrenetFrame κ v t₀ X₀ (t₁ + Real.pi) 1) -
        halfPeriodRot κ hv hne t₀ t₁ hX₀ (modifiedFrenetCurve κ v t₀ c₀ X₀ t₁) := rfl

/-- **Global half-period frame alignment**: `halfPeriodRot` maps $(T(t), N(t), B(t))$ to
$(B(t + \pi), -N(t + \pi), T(t + \pi))$ for all $t \in \mathbb{R}$. -/
theorem halfPeriodRot_modifiedFrenetFrame (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ t₁ : ℝ) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    halfPeriodRot κ hv hne t₀ t₁ hX₀ (modifiedFrenetFrame κ v t₀ X₀ t 0) =
        modifiedFrenetFrame κ v t₀ X₀ (t + Real.pi) 2 ∧
      halfPeriodRot κ hv hne t₀ t₁ hX₀ (modifiedFrenetFrame κ v t₀ X₀ t 1) =
        -modifiedFrenetFrame κ v t₀ X₀ (t + Real.pi) 1 ∧
      halfPeriodRot κ hv hne t₀ t₁ hX₀ (modifiedFrenetFrame κ v t₀ X₀ t 2) =
        modifiedFrenetFrame κ v t₀ X₀ (t + Real.pi) 0 := by
  let ρ := halfPeriodRot κ hv hne t₀ t₁ hX₀
  let X := modifiedFrenetFrame κ v t₀ X₀
  have hbase : (fun j ↦ ρ (X t₁ j)) = ![X (t₁ + Real.pi) 2, -X (t₁ + Real.pi) 1,
      X (t₁ + Real.pi) 0] := by
    ext j; fin_cases j <;> simp [ρ, X, halfPeriodRot_def]
  have hmap : ∀ i : Fin 3, ρ (X t i) =
      ![X (t + Real.pi) 2, -X (t + Real.pi) 1, X (t + Real.pi) 0] i := fun i ↦ by
    have h1 : ρ (X t i) = ρ.toContinuousLinearMap (modifiedFrenetFrame κ v t₁ (X t₁) t i) := by
      rw [modifiedFrenetFrame_trans κ hv hne t₀ t₁ X₀ t]; rfl
    rw [h1, map_modifiedFrenetFrame ρ.toContinuousLinearMap κ hv hne t₁ (X t₁) t i]
    change modifiedFrenetFrame κ v t₁ (fun j ↦ ρ (X t₁ j)) t i = _
    rw [hbase, ← shifted_evoluteFrame_eq_modifiedFrenetFrame κ hv hne hrecip t₀ t₁ X₀ t]
  exact ⟨hmap 0, hmap 1, hmap 2⟩

/-- Derivative of the evolute curve $\tilde{c}(t) = c(t) + \kappa^{-1} N(t)$:
$\dot{\tilde{c}}(t) = v(t)^{-1} B(t)$. -/
theorem hasDerivAt_modifiedFrenetCurve_evolute {κ : ℝ} (hκ : κ ≠ 0) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (c₀ : ℝ³)
    (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    HasDerivAt (fun s ↦ modifiedFrenetCurve κ v t₀ c₀ X₀ s +
        κ⁻¹ • modifiedFrenetFrame κ v t₀ X₀ s 1)
      ((v t)⁻¹ • modifiedFrenetFrame κ v t₀ X₀ t 2) t := by
  refine ((hasDerivAt_modifiedFrenetCurve κ hv hne t₀ c₀ X₀ t).add
    ((hasDerivAt_modifiedFrenetFrame_one κ hv hne t₀ X₀ t).const_smul κ⁻¹)).congr_deriv ?_
  rw [smul_add, smul_smul, smul_smul]
  have h1 : κ⁻¹ * -(κ * v t) = -v t := by field_simp [hκ]
  have h2 : κ⁻¹ * (κ / v t) = (v t)⁻¹ := by have hvt := hne t; field_simp [hκ, hvt]
  rw [h1, h2, neg_smul, add_neg_cancel_left]

/-- **Congruence of first curve half with second evolute half**: for $\kappa > 0$ and
$v(t + \pi) = v(t)^{-1}$, the proper rigid motion $(\rho, b)$ maps $c(t)$ onto the shifted
evolute $c(t + \pi) + \kappa^{-1} N(t + \pi)$ for all $t \in \mathbb{R}$. -/
theorem modifiedFrenetCurve_evolute_shift_pi_eq_rigidMotion {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ t₁ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    c (t + Real.pi) + κ⁻¹ • principalNormal c (t + Real.pi) =
      halfPeriodRot κ hv.continuous (fun s ↦ (hpos s).ne') t₀ t₁ hX₀ (c t) +
        halfPeriodTrans κ hv.continuous (fun s ↦ (hpos s).ne') t₀ t₁ c₀ hX₀ := by
  intro c
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  let ρ := halfPeriodRot κ hv.continuous hne t₀ t₁ hX₀
  let b := halfPeriodTrans κ hv.continuous hne t₀ t₁ c₀ hX₀
  let X := modifiedFrenetFrame κ v t₀ X₀
  rw [principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ (t + Real.pi)]
  let f : ℝ → ℝ³ := fun s ↦ (c (s + Real.pi) + κ⁻¹ • X (s + Real.pi) 1) - (ρ (c s) + b)
  have hf : ∀ s, HasDerivAt f 0 s := fun s ↦ by
    have hd1 := (hasDerivAt_modifiedFrenetCurve_evolute hκ.ne' hv.continuous hne t₀ c₀ X₀
      (s + Real.pi)).comp_add_const s Real.pi
    have hd2 : HasDerivAt (fun r ↦ ρ (c r) + b) (ρ (v s • X s 0)) s :=
      (ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_modifiedFrenetCurve κ hv.continuous hne t₀ c₀ X₀ s)).add_const b
    refine (hd1.sub hd2).congr_deriv ?_
    have hρT := (halfPeriodRot_modifiedFrenetFrame κ hv.continuous hne hrecip t₀ t₁ hX₀ s).1
    rw [hrecip s, inv_inv, map_smul, hρT, sub_self]
  exact sub_eq_zero.mp ((eq_of_hasDerivAt_zero_all hf t t₁).trans
    (by simp [f, ρ, b, c, X, halfPeriodTrans_def]))

/-- Inverse form expressing $c(t + \pi)$ as the inverse rigid motion of the evolute at
$t + 2\pi$. -/
theorem modifiedFrenetCurve_evolute_eq_inv_rigidMotion_shift_pi {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ t₁ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    let ρ := halfPeriodRot κ hv.continuous (fun s ↦ (hpos s).ne') t₀ (t₁ + Real.pi) hX₀
    let b := halfPeriodTrans κ hv.continuous (fun s ↦ (hpos s).ne') t₀ (t₁ + Real.pi) c₀ hX₀
    c (t + Real.pi) =
      ρ.symm (c (t + 2 * Real.pi) + κ⁻¹ • principalNormal c (t + 2 * Real.pi) - b) := by
  intro c ρ b
  have h1 := modifiedFrenetCurve_evolute_shift_pi_eq_rigidMotion hκ hv hpos hrecip
    t₀ (t₁ + Real.pi) c₀ hX₀ (t + Real.pi)
  have h2 : t + Real.pi + Real.pi = t + 2 * Real.pi := by ring
  dsimp only at h1; rw [h2] at h1; rw [h1, add_sub_cancel_right, ρ.symm_apply_apply]

/-- **Vice-versa congruence**: there exist $\tilde{\rho} \in \mathrm{SO}(3)$ and
$\tilde{b} \in \mathbb{R}^3$ such that $c(t + \pi) = \tilde{\rho}(c(t) + \kappa^{-1} N(t)) +
\tilde{b}$ for all $t \in \mathbb{R}$. -/
theorem exists_rigidMotion_evolute_eq_shift_pi {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    ∃ (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (b : ℝ³),
      ρ.toLinearMap.det = 1 ∧
        ∀ t : ℝ, c (t + Real.pi) = ρ (c t + κ⁻¹ • principalNormal c t) + b := by
  intro c
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  let X := modifiedFrenetFrame κ v t₀ X₀
  let hf0 := isRightHandedFrame3_binormal_neg_normal_tangent
    (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hne t₀ hX₀ 0)
  let hfπ := isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hne t₀ hX₀ Real.pi
  let ρ := hf0.equiv hfπ; let b := c Real.pi - ρ (c 0 + κ⁻¹ • X 0 1)
  refine ⟨ρ, b, hf0.det_equiv_eq_one hfπ, fun t ↦ ?_⟩
  rw [principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t]
  let Y₁ : ℝ → Fin 3 → ℝ³ := fun s ↦ ![ρ (X s 2), -(ρ (X s 1)), ρ (X s 0)]
  let Y₂ : ℝ → Fin 3 → ℝ³ := fun s ↦ ![X (s + Real.pi) 0, X (s + Real.pi) 1, X (s + Real.pi) 2]
  let vπ : ℝ → ℝ := fun s ↦ v (s + Real.pi)
  have hvπ_cont : Continuous vπ := hv.continuous.comp (continuous_id.add continuous_const)
  have hdiv_eq : ∀ s, κ / v s = κ * vπ s := fun s ↦ by dsimp [vπ]; rw [hrecip s, div_eq_mul_inv]
  have hmul_eq : ∀ s, κ * v s = κ / vπ s := fun s ↦ by dsimp [vπ]; rw [hrecip s, div_inv_eq_mul]
  have hY₁_0 : ∀ s, HasDerivAt (fun r ↦ Y₁ r 0) ((κ * vπ s) • Y₁ s 1) s := fun s ↦ by
    have hd := ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_modifiedFrenetFrame_two κ hv.continuous hne t₀ X₀ s)
    change HasDerivAt (fun r ↦ ρ (X r 2)) _ s at hd
    refine hd.congr_deriv ?_; dsimp only [Y₁, X]; simp [hdiv_eq s, map_neg, map_smul]
  have hY₁_1 : ∀ s, HasDerivAt (fun r ↦ Y₁ r 1) (-(κ * vπ s) • Y₁ s 0 + (κ / vπ s) • Y₁ s 2) s :=
    fun s ↦ by
      have hd := (ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_modifiedFrenetFrame_one κ hv.continuous hne t₀ X₀ s)).neg
      change HasDerivAt (fun r ↦ -(ρ (X r 1))) _ s at hd
      refine hd.congr_deriv ?_; dsimp only [Y₁, X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val, hdiv_eq s, hmul_eq s,
        map_add, map_neg, map_smul, neg_add_rev, neg_neg, neg_smul]; abel
  have hY₁_2 : ∀ s, HasDerivAt (fun r ↦ Y₁ r 2) (-(κ / vπ s) • Y₁ s 1) s := fun s ↦ by
    have hd := ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_modifiedFrenetFrame_zero κ hv.continuous hne t₀ X₀ s)
    change HasDerivAt (fun r ↦ ρ (X r 0)) _ s at hd
    refine hd.congr_deriv ?_; dsimp only [Y₁, X]; simp [hmul_eq s, map_smul]
  have hYinit : Y₁ 0 = Y₂ 0 := by
    have h0 : ρ (X 0 2) = X Real.pi 0 := hf0.equiv_apply_t hfπ
    have h1 : -(ρ (X 0 1)) = X Real.pi 1 := by
      have hn : ρ (-X 0 1) = X Real.pi 1 := hf0.equiv_apply_n hfπ; rwa [map_neg] at hn
    have h2 : ρ (X 0 0) = X Real.pi 2 := hf0.equiv_apply_b hfπ
    ext i k; fin_cases i
    · simpa [Y₁, Y₂] using congrArg (fun z ↦ z.ofLp k) h0
    · simpa [Y₁, Y₂] using congrArg (fun z ↦ z.ofLp k) h1
    · simpa [Y₁, Y₂] using congrArg (fun z ↦ z.ofLp k) h2
  have hY₂_0 : ∀ s, HasDerivAt (fun r ↦ Y₂ r 0) ((κ * vπ s) • Y₂ s 1) s := fun s ↦
    (hasDerivAt_modifiedFrenetFrame_zero κ hv.continuous hne t₀ X₀ (s + Real.pi)).comp_add_const
      s Real.pi
  have hY₂_1 : ∀ s, HasDerivAt (fun r ↦ Y₂ r 1) (-(κ * vπ s) • Y₂ s 0 + (κ / vπ s) • Y₂ s 2) s :=
    fun s ↦
      (hasDerivAt_modifiedFrenetFrame_one κ hv.continuous hne t₀ X₀ (s + Real.pi)).comp_add_const
        s Real.pi
  have hY₂_2 : ∀ s, HasDerivAt (fun r ↦ Y₂ r 2) (-(κ / vπ s) • Y₂ s 1) s := fun s ↦
    (hasDerivAt_modifiedFrenetFrame_two κ hv.continuous hne t₀ X₀ (s + Real.pi)).comp_add_const
      s Real.pi
  have hYeq : ∀ s, Y₁ s = Y₂ s := fun s ↦ by
    rw [eq_modifiedFrenetFrame_of_hasDerivAt κ hvπ_cont (fun r ↦ hne (r + Real.pi))
        hY₁_0 hY₁_1 hY₁_2 0 s,
      eq_modifiedFrenetFrame_of_hasDerivAt κ hvπ_cont (fun r ↦ hne (r + Real.pi))
        hY₂_0 hY₂_1 hY₂_2 0 s, hYinit]
  let g : ℝ → ℝ³ := fun s ↦ c (s + Real.pi) - (ρ (c s + κ⁻¹ • X s 1) + b)
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hd1 := (hasDerivAt_modifiedFrenetCurve κ hv.continuous hne t₀ c₀ X₀
      (s + Real.pi)).comp_add_const s Real.pi
    have hd2 : HasDerivAt (fun r ↦ ρ (c r + κ⁻¹ • X r 1) + b) (ρ ((v s)⁻¹ • X s 2)) s :=
      (ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_modifiedFrenetCurve_evolute hκ.ne' hv.continuous hne t₀ c₀ X₀ s)).add_const b
    refine (hd1.sub hd2).congr_deriv ?_
    have hB0 : ρ (X s 2) = X (s + Real.pi) 0 := congrFun (hYeq s) 0
    dsimp only [X] at hB0 ⊢; rw [map_smul, hB0, ← hrecip s, sub_self]
  exact sub_eq_zero.mp ((eq_of_hasDerivAt_zero_all hg t 0).trans (by simp [g, b]))

/-- **Congruence of both halves of the middle curve**: $(\rho, b)$ maps $m(t)$ onto
$m(t + \pi)$ for all $t \in \mathbb{R}$. -/
theorem modifiedFrenetCurve_midpoint_shift_pi_eq_rigidMotion {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ t₁ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    c (t + Real.pi) + (2 * κ)⁻¹ • principalNormal c (t + Real.pi) =
      halfPeriodRot κ hv.continuous (fun s ↦ (hpos s).ne') t₀ t₁ hX₀
          (c t + (2 * κ)⁻¹ • principalNormal c t) +
        halfPeriodTrans κ hv.continuous (fun s ↦ (hpos s).ne') t₀ t₁ c₀ hX₀ := by
  intro c
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  let ρ := halfPeriodRot κ hv.continuous hne t₀ t₁ hX₀
  let b := halfPeriodTrans κ hv.continuous hne t₀ t₁ c₀ hX₀
  have hevol := modifiedFrenetCurve_evolute_shift_pi_eq_rigidMotion hκ hv hpos hrecip
    t₀ t₁ c₀ hX₀ t
  dsimp only at hevol
  have hρN : ρ (principalNormal c t) = -principalNormal c (t + Real.pi) := by
    rw [principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t,
      principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ (t + Real.pi)]
    exact (halfPeriodRot_modifiedFrenetFrame κ hv.continuous hne hrecip t₀ t₁ hX₀ t).2.1
  rw [map_add, map_smul, hρN, smul_neg]
  have hrearr : ρ (c t) + -((2 * κ)⁻¹ • principalNormal c (t + Real.pi)) + b =
      (ρ (c t) + b) - (2 * κ)⁻¹ • principalNormal c (t + Real.pi) := by abel
  rw [hrearr, ← hevol, add_sub_assoc, ← sub_smul]; congr 2
  have hκ0 : κ ≠ 0 := hκ.ne'; field_simp [hκ0]; ring

/-- Equivalent average form $(c(t) + \tilde{c}(t)) / 2$ of the middle-curve congruence. -/
theorem modifiedFrenetCurve_avg_midpoint_shift_pi_eq_rigidMotion {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ t₁ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    let m := fun s ↦ (2 : ℝ)⁻¹ • (c s + (c s + κ⁻¹ • principalNormal c s))
    m (t + Real.pi) =
      halfPeriodRot κ hv.continuous (fun s ↦ (hpos s).ne') t₀ t₁ hX₀ (m t) +
        halfPeriodTrans κ hv.continuous (fun s ↦ (hpos s).ne') t₀ t₁ c₀ hX₀ := by
  intro c m
  have hm_eq : ∀ s, m s = c s + (2 * κ)⁻¹ • principalNormal c s := fun s ↦ by
    dsimp only [m]
    rw [← add_assoc, ← two_smul ℝ (c s), smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul, mul_inv]
  rw [hm_eq (t + Real.pi), hm_eq t]
  exact modifiedFrenetCurve_midpoint_shift_pi_eq_rigidMotion hκ hv hpos hrecip t₀ t₁ c₀ hX₀ t

end HalfPeriodCongruence

/-! ### $180^\circ$ Symmetry-Normal Rotations at $t_n^* = \pi / 2 + n \pi$ -/

section SymmetryNormals

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Linear $180^\circ$ rotation around $n \in \mathbb{R}^3$, defined via
`Submodule.reflection (ℝ ∙ n)`. -/
noncomputable def rotPiAround (n : ℝ³) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := (ℝ ∙ n).reflection

lemma rotPiAround_def (n : ℝ³) : rotPiAround n = (ℝ ∙ n).reflection := rfl

/-- Explicit formula for `rotPiAround n` when $\|n\| = 1$:
$R_n(x) = (2 \langle n, x \rangle) n - x$. -/
theorem rotPiAround_apply {n : ℝ³} (hn : ‖n‖ = 1) (x : ℝ³) :
    rotPiAround n x = (2 * ⟪n, x⟫) • n - x := by
  rw [rotPiAround_def, Submodule.reflection_singleton_apply, hn]
  simp [two_smul, add_smul, two_mul]

@[simp, grind =] theorem rotPiAround_involutive (n x : ℝ³) :
    rotPiAround n (rotPiAround n x) = x := (ℝ ∙ n).reflection_reflection x

@[simp, grind =] theorem rotPiAround_symm (n : ℝ³) :
    (rotPiAround n).symm = rotPiAround n := Submodule.reflection_symm

@[simp, grind =] theorem rotPiAround_self (n : ℝ³) : rotPiAround n n = n :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self n)

theorem rotPiAround_smul_self (n : ℝ³) (r : ℝ) : rotPiAround n (r • n) = r • n := by
  rw [map_smul, rotPiAround_self]

theorem rotPiAround_of_inner_eq_zero {n x : ℝ³} (hx : ⟪n, x⟫ = 0) :
    rotPiAround n x = -x :=
  Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx)

/-- For $n \neq 0$, `rotPiAround n` has determinant $+1$ (proper rotation in $\mathrm{SO}(3)$). -/
theorem det_rotPiAround {n : ℝ³} (hn : n ≠ 0) : (rotPiAround n).toLinearMap.det = 1 := by
  rw [rotPiAround_def, Submodule.det_reflection]
  have hdim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
  rw [finrank_span_singleton hn, finrank_euclideanSpace_fin] at hdim
  have horth : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 := by omega
  rw [horth]; norm_num

/-- Unitary view of `rotPiAround n` ($n \neq 0$) lies in `TauCeti.specialOrthogonalGroup ℝ³`. -/
theorem unitary_rotPiAround_mem_specialOrthogonalGroup {n : ℝ³} (hn : n ≠ 0) :
    Unitary.linearIsometryEquiv.symm (rotPiAround n) ∈ TauCeti.specialOrthogonalGroup ℝ³ := by
  rw [TauCeti.mem_specialOrthogonalGroup_iff, ContinuousLinearMap.det]; exact det_rotPiAround hn

/-- Affine $180^\circ$ rotation in $\mathbb{R}^3$ around the line through $p_0$ in direction $n$. -/
noncomputable def symmetryNormalRot (p₀ n x : ℝ³) : ℝ³ := p₀ + rotPiAround n (x - p₀)

lemma symmetryNormalRot_def (p₀ n x : ℝ³) :
    symmetryNormalRot p₀ n x = p₀ + rotPiAround n (x - p₀) := rfl

theorem symmetryNormalRot_apply_of_norm_eq_one (p₀ : ℝ³) {n : ℝ³} (hn : ‖n‖ = 1) (x : ℝ³) :
    symmetryNormalRot p₀ n x = p₀ + ((2 * ⟪n, x - p₀⟫) • n - (x - p₀)) := by
  rw [symmetryNormalRot_def, rotPiAround_apply hn]

@[simp, grind =] theorem symmetryNormalRot_base (p₀ n : ℝ³) :
    symmetryNormalRot p₀ n p₀ = p₀ := by simp [symmetryNormalRot_def]

theorem symmetryNormalRot_axis_point (p₀ n : ℝ³) (r : ℝ) :
    symmetryNormalRot p₀ n (p₀ + r • n) = p₀ + r • n := by
  rw [symmetryNormalRot_def, add_sub_cancel_left, rotPiAround_smul_self]

@[simp, grind =] theorem symmetryNormalRot_involutive (p₀ n x : ℝ³) :
    symmetryNormalRot p₀ n (symmetryNormalRot p₀ n x) = x := by simp [symmetryNormalRot_def]

theorem isometry_symmetryNormalRot (p₀ n : ℝ³) : Isometry (symmetryNormalRot p₀ n) := by
  rw [isometry_iff_dist_eq]; intro x y; simp only [symmetryNormalRot_def, dist_eq_norm_sub]
  have hsub : (p₀ + rotPiAround n (x - p₀)) - (p₀ + rotPiAround n (y - p₀)) =
      rotPiAround n (x - y) := by
    rw [add_sub_add_left_eq_sub, ← map_sub]; congr 1; abel
  rw [hsub, (rotPiAround n).norm_map]

theorem symmetryNormalRot_shift_axis (p₀ n : ℝ³) (r : ℝ) (x : ℝ³) :
    symmetryNormalRot (p₀ + r • n) n x = symmetryNormalRot p₀ n x := by
  rw [symmetryNormalRot_def, symmetryNormalRot_def]
  have hsub : x - (p₀ + r • n) = (x - p₀) - r • n := by abel
  rw [hsub, map_sub, rotPiAround_smul_self]; abel

/-- **Reflection of the moving frame under $180^\circ$ symmetry-normal rotation** when
$v(t^* - u) = v(t^* + u)$. -/
theorem rotPiAround_modifiedFrenetFrame_at_symmetry (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) {tStar : ℝ}
    (heven : ∀ u, v (tStar - u) = v (tStar + u)) (t₀ : ℝ) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (u : ℝ) :
    let X := modifiedFrenetFrame κ v t₀ X₀
    let R := rotPiAround (X tStar 1)
    R (X (tStar + u) 0) = -X (tStar - u) 0 ∧
      R (X (tStar + u) 1) = X (tStar - u) 1 ∧
      R (X (tStar + u) 2) = -X (tStar - u) 2 := by
  intro X R
  let hfStar := isRightHandedFrame3_modifiedFrenetFrame κ hv hne t₀ hX₀ tStar
  let vS : ℝ → ℝ := fun s ↦ v (tStar + s)
  let Y₁ : ℝ → Fin 3 → ℝ³ := fun s ↦ ![R (X (tStar + s) 0), R (X (tStar + s) 1),
    R (X (tStar + s) 2)]
  let Y₂ : ℝ → Fin 3 → ℝ³ := fun s ↦ ![-X (tStar - s) 0, X (tStar - s) 1, -X (tStar - s) 2]
  have hY₁_0 : ∀ s, HasDerivAt (fun r ↦ Y₁ r 0) ((κ * vS s) • Y₁ s 1) s := fun s ↦ by
    have hd := R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_modifiedFrenetFrame_zero κ hv hne t₀ X₀ (tStar + s)).comp_const_add tStar s)
    change HasDerivAt (fun r ↦ R (X (tStar + r) 0)) _ s at hd
    refine hd.congr_deriv ?_; dsimp only [Y₁, vS, X, R]; simp [map_smul]
  have hY₁_1 : ∀ s, HasDerivAt (fun r ↦ Y₁ r 1) (-(κ * vS s) • Y₁ s 0 + (κ / vS s) • Y₁ s 2) s :=
    fun s ↦ by
      have hd := R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_modifiedFrenetFrame_one κ hv hne t₀ X₀ (tStar + s)).comp_const_add tStar s)
      change HasDerivAt (fun r ↦ R (X (tStar + r) 1)) _ s at hd
      refine hd.congr_deriv ?_; dsimp only [Y₁, vS, X, R]; simp [map_add, map_neg, map_smul]
  have hY₁_2 : ∀ s, HasDerivAt (fun r ↦ Y₁ r 2) (-(κ / vS s) • Y₁ s 1) s := fun s ↦ by
    have hd := R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_modifiedFrenetFrame_two κ hv hne t₀ X₀ (tStar + s)).comp_const_add tStar s)
    change HasDerivAt (fun r ↦ R (X (tStar + r) 2)) _ s at hd
    refine hd.congr_deriv ?_; dsimp only [Y₁, vS, X, R]; simp [map_neg, map_smul]
  have hY₂_0 : ∀ s, HasDerivAt (fun r ↦ Y₂ r 0) ((κ * vS s) • Y₂ s 1) s := fun s ↦ by
    refine (((hasDerivAt_modifiedFrenetFrame_zero κ hv hne t₀ X₀
      (tStar - s)).comp_const_sub tStar s).neg).congr_deriv ?_
    dsimp only [Y₂, vS, X]; simp [heven s]
  have hY₂_1 : ∀ s, HasDerivAt (fun r ↦ Y₂ r 1) (-(κ * vS s) • Y₂ s 0 + (κ / vS s) • Y₂ s 2) s :=
    fun s ↦ by
      refine ((hasDerivAt_modifiedFrenetFrame_one κ hv hne t₀ X₀
        (tStar - s)).comp_const_sub tStar s).congr_deriv ?_
      dsimp only [Y₂, vS, X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val, heven s, neg_add_rev,
        neg_smul, neg_neg, smul_neg]; abel
  have hY₂_2 : ∀ s, HasDerivAt (fun r ↦ Y₂ r 2) (-(κ / vS s) • Y₂ s 1) s := fun s ↦ by
    refine (((hasDerivAt_modifiedFrenetFrame_two κ hv hne t₀ X₀
      (tStar - s)).comp_const_sub tStar s).neg).congr_deriv ?_
    dsimp only [Y₂, vS, X]; simp [heven s]
  have hinit : Y₁ 0 = Y₂ 0 := by
    ext i; fin_cases i
    · change (R (X (tStar + 0) 0)).ofLp _ = (-X (tStar - 0) 0).ofLp _
      rw [add_zero, sub_zero, rotPiAround_of_inner_eq_zero hfStar.inner_n_t]
    · change (R (X (tStar + 0) 1)).ofLp _ = (X (tStar - 0) 1).ofLp _
      rw [add_zero, sub_zero, rotPiAround_self]
    · change (R (X (tStar + 0) 2)).ofLp _ = (-X (tStar - 0) 2).ofLp _
      rw [add_zero, sub_zero, rotPiAround_of_inner_eq_zero hfStar.inner_n_b]
  have heq : Y₁ u = Y₂ u := by
    rw [eq_modifiedFrenetFrame_of_hasDerivAt κ (hv.comp (continuous_const.add continuous_id))
        (fun s ↦ hne (tStar + s)) hY₁_0 hY₁_1 hY₁_2 0 u,
      eq_modifiedFrenetFrame_of_hasDerivAt κ (hv.comp (continuous_const.add continuous_id))
        (fun s ↦ hne (tStar + s)) hY₂_0 hY₂_1 hY₂_2 0 u, hinit]
  exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩

/-- **$180^\circ$ symmetry-normal reflection of `modifiedFrenetCurve`**: under
$v(t^* - u) = v(t^* + u)$, `symmetryNormalRot (c t*) (N t*)` maps $c(t^* + u)$ to
$c(t^* - u)$. -/
theorem symmetryNormalRot_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) {tStar : ℝ}
    (heven : ∀ u, v (tStar - u) = v (tStar + u)) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (u : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    symmetryNormalRot (c tStar) (principalNormal c tStar) (c (tStar + u)) = c (tStar - u) := by
  intro c
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  let X := modifiedFrenetFrame κ v t₀ X₀
  rw [principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ tStar]
  let R := rotPiAround (X tStar 1)
  let g : ℝ → ℝ³ := fun s ↦ symmetryNormalRot (c tStar) (X tStar 1) (c (tStar + s)) - c (tStar - s)
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hd1 : HasDerivAt (fun r ↦ c tStar + R (c (tStar + r) - c tStar))
        (R (v (tStar + s) • X (tStar + s) 0)) s :=
      (R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_modifiedFrenetCurve κ hv.continuous hne t₀ c₀ X₀
          (tStar + s)).comp_const_add tStar s).sub_const (c tStar))).const_add (c tStar)
    have hd2 : HasDerivAt (fun r ↦ c (tStar - r)) (-(v (tStar - s) • X (tStar - s) 0)) s :=
      (hasDerivAt_modifiedFrenetCurve κ hv.continuous hne t₀ c₀ X₀
        (tStar - s)).comp_const_sub tStar s
    refine (hd1.sub hd2).congr_deriv ?_
    have hRT := (rotPiAround_modifiedFrenetFrame_at_symmetry κ hv.continuous hne heven
      t₀ hX₀ s).1
    dsimp only [X, R] at hRT ⊢
    rw [map_smul, hRT, heven s, smul_neg, sub_neg_eq_add, neg_add_cancel]
  exact sub_eq_zero.mp ((eq_of_hasDerivAt_zero_all hg u 0).trans (by simp [g]))

/-- **$180^\circ$ symmetry-normal reflection of a normal-offset curve**
$c_r(t) = c(t) + r N(t)$. -/
theorem symmetryNormalRot_modifiedFrenetCurve_add_smul_normal {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) {tStar : ℝ}
    (heven : ∀ u, v (tStar - u) = v (tStar + u)) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (r u : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    symmetryNormalRot (c tStar) (principalNormal c tStar)
        (c (tStar + u) + r • principalNormal c (tStar + u)) =
      c (tStar - u) + r • principalNormal c (tStar - u) := by
  intro c
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hc_sym := symmetryNormalRot_modifiedFrenetCurve hκ hv hpos heven t₀ c₀ hX₀ u
  dsimp only at hc_sym
  have hRN : rotPiAround (principalNormal c tStar) (principalNormal c (tStar + u)) =
      principalNormal c (tStar - u) := by
    rw [principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ tStar,
      principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ (tStar + u),
      principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ (tStar - u)]
    exact (rotPiAround_modifiedFrenetFrame_at_symmetry κ hv.continuous hne heven t₀ hX₀ u).2.1
  rw [symmetryNormalRot_def] at hc_sym ⊢
  have hsub : c (tStar + u) + r • principalNormal c (tStar + u) - c tStar =
      (c (tStar + u) - c tStar) + r • principalNormal c (tStar + u) := by abel
  rw [hsub, map_add, map_smul, hRN, ← add_assoc, hc_sym]

/-- **$180^\circ$ symmetry-normal reflection of the evolute**. -/
theorem symmetryNormalRot_modifiedFrenetCurve_evolute {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) {tStar : ℝ}
    (heven : ∀ u, v (tStar - u) = v (tStar + u)) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (u : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    symmetryNormalRot (c tStar) (principalNormal c tStar)
        (c (tStar + u) + κ⁻¹ • principalNormal c (tStar + u)) =
      c (tStar - u) + κ⁻¹ • principalNormal c (tStar - u) :=
  symmetryNormalRot_modifiedFrenetCurve_add_smul_normal hκ hv hpos heven t₀ c₀ hX₀ κ⁻¹ u

/-- **$180^\circ$ symmetry-normal reflection of the middle curve**. -/
theorem symmetryNormalRot_modifiedFrenetCurve_midpoint {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) {tStar : ℝ}
    (heven : ∀ u, v (tStar - u) = v (tStar + u)) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (u : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    let m := fun s ↦ c s + (2 * κ)⁻¹ • principalNormal c s
    symmetryNormalRot (c tStar) (principalNormal c tStar) (m (tStar + u)) = m (tStar - u) :=
  symmetryNormalRot_modifiedFrenetCurve_add_smul_normal hκ hv hpos heven t₀ c₀ hX₀ (2 * κ)⁻¹ u

/-- Specialization of `symmetryNormalRot_modifiedFrenetCurve` to all $t_n^* = \pi / 2 + n \pi$. -/
theorem symmetryNormalRot_modifiedFrenetCurve_at_symmetryParam {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (n : ℤ) (u : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    symmetryNormalRot (c (symmetryParam n)) (principalNormal c (symmetryParam n))
      (c (symmetryParam n + u)) = c (symmetryParam n - u) :=
  symmetryNormalRot_modifiedFrenetCurve hκ hv.contDiff_one hv.pos (hv.even_at_symmetryParam n)
    t₀ c₀ hX₀ u

/-- Setwise invariance of `range c` under the $180^\circ$ rotation around every symmetry normal
$t_n^* = \pi / 2 + n \pi$ ($n \in \mathbb{Z}$). -/
theorem image_symmetryNormalRot_range_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (n : ℤ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    symmetryNormalRot (c (symmetryParam n)) (principalNormal c (symmetryParam n)) '' range c =
      range c := by
  intro c; ext y; constructor
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    refine ⟨2 * symmetryParam n - t, ?_⟩
    have hsym := symmetryNormalRot_modifiedFrenetCurve_at_symmetryParam hκ hv t₀ c₀ hX₀ n
      (t - symmetryParam n)
    dsimp only at hsym
    have h1 : symmetryParam n + (t - symmetryParam n) = t := by ring
    have h2 : symmetryParam n - (t - symmetryParam n) = 2 * symmetryParam n - t := by ring
    rw [h1, h2] at hsym; exact hsym.symm
  · rintro ⟨t, rfl⟩
    refine ⟨c (2 * symmetryParam n - t), ⟨2 * symmetryParam n - t, rfl⟩, ?_⟩
    have hsym := symmetryNormalRot_modifiedFrenetCurve_at_symmetryParam hκ hv t₀ c₀ hX₀ n
      (symmetryParam n - t)
    dsimp only at hsym
    have h1 : symmetryParam n + (symmetryParam n - t) = 2 * symmetryParam n - t := by ring
    have h2 : symmetryParam n - (symmetryParam n - t) = t := by ring
    rw [h1, h2] at hsym; exact hsym

end SymmetryNormals

end Papers.arxiv_2102_00832
