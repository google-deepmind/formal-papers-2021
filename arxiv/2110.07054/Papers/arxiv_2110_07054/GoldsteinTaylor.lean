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
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# One-Dimensional Crowded Goldstein–Taylor Model, Linearization, and Symmetric Split

This module formalizes the one-dimensional crowded Goldstein–Taylor two-velocity active particle
system on `UnitAddCircle` and `ℝ`, its angular centred-difference relation to two-dimensional
rotational diffusion (`k = 2 D_R / π²`), its exact 1D contact-force derivative (refuting the
omitted `1 / ε` and sign factors in Appendix A.2), even-symmetry vanishing vs. asymmetric
positivity of the 1D contact integral, its non-dimensionalization to `\label{model21d_c}`, its
macroscopic mass conservation law, its Gateaux linearization around `(φ / 2, φ / 2)`, and the
formal `L²` adjoint and symmetric/antisymmetric decomposition of the linearized generator for
*Phase Separation in Systems of Interacting Active Brownian Particles* (`arXiv:2110.07054v4`),
verified under standard Lean axioms.

## Main declarations

* `IsSmoothCircle`, `IsSmoothGTPair`: `C^n` regularity and derivative calculus on `UnitAddCircle`.
* `gtOrientationSign`, `gtDensity`, `gtPolarisation`, `gtContactFluxR`, `gtContactFluxL`,
  `gtTumblingRate`, `unrescaledGTRHS`, `rescaledGTRHS`, `gtHomogeneousState`: 1D two-velocity
  moments, contact fluxes, tumbling rate `k = 2 D_R / π²`, PDEs, and `(φ / 2, φ / 2)`.
* `gtAngularCentredDiff_eq`, `gtAngleCircleCentredDiff_eq`, `unrescaledGTRHS_eq_contactFluxForm`,
  `unrescaledGTRHS_sum_eq_continuity`, `integral_unrescaledGTRHS_sum_eq_zero`,
  `hasDerivAt_rescaledGTRHS_fst`, `hasDerivAt_rescaledGTRHS_snd`: centred difference, contact-flux
  form, continuity equation, mass conservation, and Gateaux linearization.
* `gtLinearizedOp`, `gtAdjointOp`, `gtSymmetricOp`, `gtAntisymmetricOp`, `gtInner`,
  `gtSymmetricOp_eq_half_add_adjoint`, `gtInner_gtLinearizedOp_eq_adjoint`,
  `gtInner_gtSymmetricOp_eq`, `gtInner_gtLinearizedOp_self_eq_symmetric`: `L²` adjoint and
  symmetric/antisymmetric dissipativity identity `⟨L f, f⟩ = ⟨L^S f, f⟩`.
* `hasDerivAt_gtRescaledPairPotential_left`, `gtRescaledPairPotential_deriv_ne_printed`,
  `gtRescaledPairPotential_exp_witness`, `gtContactIntegral`, `gtContactIntegral_eq_zero_of_even`,
  `gtContactIntegral_pos_of_asymmetric`, `unrescaledGTRHSReal`, `rescaledGTRHSReal`,
  `unrescaledGTRHS_rescale`, `unrescaledGT_eq_rescaledGT`: Appendix A.2 contact derivative &
  refutation, even vanishing vs. asymmetric positivity, and 1D rescaling to `\label{model21d_c}`.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  `\label{GT_model}` and Footnote 1 (lines 295–304), `\label{rem:antisymmetric}` (lines 576–582),
  `\label{sec:GTmodel}` (lines 986–1024),
  `\label{sec:1dinstability}` (lines 1028–1039, 1076–1083), `\label{1dmod2_S}`.

## Formalization Notes

* In Appendix A.2 (`p1_arxivF.tex`, lines 1009–1011), differentiating `x₁ ↦ u(|x₁ - x₂| / ε)` at
  `x₂ = x₁ + x̃` prints `-u'(|x̃| / ε)`, omitting the `1 / ε` chain-rule factor and the sign
  `Real.sign x̃` (`-(Real.sign x̃ / ε) * u'`); see `gtRescaledPairPotential_deriv_ne_printed`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology
open scoped ContDiff

/-! ### Periodic circle regularity and derivative calculus helpers -/

/-- `C^n` regularity of a scalar function on `UnitAddCircle` via its `1`-periodic lift on `ℝ`. -/
def IsSmoothCircle (n : WithTop ℕ∞) (u : UnitAddCircle → ℝ) : Prop :=
  ContDiff ℝ n fun s : ℝ ↦ u (s : UnitAddCircle)

@[simp, grind =]
theorem isSmoothCircle_iff (n : WithTop ℕ∞) (u : UnitAddCircle → ℝ) :
    IsSmoothCircle n u ↔ ContDiff ℝ n fun s : ℝ ↦ u (s : UnitAddCircle) := by
  rfl

/-- `C^n` regularity of a two-velocity density pair `(fR, fL)` on `UnitAddCircle`. -/
def IsSmoothGTPair (n : WithTop ℕ∞) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) : Prop :=
  IsSmoothCircle n f.1 ∧ IsSmoothCircle n f.2

@[simp, grind =]
theorem isSmoothGTPair_iff (n : WithTop ℕ∞)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    IsSmoothGTPair n f ↔ IsSmoothCircle n f.1 ∧ IsSmoothCircle n f.2 := by
  rfl

/-- Monotonicity of `IsSmoothCircle` in the regularity order. -/
theorem isSmoothCircle_of_le {m n : WithTop ℕ∞} {u : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle n u) (hmn : m ≤ n) : IsSmoothCircle m u :=
  ContDiff.of_le hu hmn

/-- Every `C^n` scalar function on `UnitAddCircle` is continuous. -/
theorem continuous_of_isSmoothCircle {n : WithTop ℕ∞} {u : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle n u) : Continuous u :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 (ContDiff.continuous hu)

/-- Every continuous function on `UnitAddCircle` is Bochner integrable with respect to Haar
volume. -/
theorem integrable_of_continuous_circle {u : UnitAddCircle → ℝ} (hu : Continuous u) :
    Integrable u (volume : Measure UnitAddCircle) :=
  hu.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Constant functions on `UnitAddCircle` are `C^n` for every `n`. -/
theorem isSmoothCircle_const (n : WithTop ℕ∞) (c : ℝ) :
    IsSmoothCircle n (fun _ ↦ c) :=
  contDiff_const

/-- Scalar multiple of a `C^n` function on `UnitAddCircle` is `C^n`. -/
theorem IsSmoothCircle.const_mul {n : WithTop ℕ∞} {u : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle n u) (c : ℝ) :
    IsSmoothCircle n (fun x ↦ c * u x) :=
  contDiff_const.mul hu

/-- Negation of a `C^n` function on `UnitAddCircle` is `C^n`. -/
theorem IsSmoothCircle.neg {n : WithTop ℕ∞} {u : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle n u) :
    IsSmoothCircle n (fun x ↦ -u x) :=
  ContDiff.neg hu

/-- Sum of two `C^n` functions on `UnitAddCircle` is `C^n`. -/
theorem IsSmoothCircle.add {n : WithTop ℕ∞} {u v : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle n u) (hv : IsSmoothCircle n v) :
    IsSmoothCircle n (fun x ↦ u x + v x) :=
  ContDiff.add hu hv

/-- Difference of two `C^n` functions on `UnitAddCircle` is `C^n`. -/
theorem IsSmoothCircle.sub {n : WithTop ℕ∞} {u v : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle n u) (hv : IsSmoothCircle n v) :
    IsSmoothCircle n (fun x ↦ u x - v x) :=
  ContDiff.sub hu hv

/-- Product of two `C^n` functions on `UnitAddCircle` is `C^n`. -/
theorem IsSmoothCircle.mul {n : WithTop ℕ∞} {u v : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle n u) (hv : IsSmoothCircle n v) :
    IsSmoothCircle n (fun x ↦ u x * v x) :=
  ContDiff.mul hu hv

/-- Continuity of `addCircleDeriv u` for a `C¹` function `u` on `UnitAddCircle`. -/
theorem IsSmoothCircle.continuous_addCircleDeriv {u : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle 1 u) : Continuous (addCircleDeriv u) :=
  AddCircle.continuous_addCircleDeriv hu

/-- Periodic fundamental theorem of calculus on `UnitAddCircle` for `IsSmoothCircle 1`. -/
theorem IsSmoothCircle.integral_addCircleDeriv_eq_zero {u : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle 1 u) :
    (∫ x : UnitAddCircle, addCircleDeriv u x) = 0 :=
  Papers.arxiv_2110_07054.integral_addCircleDeriv_eq_zero hu

/-- Periodic integration by parts on `UnitAddCircle` for `IsSmoothCircle 1` functions. -/
theorem IsSmoothCircle.integral_mul_addCircleDeriv {u v : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle 1 u) (hv : IsSmoothCircle 1 v) :
    (∫ x : UnitAddCircle, u x * addCircleDeriv v x) =
      -∫ x : UnitAddCircle, addCircleDeriv u x * v x :=
  Papers.arxiv_2110_07054.integral_mul_addCircleDeriv hu hv

/-- Differentiating a `C^{n+1}` function on `UnitAddCircle` yields a `C^n` function. -/
theorem isSmoothCircle_addCircleDeriv {n : WithTop ℕ∞} {u : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle (n + 1) u) : IsSmoothCircle n (addCircleDeriv u) := by
  rw [isSmoothCircle_iff] at hu ⊢
  have heq : (fun s : ℝ ↦ addCircleDeriv u (s : UnitAddCircle)) =
      fun s : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (fderiv ℝ (fun r : ℝ ↦ u (r : UnitAddCircle)) s) :=
    funext fun s ↦ by
      rw [addCircleDeriv_coe, ← fderiv_apply_one_eq_deriv, ContinuousLinearMap.apply_apply]
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff).comp
    (contDiff_succ_iff_fderiv.mp hu).2.2

/-- Differentiating a `C²` function on `UnitAddCircle` yields a `C¹` function. -/
theorem isSmoothCircle_one_addCircleDeriv {u : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle 2 u) : IsSmoothCircle 1 (addCircleDeriv u) :=
  isSmoothCircle_addCircleDeriv (by rwa [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num])

/-- The derivative of a constant function on `UnitAddCircle` vanishes identically. -/
theorem addCircleDeriv_const_eq (c : ℝ) (x : UnitAddCircle) :
    addCircleDeriv (fun _ ↦ c) x = 0 := by
  rw [addCircleDeriv_apply]
  exact deriv_const 0 c

/-- Adding a constant leaves `addCircleDeriv` unchanged on `UnitAddCircle`. -/
theorem addCircleDeriv_const_add_eq (c : ℝ) (u : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    addCircleDeriv (fun y ↦ c + u y) x = addCircleDeriv u x := by
  rw [addCircleDeriv_apply, addCircleDeriv_apply]
  exact deriv_const_add c

/-- Constant-multiple linearity of `addCircleDeriv` on `UnitAddCircle`. -/
theorem addCircleDeriv_const_mul_eq (c : ℝ) (u : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    addCircleDeriv (fun y ↦ c * u y) x = c * addCircleDeriv u x := by
  rw [addCircleDeriv_apply, addCircleDeriv_apply]
  exact deriv_const_mul_field c

/-- Additivity of `addCircleDeriv` for `C¹` functions on `UnitAddCircle`. -/
theorem addCircleDeriv_add_eq {u v : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle 1 u) (hv : IsSmoothCircle 1 v) (x : UnitAddCircle) :
    addCircleDeriv (fun y ↦ u y + v y) x = addCircleDeriv u x + addCircleDeriv v x := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [addCircleDeriv_coe, addCircleDeriv_coe, addCircleDeriv_coe]
  exact ((hu.differentiable one_ne_zero s).hasDerivAt.add
    (hv.differentiable one_ne_zero s).hasDerivAt).deriv

/-- Subtraction linearity of `addCircleDeriv` for `C¹` functions on `UnitAddCircle`. -/
theorem addCircleDeriv_sub_eq {u v : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle 1 u) (hv : IsSmoothCircle 1 v) (x : UnitAddCircle) :
    addCircleDeriv (fun y ↦ u y - v y) x = addCircleDeriv u x - addCircleDeriv v x := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [addCircleDeriv_coe, addCircleDeriv_coe, addCircleDeriv_coe]
  exact ((hu.differentiable one_ne_zero s).hasDerivAt.sub
    (hv.differentiable one_ne_zero s).hasDerivAt).deriv

/-! ### 1D Crowded Goldstein–Taylor Moments, Contact Fluxes, and Macroscopic PDEs -/

/-- Discrete one-dimensional self-propulsion orientation sign `e_θ ∈ {+1, -1}`. -/
def gtOrientationSign : Bool → ℝ
  | true => 1
  | false => -1

@[simp, grind =]
theorem gtOrientationSign_true : gtOrientationSign true = 1 := by rfl

@[simp, grind =]
theorem gtOrientationSign_false : gtOrientationSign false = -1 := by rfl

/-- Total spatial density `ρ(x) = f_R(x) + f_L(x)` of right- and left-moving particles. -/
def gtDensity (fR fL : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  fR x + fL x

theorem gtDensity_def (fR fL : UnitAddCircle → ℝ) :
    gtDensity fR fL = fun x ↦ fR x + fL x := by
  rfl

@[simp, grind =]
theorem gtDensity_apply (fR fL : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    gtDensity fR fL x = fR x + fL x := by
  rfl

/-- One-dimensional polarisation `p(x) = f_R(x) - f_L(x)` of right- and left-moving particles. -/
def gtPolarisation (fR fL : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  fR x - fL x

theorem gtPolarisation_def (fR fL : UnitAddCircle → ℝ) :
    gtPolarisation fR fL = fun x ↦ fR x - fL x := by
  rfl

@[simp, grind =]
theorem gtPolarisation_apply (fR fL : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    gtPolarisation fR fL x = fR x - fL x := by
  rfl

/-- `C^n` regularity of `gtDensity fR fL` for `C^n` component densities. -/
theorem IsSmoothCircle.gtDensity {n : WithTop ℕ∞} {fR fL : UnitAddCircle → ℝ}
    (hfR : IsSmoothCircle n fR) (hfL : IsSmoothCircle n fL) :
    IsSmoothCircle n (gtDensity fR fL) := by
  rw [gtDensity_def]
  exact hfR.add hfL

/-- `C^n` regularity of `gtPolarisation fR fL` for `C^n` component densities. -/
theorem IsSmoothCircle.gtPolarisation {n : WithTop ℕ∞} {fR fL : UnitAddCircle → ℝ}
    (hfR : IsSmoothCircle n fR) (hfL : IsSmoothCircle n fL) :
    IsSmoothCircle n (gtPolarisation fR fL) := by
  rw [gtPolarisation_def]
  exact hfR.sub hfL

/-- Leading-order repulsive two-body contact flux `G_R(x) = v₀ φ f_R(x) ρ(x)` for right-moving
particles. -/
def gtContactFluxR (v₀ φ : ℝ) (fR fL : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  v₀ * φ * fR x * gtDensity fR fL x

theorem gtContactFluxR_def (v₀ φ : ℝ) (fR fL : UnitAddCircle → ℝ) :
    gtContactFluxR v₀ φ fR fL = fun x ↦ v₀ * φ * fR x * gtDensity fR fL x := by
  rfl

@[simp, grind =]
theorem gtContactFluxR_apply (v₀ φ : ℝ) (fR fL : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    gtContactFluxR v₀ φ fR fL x = v₀ * φ * fR x * gtDensity fR fL x := by
  rfl

/-- Leading-order repulsive two-body contact flux `G_L(x) = -v₀ φ f_L(x) ρ(x)` for left-moving
particles. -/
def gtContactFluxL (v₀ φ : ℝ) (fR fL : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  -v₀ * φ * fL x * gtDensity fR fL x

theorem gtContactFluxL_def (v₀ φ : ℝ) (fR fL : UnitAddCircle → ℝ) :
    gtContactFluxL v₀ φ fR fL = fun x ↦ -v₀ * φ * fL x * gtDensity fR fL x := by
  rfl

@[simp, grind =]
theorem gtContactFluxL_apply (v₀ φ : ℝ) (fR fL : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    gtContactFluxL v₀ φ fR fL x = -v₀ * φ * fL x * gtDensity fR fL x := by
  rfl

/-- Nonnegativity of the effective repulsive excluded-volume prefactor when `N ≥ 1`, the radial
interaction force is repulsive (`uDeriv ≤ 0`), and the pair correlation `g` is nonnegative. -/
theorem gtRepulsiveContactCoeff_nonneg {N : ℕ} (hN : 1 ≤ N)
    {uDeriv g : UnitAddCircle → ℝ} (hu : ∀ x, uDeriv x ≤ 0) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ ((N : ℝ) - 1) * ∫ x : UnitAddCircle, (-uDeriv x) * g x := by
  have hN0 : 0 ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_nonneg hN0 (integral_nonneg fun x ↦
    mul_nonneg (neg_nonneg.mpr (hu x)) (hg x))

/-- Effective discrete tumbling rate `k = 2 D_R / π²` matching continuous rotational diffusion
`D_R ∂_θ²` under centred differences on a two-point angular grid `{0, π}` of spacing `π`. -/
def gtTumblingRate (DR : ℝ) : ℝ :=
  2 * DR / Real.pi ^ 2

theorem gtTumblingRate_def : gtTumblingRate = fun DR ↦ 2 * DR / Real.pi ^ 2 := by
  rfl

@[simp, grind =]
theorem gtTumblingRate_apply (DR : ℝ) : gtTumblingRate DR = 2 * DR / Real.pi ^ 2 := by
  rfl

/-- Algebraic centred angular second-difference identities at orientations `0` and `π` relating
`D_R (f_± + f_± - 2 f_∓) / π²` to discrete tumbling at rate `gtTumblingRate DR = 2 D_R / π²`. -/
theorem gtAngularCentredDiff_eq (DR fR fL : ℝ) :
    DR * (fL + fL - 2 * fR) / Real.pi ^ 2 = gtTumblingRate DR * (fL - fR) ∧
      DR * (fR + fR - 2 * fL) / Real.pi ^ 2 = gtTumblingRate DR * (fR - fL) := by
  simp only [gtTumblingRate_apply]
  exact ⟨by ring, by ring⟩

/-- Periodic centred angular second-difference identity on `AngleCircle = ℝ / (2πℤ)` with grid
spacing `π`: for any angular profile `g : AngleCircle → ℝ`, evaluating the centred second
difference of `D_R ∂_θ² g` at the opposite orientations `0` and `π` yields discrete tumbling
between `g(0)` and `g(π)` at rate `gtTumblingRate DR = 2 D_R / π²`. -/
theorem gtAngleCircleCentredDiff_eq (DR : ℝ) (g : AngleCircle → ℝ) :
    DR * (g (((0 : ℝ) : AngleCircle) + (Real.pi : AngleCircle)) +
        g (((0 : ℝ) : AngleCircle) - (Real.pi : AngleCircle)) -
        2 * g ((0 : ℝ) : AngleCircle)) / Real.pi ^ 2 =
      gtTumblingRate DR * (g (Real.pi : AngleCircle) - g ((0 : ℝ) : AngleCircle)) ∧
    DR * (g ((Real.pi : AngleCircle) + (Real.pi : AngleCircle)) +
        g ((Real.pi : AngleCircle) - (Real.pi : AngleCircle)) -
        2 * g (Real.pi : AngleCircle)) / Real.pi ^ 2 =
      gtTumblingRate DR * (g ((0 : ℝ) : AngleCircle) - g (Real.pi : AngleCircle)) := by
  have h0 : ((0 : ℝ) : AngleCircle) = 0 := QuotientAddGroup.mk_zero _
  have h2pi : (Real.pi : AngleCircle) + (Real.pi : AngleCircle) = 0 := by
    rw [← QuotientAddGroup.mk_add, ← two_mul, AddCircle.coe_period]
  have hneg : -(Real.pi : AngleCircle) = (Real.pi : AngleCircle) :=
    neg_eq_iff_add_eq_zero.mpr h2pi
  simp only [h0, zero_add, zero_sub, hneg, h2pi, sub_self, gtTumblingRate_apply]
  exact ⟨by ring, by ring⟩

/-- Right-hand side of the unrescaled one-dimensional crowded Goldstein–Taylor system on
`UnitAddCircle`. -/
def unrescaledGTRHS (v₀ DT k φ : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ) :=
  (fun x ↦ -v₀ * addCircleDeriv (fun y ↦ f.1 y * (1 - φ * gtDensity f.1 f.2 y)) x +
      DT * addCircleDeriv (addCircleDeriv f.1) x + k * (f.2 x - f.1 x),
   fun x ↦ v₀ * addCircleDeriv (fun y ↦ f.2 y * (1 - φ * gtDensity f.1 f.2 y)) x +
      DT * addCircleDeriv (addCircleDeriv f.2) x + k * (f.1 x - f.2 x))

theorem unrescaledGTRHS_def (v₀ DT k φ : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    unrescaledGTRHS v₀ DT k φ f =
      (fun x ↦ -v₀ * addCircleDeriv (fun y ↦ f.1 y * (1 - φ * gtDensity f.1 f.2 y)) x +
          DT * addCircleDeriv (addCircleDeriv f.1) x + k * (f.2 x - f.1 x),
       fun x ↦ v₀ * addCircleDeriv (fun y ↦ f.2 y * (1 - φ * gtDensity f.1 f.2 y)) x +
          DT * addCircleDeriv (addCircleDeriv f.2) x + k * (f.1 x - f.2 x)) := by
  rfl

@[simp, grind =]
theorem unrescaledGTRHS_fst (v₀ DT k φ : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) (x : UnitAddCircle) :
    (unrescaledGTRHS v₀ DT k φ f).1 x =
      -v₀ * addCircleDeriv (fun y ↦ f.1 y * (1 - φ * gtDensity f.1 f.2 y)) x +
        DT * addCircleDeriv (addCircleDeriv f.1) x + k * (f.2 x - f.1 x) := by
  rfl

@[simp, grind =]
theorem unrescaledGTRHS_snd (v₀ DT k φ : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) (x : UnitAddCircle) :
    (unrescaledGTRHS v₀ DT k φ f).2 x =
      v₀ * addCircleDeriv (fun y ↦ f.2 y * (1 - φ * gtDensity f.1 f.2 y)) x +
        DT * addCircleDeriv (addCircleDeriv f.2) x + k * (f.1 x - f.2 x) := by
  rfl

/-- Substituting the leading-order repulsive contact fluxes `gtContactFluxR` and `gtContactFluxL`
into the one-particle hierarchy flux divergence equations produces `unrescaledGTRHS` identically
for every `C²` density pair. -/
theorem unrescaledGTRHS_eq_contactFluxForm (v₀ DT k φ : ℝ)
    {f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)} (hf : IsSmoothGTPair 2 f) :
    (fun x ↦ addCircleDeriv
        (fun y ↦ DT * addCircleDeriv f.1 y - v₀ * f.1 y + gtContactFluxR v₀ φ f.1 f.2 y) x +
        k * (f.2 x - f.1 x),
     fun x ↦ addCircleDeriv
        (fun y ↦ DT * addCircleDeriv f.2 y + v₀ * f.2 y + gtContactFluxL v₀ φ f.1 f.2 y) x +
        k * (f.1 x - f.2 x)) = unrescaledGTRHS v₀ DT k φ f := by
  have hf1_1 : IsSmoothCircle 1 f.1 := isSmoothCircle_of_le hf.1 (by norm_num)
  have hf2_1 : IsSmoothCircle 1 f.2 := isSmoothCircle_of_le hf.2 (by norm_num)
  have hdf1 : IsSmoothCircle 1 (addCircleDeriv f.1) := isSmoothCircle_one_addCircleDeriv hf.1
  have hdf2 : IsSmoothCircle 1 (addCircleDeriv f.2) := isSmoothCircle_one_addCircleDeriv hf.2
  have hρ : IsSmoothCircle 1 (gtDensity f.1 f.2) := hf1_1.gtDensity hf2_1
  have hmob : IsSmoothCircle 1 (fun y ↦ 1 - φ * gtDensity f.1 f.2 y) :=
    (isSmoothCircle_const 1 1).sub (hρ.const_mul φ)
  have hfluxR : IsSmoothCircle 1 (fun y ↦ f.1 y * (1 - φ * gtDensity f.1 f.2 y)) :=
    hf1_1.mul hmob
  have hfluxL : IsSmoothCircle 1 (fun y ↦ f.2 y * (1 - φ * gtDensity f.1 f.2 y)) :=
    hf2_1.mul hmob
  ext x
  · dsimp only
    have hrew : (fun y ↦ DT * addCircleDeriv f.1 y - v₀ * f.1 y +
          gtContactFluxR v₀ φ f.1 f.2 y) =
        fun y ↦ DT * addCircleDeriv f.1 y -
          v₀ * (f.1 y * (1 - φ * gtDensity f.1 f.2 y)) :=
      funext fun y ↦ by simp [gtContactFluxR_apply]; ring
    rw [unrescaledGTRHS_fst, hrew,
      addCircleDeriv_sub_eq (hdf1.const_mul DT) (hfluxR.const_mul v₀),
      addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq]
    ring
  · dsimp only
    have hrew : (fun y ↦ DT * addCircleDeriv f.2 y + v₀ * f.2 y +
          gtContactFluxL v₀ φ f.1 f.2 y) =
        fun y ↦ DT * addCircleDeriv f.2 y +
          v₀ * (f.2 y * (1 - φ * gtDensity f.1 f.2 y)) :=
      funext fun y ↦ by simp [gtContactFluxL_apply]; ring
    rw [unrescaledGTRHS_snd, hrew,
      addCircleDeriv_add_eq (hdf2.const_mul DT) (hfluxL.const_mul v₀),
      addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq]
    ring

/-- Summing the right- and left-moving crowded Goldstein–Taylor equations eliminates tumbling and
yields the one-dimensional continuity equation `∂_t ρ = -v₀ ∂_x [(1 - φ ρ) p] + D_T ∂_{xx} ρ`. -/
theorem unrescaledGTRHS_sum_eq_continuity (v₀ DT k φ : ℝ)
    {f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)} (hf : IsSmoothGTPair 2 f)
    (x : UnitAddCircle) :
    (unrescaledGTRHS v₀ DT k φ f).1 x + (unrescaledGTRHS v₀ DT k φ f).2 x =
      -v₀ * addCircleDeriv
          (fun y ↦ (1 - φ * gtDensity f.1 f.2 y) * gtPolarisation f.1 f.2 y) x +
        DT * addCircleDeriv (addCircleDeriv (gtDensity f.1 f.2)) x := by
  have hf1_1 : IsSmoothCircle 1 f.1 := isSmoothCircle_of_le hf.1 (by norm_num)
  have hf2_1 : IsSmoothCircle 1 f.2 := isSmoothCircle_of_le hf.2 (by norm_num)
  have hdf1 : IsSmoothCircle 1 (addCircleDeriv f.1) := isSmoothCircle_one_addCircleDeriv hf.1
  have hdf2 : IsSmoothCircle 1 (addCircleDeriv f.2) := isSmoothCircle_one_addCircleDeriv hf.2
  have hρ : IsSmoothCircle 1 (gtDensity f.1 f.2) := hf1_1.gtDensity hf2_1
  have hmob : IsSmoothCircle 1 (fun y ↦ 1 - φ * gtDensity f.1 f.2 y) :=
    (isSmoothCircle_const 1 1).sub (hρ.const_mul φ)
  have hfluxR : IsSmoothCircle 1 (fun y ↦ f.1 y * (1 - φ * gtDensity f.1 f.2 y)) :=
    hf1_1.mul hmob
  have hfluxL : IsSmoothCircle 1 (fun y ↦ f.2 y * (1 - φ * gtDensity f.1 f.2 y)) :=
    hf2_1.mul hmob
  have hdiff : (fun y ↦ (1 - φ * gtDensity f.1 f.2 y) * gtPolarisation f.1 f.2 y) =
      fun y ↦ f.1 y * (1 - φ * gtDensity f.1 f.2 y) -
        f.2 y * (1 - φ * gtDensity f.1 f.2 y) :=
    funext fun y ↦ by simp [gtPolarisation_apply]; ring
  have hdρ : addCircleDeriv (gtDensity f.1 f.2) =
      fun y ↦ addCircleDeriv f.1 y + addCircleDeriv f.2 y :=
    funext fun y ↦ by
      rw [gtDensity_def]
      exact addCircleDeriv_add_eq hf1_1 hf2_1 y
  rw [unrescaledGTRHS_fst, unrescaledGTRHS_snd, hdiff,
    addCircleDeriv_sub_eq hfluxR hfluxL, hdρ, addCircleDeriv_add_eq hdf1 hdf2]
  ring

/-- Conservation of total particle mass on `UnitAddCircle` for the unrescaled crowded
Goldstein–Taylor system. -/
theorem integral_unrescaledGTRHS_sum_eq_zero (v₀ DT k φ : ℝ)
    {f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)} (hf : IsSmoothGTPair 2 f) :
    (∫ x : UnitAddCircle,
      ((unrescaledGTRHS v₀ DT k φ f).1 x + (unrescaledGTRHS v₀ DT k φ f).2 x)) = 0 := by
  have hf1_1 : IsSmoothCircle 1 f.1 := isSmoothCircle_of_le hf.1 (by norm_num)
  have hf2_1 : IsSmoothCircle 1 f.2 := isSmoothCircle_of_le hf.2 (by norm_num)
  have hρ : IsSmoothCircle 1 (gtDensity f.1 f.2) := hf1_1.gtDensity hf2_1
  have hp : IsSmoothCircle 1 (gtPolarisation f.1 f.2) := hf1_1.gtPolarisation hf2_1
  have hflux : IsSmoothCircle 1
      (fun y ↦ (1 - φ * gtDensity f.1 f.2 y) * gtPolarisation f.1 f.2 y) :=
    ((isSmoothCircle_const 1 1).sub (hρ.const_mul φ)).mul hp
  have hdρ : IsSmoothCircle 1 (addCircleDeriv (gtDensity f.1 f.2)) :=
    isSmoothCircle_one_addCircleDeriv (hf.1.gtDensity hf.2)
  simp_rw [unrescaledGTRHS_sum_eq_continuity v₀ DT k φ hf]
  have hi1 : Integrable (fun x ↦ -v₀ * addCircleDeriv
      (fun y ↦ (1 - φ * gtDensity f.1 f.2 y) * gtPolarisation f.1 f.2 y) x) :=
    integrable_of_continuous_circle (continuous_const.mul hflux.continuous_addCircleDeriv)
  have hi2 : Integrable (fun x ↦ DT * addCircleDeriv (addCircleDeriv (gtDensity f.1 f.2)) x) :=
    integrable_of_continuous_circle (continuous_const.mul hdρ.continuous_addCircleDeriv)
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    hflux.integral_addCircleDeriv_eq_zero, hdρ.integral_addCircleDeriv_eq_zero]
  ring

/-- Right-hand side of the non-dimensionalized one-dimensional crowded Goldstein–Taylor model
`∂_t f_θ = ∂_{xx} f_θ - e_θ p - Pe ∂_x [f_θ (1 - ρ) e_θ]` on `UnitAddCircle`. -/
def rescaledGTRHS (Pe : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ) :=
  (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x -
      Pe * addCircleDeriv (fun y ↦ f.1 y * (1 - gtDensity f.1 f.2 y)) x,
   fun x ↦ addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x +
      Pe * addCircleDeriv (fun y ↦ f.2 y * (1 - gtDensity f.1 f.2 y)) x)

theorem rescaledGTRHS_def (Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    rescaledGTRHS Pe f =
      (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x -
          Pe * addCircleDeriv (fun y ↦ f.1 y * (1 - gtDensity f.1 f.2 y)) x,
       fun x ↦ addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x +
          Pe * addCircleDeriv (fun y ↦ f.2 y * (1 - gtDensity f.1 f.2 y)) x) := by
  rfl

@[simp, grind =]
theorem rescaledGTRHS_fst (Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (rescaledGTRHS Pe f).1 x =
      addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x -
        Pe * addCircleDeriv (fun y ↦ f.1 y * (1 - gtDensity f.1 f.2 y)) x := by
  rfl

@[simp, grind =]
theorem rescaledGTRHS_snd (Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (rescaledGTRHS Pe f).2 x =
      addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x +
        Pe * addCircleDeriv (fun y ↦ f.2 y * (1 - gtDensity f.1 f.2 y)) x := by
  rfl

/-- Spatially homogeneous stationary state `(φ / 2, φ / 2)` of total density `φ` and zero
polarisation on `UnitAddCircle`. -/
def gtHomogeneousState (φ : ℝ) : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ) :=
  (fun _ ↦ φ / 2, fun _ ↦ φ / 2)

theorem gtHomogeneousState_def (φ : ℝ) :
    gtHomogeneousState φ = (fun _ ↦ φ / 2, fun _ ↦ φ / 2) := by
  rfl

@[simp, grind =]
theorem gtHomogeneousState_fst (φ : ℝ) (x : UnitAddCircle) :
    (gtHomogeneousState φ).1 x = φ / 2 := by
  rfl

@[simp, grind =]
theorem gtHomogeneousState_snd (φ : ℝ) (x : UnitAddCircle) :
    (gtHomogeneousState φ).2 x = φ / 2 := by
  rfl

/-- Total density of `gtHomogeneousState φ` equals `φ` everywhere and its polarisation vanishes. -/
theorem gtHomogeneousState_moments (φ : ℝ) (x : UnitAddCircle) :
    gtDensity (gtHomogeneousState φ).1 (gtHomogeneousState φ).2 x = φ ∧
      gtPolarisation (gtHomogeneousState φ).1 (gtHomogeneousState φ).2 x = 0 := by
  simp [gtDensity_apply, gtPolarisation_apply]

/-- Stationarity of `gtHomogeneousState φ` under `rescaledGTRHS Pe`. -/
theorem rescaledGTRHS_gtHomogeneousState (Pe φ : ℝ) :
    rescaledGTRHS Pe (gtHomogeneousState φ) = (0, 0) := by
  ext x <;> simp [rescaledGTRHS_fst, rescaledGTRHS_snd]

/-! ### Full Linearized Operator `L`, Formal Adjoint `L*`, and Symmetric Part `L^S` -/

/-- Full linearized Goldstein–Taylor operator
`L(f)_θ = ∂_{xx} f_θ - e_θ p - Pe ∂_x [(1 - φ) f_θ e_θ - (φ / 2) ρ e_θ]` around `(φ / 2, φ / 2)`. -/
def gtLinearizedOp (φ Pe : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ) :=
  (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x -
      Pe * addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x,
   fun x ↦ addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x -
      Pe * addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x)

theorem gtLinearizedOp_def (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    gtLinearizedOp φ Pe f =
      (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x -
          Pe * addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x,
       fun x ↦ addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x -
          Pe * addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x) := by
  rfl

@[simp, grind =]
theorem gtLinearizedOp_fst (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (gtLinearizedOp φ Pe f).1 x =
      addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x -
        Pe * addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x := by
  rfl

@[simp, grind =]
theorem gtLinearizedOp_snd (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (gtLinearizedOp φ Pe f).2 x =
      addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x -
        Pe * addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x := by
  rfl

/-- Gateaux linearization of the right-moving component of `rescaledGTRHS Pe` around
`gtHomogeneousState φ` at perturbation amplitude `δ = 0`. -/
theorem hasDerivAt_rescaledGTRHS_fst (φ Pe : ℝ)
    {f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)} (hf : IsSmoothGTPair 1 f)
    (x : UnitAddCircle) :
    HasDerivAt
      (fun δ : ℝ ↦ (rescaledGTRHS Pe (fun y ↦ φ / 2 + δ * f.1 y,
          fun y ↦ φ / 2 + δ * f.2 y)).1 x)
      ((gtLinearizedOp φ Pe f).1 x) 0 := by
  have hρ : IsSmoothCircle 1 (gtDensity f.1 f.2) := hf.1.gtDensity hf.2
  have hlin : IsSmoothCircle 1 (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) :=
    (hf.1.const_mul (1 - φ)).sub (hρ.const_mul (φ / 2))
  have hquad : IsSmoothCircle 1 (fun y ↦ f.1 y * gtDensity f.1 f.2 y) :=
    hf.1.mul hρ
  have heval : (fun δ : ℝ ↦ (rescaledGTRHS Pe (fun y ↦ φ / 2 + δ * f.1 y,
        fun y ↦ φ / 2 + δ * f.2 y)).1 x) =
      fun δ : ℝ ↦ δ * (gtLinearizedOp φ Pe f).1 x +
        δ ^ 2 * (Pe * addCircleDeriv (fun y ↦ f.1 y * gtDensity f.1 f.2 y) x) := by
    ext δ
    have hd2 : addCircleDeriv (addCircleDeriv (fun y ↦ φ / 2 + δ * f.1 y)) x =
        δ * addCircleDeriv (addCircleDeriv f.1) x := by
      have hd1 : addCircleDeriv (fun y ↦ φ / 2 + δ * f.1 y) =
          fun y ↦ δ * addCircleDeriv f.1 y :=
        funext fun y ↦ by rw [addCircleDeriv_const_add_eq, addCircleDeriv_const_mul_eq]
      rw [hd1, addCircleDeriv_const_mul_eq]
    have hnl : (fun y ↦ (φ / 2 + δ * f.1 y) *
          (1 - gtDensity (fun z ↦ φ / 2 + δ * f.1 z) (fun z ↦ φ / 2 + δ * f.2 z) y)) =
        fun y ↦ φ * (1 - φ) / 2 +
          (δ * ((1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) -
            δ ^ 2 * (f.1 y * gtDensity f.1 f.2 y)) :=
      funext fun y ↦ by simp [gtDensity_apply]; ring
    rw [rescaledGTRHS_fst, gtLinearizedOp_fst, hd2, hnl, addCircleDeriv_const_add_eq,
      addCircleDeriv_sub_eq (hlin.const_mul δ) (hquad.const_mul (δ ^ 2)),
      addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq]
    simp [gtPolarisation_apply]
    ring
  rw [heval]
  have h1 : HasDerivAt (fun δ : ℝ ↦ δ * (gtLinearizedOp φ Pe f).1 x)
      (1 * (gtLinearizedOp φ Pe f).1 x) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul_const _
  have h2 : HasDerivAt
      (fun δ : ℝ ↦ δ ^ 2 * (Pe * addCircleDeriv (fun y ↦ f.1 y * gtDensity f.1 f.2 y) x))
      (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) *
        (Pe * addCircleDeriv (fun y ↦ f.1 y * gtDensity f.1 f.2 y) x)) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
  exact (h1.add h2).congr_deriv (by ring)

/-- Gateaux linearization of the left-moving component of `rescaledGTRHS Pe` around
`gtHomogeneousState φ` at perturbation amplitude `δ = 0`. -/
theorem hasDerivAt_rescaledGTRHS_snd (φ Pe : ℝ)
    {f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)} (hf : IsSmoothGTPair 1 f)
    (x : UnitAddCircle) :
    HasDerivAt
      (fun δ : ℝ ↦ (rescaledGTRHS Pe (fun y ↦ φ / 2 + δ * f.1 y,
          fun y ↦ φ / 2 + δ * f.2 y)).2 x)
      ((gtLinearizedOp φ Pe f).2 x) 0 := by
  have hρ : IsSmoothCircle 1 (gtDensity f.1 f.2) := hf.1.gtDensity hf.2
  have hlin : IsSmoothCircle 1 (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) :=
    (hf.2.const_mul (-(1 - φ))).add (hρ.const_mul (φ / 2))
  have hquad : IsSmoothCircle 1 (fun y ↦ f.2 y * gtDensity f.1 f.2 y) :=
    hf.2.mul hρ
  have heval : (fun δ : ℝ ↦ (rescaledGTRHS Pe (fun y ↦ φ / 2 + δ * f.1 y,
        fun y ↦ φ / 2 + δ * f.2 y)).2 x) =
      fun δ : ℝ ↦ δ * (gtLinearizedOp φ Pe f).2 x -
        δ ^ 2 * (Pe * addCircleDeriv (fun y ↦ f.2 y * gtDensity f.1 f.2 y) x) := by
    ext δ
    have hd2 : addCircleDeriv (addCircleDeriv (fun y ↦ φ / 2 + δ * f.2 y)) x =
        δ * addCircleDeriv (addCircleDeriv f.2) x := by
      have hd1 : addCircleDeriv (fun y ↦ φ / 2 + δ * f.2 y) =
          fun y ↦ δ * addCircleDeriv f.2 y :=
        funext fun y ↦ by rw [addCircleDeriv_const_add_eq, addCircleDeriv_const_mul_eq]
      rw [hd1, addCircleDeriv_const_mul_eq]
    have hnl : (fun y ↦ (φ / 2 + δ * f.2 y) *
          (1 - gtDensity (fun z ↦ φ / 2 + δ * f.1 z) (fun z ↦ φ / 2 + δ * f.2 z) y)) =
        fun y ↦ φ * (1 - φ) / 2 +
          ((-δ) * (-(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) -
            δ ^ 2 * (f.2 y * gtDensity f.1 f.2 y)) :=
      funext fun y ↦ by simp [gtDensity_apply]; ring
    rw [rescaledGTRHS_snd, gtLinearizedOp_snd, hd2, hnl, addCircleDeriv_const_add_eq,
      addCircleDeriv_sub_eq (hlin.const_mul (-δ)) (hquad.const_mul (δ ^ 2)),
      addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq]
    simp [gtPolarisation_apply]
    ring
  rw [heval]
  have h1 : HasDerivAt (fun δ : ℝ ↦ δ * (gtLinearizedOp φ Pe f).2 x)
      (1 * (gtLinearizedOp φ Pe f).2 x) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul_const _
  have h2 : HasDerivAt
      (fun δ : ℝ ↦ δ ^ 2 * (Pe * addCircleDeriv (fun y ↦ f.2 y * gtDensity f.1 f.2 y) x))
      (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) *
        (Pe * addCircleDeriv (fun y ↦ f.2 y * gtDensity f.1 f.2 y) x)) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
  exact (h1.sub h2).congr_deriv (by ring)

/-- Formal `L²` adjoint `L*(f)_θ = ∂_{xx} f_θ - e_θ p + Pe ∂_x [(1 - φ) f_θ e_θ - (φ / 2) p]`
of `gtLinearizedOp φ Pe`. -/
def gtAdjointOp (φ Pe : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ) :=
  (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x +
      Pe * addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtPolarisation f.1 f.2 y) x,
   fun x ↦ addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x +
      Pe * addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y - (φ / 2) * gtPolarisation f.1 f.2 y) x)

theorem gtAdjointOp_def (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    gtAdjointOp φ Pe f =
      (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x +
          Pe * addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtPolarisation f.1 f.2 y) x,
       fun x ↦ addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x +
          Pe * addCircleDeriv
            (fun y ↦ -(1 - φ) * f.2 y - (φ / 2) * gtPolarisation f.1 f.2 y) x) := by
  rfl

@[simp, grind =]
theorem gtAdjointOp_fst (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (gtAdjointOp φ Pe f).1 x =
      addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x +
        Pe * addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtPolarisation f.1 f.2 y) x := by
  rfl

@[simp, grind =]
theorem gtAdjointOp_snd (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (gtAdjointOp φ Pe f).2 x =
      addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x +
        Pe * addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y - (φ / 2) * gtPolarisation f.1 f.2 y) x := by
  rfl

/-- Symmetric part `L^S(f)_θ = ∂_{xx} f_θ - e_θ p + (Pe φ / 4) ∂_x [ρ e_θ - p]` of
`gtLinearizedOp φ Pe`. -/
def gtSymmetricOp (φ Pe : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ) :=
  (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x +
      (Pe * φ / 4) * addCircleDeriv (fun y ↦ gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) x,
   fun x ↦ addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x +
      (Pe * φ / 4) * addCircleDeriv (fun y ↦ -gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) x)

theorem gtSymmetricOp_def (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    gtSymmetricOp φ Pe f =
      (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x +
          (Pe * φ / 4) * addCircleDeriv (fun y ↦ gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) x,
       fun x ↦ addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x +
          (Pe * φ / 4) *
            addCircleDeriv (fun y ↦ -gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) x) := by
  rfl

@[simp, grind =]
theorem gtSymmetricOp_fst (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (gtSymmetricOp φ Pe f).1 x =
      addCircleDeriv (addCircleDeriv f.1) x - gtPolarisation f.1 f.2 x +
        (Pe * φ / 4) *
          addCircleDeriv (fun y ↦ gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) x := by
  rfl

@[simp, grind =]
theorem gtSymmetricOp_snd (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (gtSymmetricOp φ Pe f).2 x =
      addCircleDeriv (addCircleDeriv f.2) x + gtPolarisation f.1 f.2 x +
        (Pe * φ / 4) *
          addCircleDeriv (fun y ↦ -gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) x := by
  rfl

/-- Antisymmetric part `L^{AS}(f) = (L(f) - L*(f)) / 2` of `gtLinearizedOp φ Pe`. -/
def gtAntisymmetricOp (φ Pe : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ) :=
  (fun x ↦ ((gtLinearizedOp φ Pe f).1 x - (gtAdjointOp φ Pe f).1 x) / 2,
   fun x ↦ ((gtLinearizedOp φ Pe f).2 x - (gtAdjointOp φ Pe f).2 x) / 2)

theorem gtAntisymmetricOp_def (φ Pe : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    gtAntisymmetricOp φ Pe f =
      (fun x ↦ ((gtLinearizedOp φ Pe f).1 x - (gtAdjointOp φ Pe f).1 x) / 2,
       fun x ↦ ((gtLinearizedOp φ Pe f).2 x - (gtAdjointOp φ Pe f).2 x) / 2) := by
  rfl

@[simp, grind =]
theorem gtAntisymmetricOp_fst (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (gtAntisymmetricOp φ Pe f).1 x =
      ((gtLinearizedOp φ Pe f).1 x - (gtAdjointOp φ Pe f).1 x) / 2 := by
  rfl

@[simp, grind =]
theorem gtAntisymmetricOp_snd (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (x : UnitAddCircle) :
    (gtAntisymmetricOp φ Pe f).2 x =
      ((gtLinearizedOp φ Pe f).2 x - (gtAdjointOp φ Pe f).2 x) / 2 := by
  rfl

/-- Real two-component `L²` inner product on `UnitAddCircle`. -/
def gtInner (f g : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) : ℝ :=
  (∫ x : UnitAddCircle, f.1 x * g.1 x) + ∫ x : UnitAddCircle, f.2 x * g.2 x

theorem gtInner_def (f g : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    gtInner f g = (∫ x : UnitAddCircle, f.1 x * g.1 x) + ∫ x : UnitAddCircle, f.2 x * g.2 x := by
  rfl

@[simp, grind =]
theorem gtInner_apply (f g : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    gtInner f g = (∫ x : UnitAddCircle, f.1 x * g.1 x) + ∫ x : UnitAddCircle, f.2 x * g.2 x := by
  rfl

/-- Symmetry `⟨f, g⟩ = ⟨g, f⟩` of the real `L²` inner product `gtInner`. -/
theorem gtInner_comm (f g : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    gtInner f g = gtInner g f := by
  simp only [gtInner_apply]
  congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma integral_addCircleDeriv_two_mul {u v : UnitAddCircle → ℝ}
    (hu : IsSmoothCircle 2 u) (hv : IsSmoothCircle 2 v) :
    (∫ x : UnitAddCircle, addCircleDeriv (addCircleDeriv u) x * v x) =
      ∫ x : UnitAddCircle, u x * addCircleDeriv (addCircleDeriv v) x := by
  have hu1 : IsSmoothCircle 1 u := isSmoothCircle_of_le hu (by norm_num)
  have hv1 : IsSmoothCircle 1 v := isSmoothCircle_of_le hv (by norm_num)
  have hdu : IsSmoothCircle 1 (addCircleDeriv u) := isSmoothCircle_one_addCircleDeriv hu
  have hdv : IsSmoothCircle 1 (addCircleDeriv v) := isSmoothCircle_one_addCircleDeriv hv
  have h1 : (∫ x : UnitAddCircle, addCircleDeriv (addCircleDeriv u) x * v x) =
      ∫ x : UnitAddCircle, v x * addCircleDeriv (addCircleDeriv u) x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have h2 := hv1.integral_mul_addCircleDeriv hdu
  have h3 : (∫ x : UnitAddCircle, addCircleDeriv v x * addCircleDeriv u x) =
      ∫ x : UnitAddCircle, addCircleDeriv u x * addCircleDeriv v x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have h4 := hu1.integral_mul_addCircleDeriv hdv
  linarith

/-- Pointwise identity `(L f + L* f) / 2 = L^S f` for every `C¹` density pair `f`. -/
theorem gtSymmetricOp_eq_half_add_adjoint (φ Pe : ℝ)
    {f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)} (hf : IsSmoothGTPair 1 f) :
    ((gtLinearizedOp φ Pe f + gtAdjointOp φ Pe f) / 2) = gtSymmetricOp φ Pe f := by
  have hρ : IsSmoothCircle 1 (gtDensity f.1 f.2) := hf.1.gtDensity hf.2
  have hp : IsSmoothCircle 1 (gtPolarisation f.1 f.2) := hf.1.gtPolarisation hf.2
  have huR : IsSmoothCircle 1 (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) :=
    (hf.1.const_mul (1 - φ)).sub (hρ.const_mul (φ / 2))
  have hvR : IsSmoothCircle 1 (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtPolarisation f.1 f.2 y) :=
    (hf.1.const_mul (1 - φ)).sub (hp.const_mul (φ / 2))
  have huL : IsSmoothCircle 1 (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) :=
    (hf.2.const_mul (-(1 - φ))).add (hρ.const_mul (φ / 2))
  have hvL : IsSmoothCircle 1 (fun y ↦ -(1 - φ) * f.2 y - (φ / 2) * gtPolarisation f.1 f.2 y) :=
    (hf.2.const_mul (-(1 - φ))).sub (hp.const_mul (φ / 2))
  ext x
  · change ((gtLinearizedOp φ Pe f).1 x + (gtAdjointOp φ Pe f).1 x) / 2 =
      (gtSymmetricOp φ Pe f).1 x
    have hdiff : addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtPolarisation f.1 f.2 y) x -
          addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x =
        (φ / 2) * addCircleDeriv (fun y ↦ gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) x := by
      rw [← addCircleDeriv_sub_eq hvR huR]
      have hfn : (fun y ↦ ((1 - φ) * f.1 y - (φ / 2) * gtPolarisation f.1 f.2 y) -
            ((1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y)) =
          fun y ↦ (φ / 2) * (gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) :=
        funext fun y ↦ by ring
      rw [hfn, addCircleDeriv_const_mul_eq]
    rw [gtLinearizedOp_fst, gtAdjointOp_fst, gtSymmetricOp_fst]
    linarith [congrArg (Pe * ·) hdiff]
  · change ((gtLinearizedOp φ Pe f).2 x + (gtAdjointOp φ Pe f).2 x) / 2 =
      (gtSymmetricOp φ Pe f).2 x
    have hdiff : addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y - (φ / 2) * gtPolarisation f.1 f.2 y) x -
          addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x =
        (φ / 2) * addCircleDeriv (fun y ↦ -gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) x := by
      rw [← addCircleDeriv_sub_eq hvL huL]
      have hfn : (fun y ↦ (-(1 - φ) * f.2 y - (φ / 2) * gtPolarisation f.1 f.2 y) -
            (-(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y)) =
          fun y ↦ (φ / 2) * (-gtDensity f.1 f.2 y - gtPolarisation f.1 f.2 y) :=
        funext fun y ↦ by ring
      rw [hfn, addCircleDeriv_const_mul_eq]
    rw [gtLinearizedOp_snd, gtAdjointOp_snd, gtSymmetricOp_snd]
    linarith [congrArg (Pe * ·) hdiff]

/-- Exact `L²` adjointness `⟨L f, g⟩ = ⟨f, L* g⟩` on `UnitAddCircle` for `C²` pairs `f, g`. -/
theorem gtInner_gtLinearizedOp_eq_adjoint (φ Pe : ℝ)
    {f g : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)}
    (hf : IsSmoothGTPair 2 f) (hg : IsSmoothGTPair 2 g) :
    gtInner (gtLinearizedOp φ Pe f) g = gtInner f (gtAdjointOp φ Pe g) := by
  have hf1 : IsSmoothCircle 1 f.1 := isSmoothCircle_of_le hf.1 (by norm_num)
  have hf2 : IsSmoothCircle 1 f.2 := isSmoothCircle_of_le hf.2 (by norm_num)
  have hg1 : IsSmoothCircle 1 g.1 := isSmoothCircle_of_le hg.1 (by norm_num)
  have hg2 : IsSmoothCircle 1 g.2 := isSmoothCircle_of_le hg.2 (by norm_num)
  have hdf1 : IsSmoothCircle 1 (addCircleDeriv f.1) := isSmoothCircle_one_addCircleDeriv hf.1
  have hdf2 : IsSmoothCircle 1 (addCircleDeriv f.2) := isSmoothCircle_one_addCircleDeriv hf.2
  have hdg1 : IsSmoothCircle 1 (addCircleDeriv g.1) := isSmoothCircle_one_addCircleDeriv hg.1
  have hdg2 : IsSmoothCircle 1 (addCircleDeriv g.2) := isSmoothCircle_one_addCircleDeriv hg.2
  have hf1c := continuous_of_isSmoothCircle hf1
  have hf2c := continuous_of_isSmoothCircle hf2
  have hg1c := continuous_of_isSmoothCircle hg1
  have hg2c := continuous_of_isSmoothCircle hg2
  have hfp := hf1.gtPolarisation hf2
  have hgp := hg1.gtPolarisation hg2
  have hfpc := continuous_of_isSmoothCircle hfp
  have hgpc := continuous_of_isSmoothCircle hgp
  have hdd1 := integral_addCircleDeriv_two_mul hf.1 hg.1
  have hdd2 := integral_addCircleDeriv_two_mul hf.2 hg.2
  have huR : IsSmoothCircle 1 (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) :=
    (hf1.const_mul (1 - φ)).sub ((hf1.gtDensity hf2).const_mul (φ / 2))
  have huL : IsSmoothCircle 1 (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) :=
    (hf2.const_mul (-(1 - φ))).add ((hf1.gtDensity hf2).const_mul (φ / 2))
  have hvR : IsSmoothCircle 1 (fun y ↦ (1 - φ) * g.1 y - (φ / 2) * gtPolarisation g.1 g.2 y) :=
    (hg1.const_mul (1 - φ)).sub (hgp.const_mul (φ / 2))
  have hvL : IsSmoothCircle 1 (fun y ↦ -(1 - φ) * g.2 y - (φ / 2) * gtPolarisation g.1 g.2 y) :=
    (hg2.const_mul (-(1 - φ))).sub (hgp.const_mul (φ / 2))
  have hibpR : (∫ x : UnitAddCircle,
        addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x * g.1 x) =
      -∫ x : UnitAddCircle,
        ((1 - φ) * f.1 x - (φ / 2) * gtDensity f.1 f.2 x) * addCircleDeriv g.1 x := by
    rw [show (∫ x : UnitAddCircle,
          addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x * g.1 x) =
        ∫ x : UnitAddCircle,
          g.1 x * addCircleDeriv (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x from
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _),
      hg1.integral_mul_addCircleDeriv huR]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hibpL : (∫ x : UnitAddCircle,
        addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x * g.2 x) =
      -∫ x : UnitAddCircle,
        (-(1 - φ) * f.2 x + (φ / 2) * gtDensity f.1 f.2 x) * addCircleDeriv g.2 x := by
    rw [show (∫ x : UnitAddCircle,
          addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x * g.2 x) =
        ∫ x : UnitAddCircle,
          g.2 x * addCircleDeriv (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x from
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _),
      hg2.integral_mul_addCircleDeriv huL]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hdvR : ∀ x : UnitAddCircle,
      addCircleDeriv (fun y ↦ (1 - φ) * g.1 y - (φ / 2) * gtPolarisation g.1 g.2 y) x =
        (1 - φ) * addCircleDeriv g.1 x -
          (φ / 2) * (addCircleDeriv g.1 x - addCircleDeriv g.2 x) := fun x ↦ by
    rw [addCircleDeriv_sub_eq (hg1.const_mul (1 - φ)) (hgp.const_mul (φ / 2)),
      addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq, gtPolarisation_def,
      addCircleDeriv_sub_eq hg1 hg2]
  have hdvL : ∀ x : UnitAddCircle,
      addCircleDeriv (fun y ↦ -(1 - φ) * g.2 y - (φ / 2) * gtPolarisation g.1 g.2 y) x =
        -(1 - φ) * addCircleDeriv g.2 x -
          (φ / 2) * (addCircleDeriv g.1 x - addCircleDeriv g.2 x) := fun x ↦ by
    rw [addCircleDeriv_sub_eq (hg2.const_mul (-(1 - φ))) (hgp.const_mul (φ / 2)),
      addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq, gtPolarisation_def,
      addCircleDeriv_sub_eq hg1 hg2]
  rw [gtInner_apply, gtInner_apply]
  have hsplitL1 : (∫ x : UnitAddCircle, (gtLinearizedOp φ Pe f).1 x * g.1 x) =
      (∫ x, addCircleDeriv (addCircleDeriv f.1) x * g.1 x) -
        (∫ x, gtPolarisation f.1 f.2 x * g.1 x) -
        Pe * ∫ x, addCircleDeriv
          (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x * g.1 x := by
    have heq : (fun x ↦ (gtLinearizedOp φ Pe f).1 x * g.1 x) =
        fun x ↦ (addCircleDeriv (addCircleDeriv f.1) x * g.1 x -
          gtPolarisation f.1 f.2 x * g.1 x) -
          Pe * (addCircleDeriv
            (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x * g.1 x) :=
      funext fun x ↦ by rw [gtLinearizedOp_fst]; ring
    have i1 : Integrable (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x * g.1 x) :=
      integrable_of_continuous_circle (hdf1.continuous_addCircleDeriv.mul hg1c)
    have i2 : Integrable (fun x ↦ gtPolarisation f.1 f.2 x * g.1 x) :=
      integrable_of_continuous_circle (hfpc.mul hg1c)
    have i3 : Integrable (fun x ↦ Pe * (addCircleDeriv
        (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) x * g.1 x)) :=
      integrable_of_continuous_circle
        (continuous_const.mul (huR.continuous_addCircleDeriv.mul hg1c))
    have i12 : Integrable (fun x ↦ addCircleDeriv (addCircleDeriv f.1) x * g.1 x -
        gtPolarisation f.1 f.2 x * g.1 x) := i1.sub i2
    rw [heq, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul]
  have hsplitL2 : (∫ x : UnitAddCircle, (gtLinearizedOp φ Pe f).2 x * g.2 x) =
      (∫ x, addCircleDeriv (addCircleDeriv f.2) x * g.2 x) +
        (∫ x, gtPolarisation f.1 f.2 x * g.2 x) -
        Pe * ∫ x, addCircleDeriv
          (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x * g.2 x := by
    have heq : (fun x ↦ (gtLinearizedOp φ Pe f).2 x * g.2 x) =
        fun x ↦ (addCircleDeriv (addCircleDeriv f.2) x * g.2 x +
          gtPolarisation f.1 f.2 x * g.2 x) -
          Pe * (addCircleDeriv
            (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x * g.2 x) :=
      funext fun x ↦ by rw [gtLinearizedOp_snd]; ring
    have i1 : Integrable (fun x ↦ addCircleDeriv (addCircleDeriv f.2) x * g.2 x) :=
      integrable_of_continuous_circle (hdf2.continuous_addCircleDeriv.mul hg2c)
    have i2 : Integrable (fun x ↦ gtPolarisation f.1 f.2 x * g.2 x) :=
      integrable_of_continuous_circle (hfpc.mul hg2c)
    have i3 : Integrable (fun x ↦ Pe * (addCircleDeriv
        (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) x * g.2 x)) :=
      integrable_of_continuous_circle
        (continuous_const.mul (huL.continuous_addCircleDeriv.mul hg2c))
    have i12 : Integrable (fun x ↦ addCircleDeriv (addCircleDeriv f.2) x * g.2 x +
        gtPolarisation f.1 f.2 x * g.2 x) := i1.add i2
    rw [heq, integral_sub i12 i3, integral_add i1 i2, integral_const_mul]
  have hsplitR1 : (∫ x : UnitAddCircle, f.1 x * (gtAdjointOp φ Pe g).1 x) =
      (∫ x, f.1 x * addCircleDeriv (addCircleDeriv g.1) x) -
        (∫ x, f.1 x * gtPolarisation g.1 g.2 x) +
        Pe * ∫ x, f.1 x * addCircleDeriv
          (fun y ↦ (1 - φ) * g.1 y - (φ / 2) * gtPolarisation g.1 g.2 y) x := by
    have heq : (fun x ↦ f.1 x * (gtAdjointOp φ Pe g).1 x) =
        fun x ↦ (f.1 x * addCircleDeriv (addCircleDeriv g.1) x -
          f.1 x * gtPolarisation g.1 g.2 x) +
          Pe * (f.1 x * addCircleDeriv
            (fun y ↦ (1 - φ) * g.1 y - (φ / 2) * gtPolarisation g.1 g.2 y) x) :=
      funext fun x ↦ by rw [gtAdjointOp_fst]; ring
    have i1 : Integrable (fun x ↦ f.1 x * addCircleDeriv (addCircleDeriv g.1) x) :=
      integrable_of_continuous_circle (hf1c.mul hdg1.continuous_addCircleDeriv)
    have i2 : Integrable (fun x ↦ f.1 x * gtPolarisation g.1 g.2 x) :=
      integrable_of_continuous_circle (hf1c.mul hgpc)
    have i3 : Integrable (fun x ↦ Pe * (f.1 x * addCircleDeriv
        (fun y ↦ (1 - φ) * g.1 y - (φ / 2) * gtPolarisation g.1 g.2 y) x)) :=
      integrable_of_continuous_circle
        (continuous_const.mul (hf1c.mul hvR.continuous_addCircleDeriv))
    have i12 : Integrable (fun x ↦ f.1 x * addCircleDeriv (addCircleDeriv g.1) x -
        f.1 x * gtPolarisation g.1 g.2 x) := i1.sub i2
    rw [heq, integral_add i12 i3, integral_sub i1 i2, integral_const_mul]
  have hsplitR2 : (∫ x : UnitAddCircle, f.2 x * (gtAdjointOp φ Pe g).2 x) =
      (∫ x, f.2 x * addCircleDeriv (addCircleDeriv g.2) x) +
        (∫ x, f.2 x * gtPolarisation g.1 g.2 x) +
        Pe * ∫ x, f.2 x * addCircleDeriv
          (fun y ↦ -(1 - φ) * g.2 y - (φ / 2) * gtPolarisation g.1 g.2 y) x := by
    have heq : (fun x ↦ f.2 x * (gtAdjointOp φ Pe g).2 x) =
        fun x ↦ (f.2 x * addCircleDeriv (addCircleDeriv g.2) x +
          f.2 x * gtPolarisation g.1 g.2 x) +
          Pe * (f.2 x * addCircleDeriv
            (fun y ↦ -(1 - φ) * g.2 y - (φ / 2) * gtPolarisation g.1 g.2 y) x) :=
      funext fun x ↦ by rw [gtAdjointOp_snd]; ring
    have i1 : Integrable (fun x ↦ f.2 x * addCircleDeriv (addCircleDeriv g.2) x) :=
      integrable_of_continuous_circle (hf2c.mul hdg2.continuous_addCircleDeriv)
    have i2 : Integrable (fun x ↦ f.2 x * gtPolarisation g.1 g.2 x) :=
      integrable_of_continuous_circle (hf2c.mul hgpc)
    have i3 : Integrable (fun x ↦ Pe * (f.2 x * addCircleDeriv
        (fun y ↦ -(1 - φ) * g.2 y - (φ / 2) * gtPolarisation g.1 g.2 y) x)) :=
      integrable_of_continuous_circle
        (continuous_const.mul (hf2c.mul hvL.continuous_addCircleDeriv))
    have i12 : Integrable (fun x ↦ f.2 x * addCircleDeriv (addCircleDeriv g.2) x +
        f.2 x * gtPolarisation g.1 g.2 x) := i1.add i2
    rw [heq, integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  have hpol : -(∫ x, gtPolarisation f.1 f.2 x * g.1 x) +
        (∫ x, gtPolarisation f.1 f.2 x * g.2 x) =
      -(∫ x, f.1 x * gtPolarisation g.1 g.2 x) +
        (∫ x, f.2 x * gtPolarisation g.1 g.2 x) := by
    have p1 : Integrable (fun x ↦ gtPolarisation f.1 f.2 x * g.1 x) :=
      integrable_of_continuous_circle (hfpc.mul hg1c)
    have p2 : Integrable (fun x ↦ gtPolarisation f.1 f.2 x * g.2 x) :=
      integrable_of_continuous_circle (hfpc.mul hg2c)
    have q1 : Integrable (fun x ↦ f.1 x * gtPolarisation g.1 g.2 x) :=
      integrable_of_continuous_circle (hf1c.mul hgpc)
    have q2 : Integrable (fun x ↦ f.2 x * gtPolarisation g.1 g.2 x) :=
      integrable_of_continuous_circle (hf2c.mul hgpc)
    have hl : -(∫ x, gtPolarisation f.1 f.2 x * g.1 x) +
        (∫ x, gtPolarisation f.1 f.2 x * g.2 x) =
        ∫ x, (gtPolarisation f.1 f.2 x * g.2 x - gtPolarisation f.1 f.2 x * g.1 x) := by
      rw [integral_sub p2 p1]; ring
    have hr : -(∫ x, f.1 x * gtPolarisation g.1 g.2 x) +
        (∫ x, f.2 x * gtPolarisation g.1 g.2 x) =
        ∫ x, (f.2 x * gtPolarisation g.1 g.2 x - f.1 x * gtPolarisation g.1 g.2 x) := by
      rw [integral_sub q2 q1]; ring
    rw [hl, hr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [gtPolarisation_apply]; ring
  have hadv : (∫ x, ((1 - φ) * f.1 x - (φ / 2) * gtDensity f.1 f.2 x) * addCircleDeriv g.1 x) +
        (∫ x, (-(1 - φ) * f.2 x + (φ / 2) * gtDensity f.1 f.2 x) * addCircleDeriv g.2 x) =
      (∫ x, f.1 x * addCircleDeriv
          (fun y ↦ (1 - φ) * g.1 y - (φ / 2) * gtPolarisation g.1 g.2 y) x) +
        (∫ x, f.2 x * addCircleDeriv
          (fun y ↦ -(1 - φ) * g.2 y - (φ / 2) * gtPolarisation g.1 g.2 y) x) := by
    have a1 : Integrable
        (fun x ↦ ((1 - φ) * f.1 x - (φ / 2) * gtDensity f.1 f.2 x) * addCircleDeriv g.1 x) :=
      integrable_of_continuous_circle
        ((continuous_of_isSmoothCircle huR).mul hg1.continuous_addCircleDeriv)
    have a2 : Integrable
        (fun x ↦ (-(1 - φ) * f.2 x + (φ / 2) * gtDensity f.1 f.2 x) * addCircleDeriv g.2 x) :=
      integrable_of_continuous_circle
        ((continuous_of_isSmoothCircle huL).mul hg2.continuous_addCircleDeriv)
    have b1 : Integrable (fun x ↦ f.1 x * addCircleDeriv
        (fun y ↦ (1 - φ) * g.1 y - (φ / 2) * gtPolarisation g.1 g.2 y) x) :=
      integrable_of_continuous_circle (hf1c.mul hvR.continuous_addCircleDeriv)
    have b2 : Integrable (fun x ↦ f.2 x * addCircleDeriv
        (fun y ↦ -(1 - φ) * g.2 y - (φ / 2) * gtPolarisation g.1 g.2 y) x) :=
      integrable_of_continuous_circle (hf2c.mul hvL.continuous_addCircleDeriv)
    rw [← integral_add a1 a2, ← integral_add b1 b2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [hdvR x, hdvL x]
    simp [gtDensity_apply]; ring
  rw [hsplitL1, hsplitL2, hsplitR1, hsplitR2, hibpR, hibpL, hdd1, hdd2]
  linarith [hpol, congrArg (Pe * ·) hadv]

private lemma gtInner_half_add (a b g : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ))
    (ha1 : Continuous a.1) (ha2 : Continuous a.2)
    (hb1 : Continuous b.1) (hb2 : Continuous b.2)
    (hg1 : Continuous g.1) (hg2 : Continuous g.2) :
    gtInner ((a + b) / 2) g = (gtInner a g + gtInner b g) / 2 := by
  rw [gtInner_apply, gtInner_apply, gtInner_apply]
  have h1 : (∫ x : UnitAddCircle, ((a.1 x + b.1 x) / 2) * g.1 x) =
      ((∫ x, a.1 x * g.1 x) + ∫ x, b.1 x * g.1 x) / 2 := by
    have heq : (fun x ↦ ((a.1 x + b.1 x) / 2) * g.1 x) =
        fun x ↦ (1 / 2 : ℝ) * (a.1 x * g.1 x + b.1 x * g.1 x) := funext fun x ↦ by ring
    have ia1 : Integrable (fun x ↦ a.1 x * g.1 x) :=
      integrable_of_continuous_circle (ha1.mul hg1)
    have ib1 : Integrable (fun x ↦ b.1 x * g.1 x) :=
      integrable_of_continuous_circle (hb1.mul hg1)
    rw [heq, integral_const_mul, integral_add ia1 ib1]
    ring
  have h2 : (∫ x : UnitAddCircle, ((a.2 x + b.2 x) / 2) * g.2 x) =
      ((∫ x, a.2 x * g.2 x) + ∫ x, b.2 x * g.2 x) / 2 := by
    have heq : (fun x ↦ ((a.2 x + b.2 x) / 2) * g.2 x) =
        fun x ↦ (1 / 2 : ℝ) * (a.2 x * g.2 x + b.2 x * g.2 x) := funext fun x ↦ by ring
    have ia2 : Integrable (fun x ↦ a.2 x * g.2 x) :=
      integrable_of_continuous_circle (ha2.mul hg2)
    have ib2 : Integrable (fun x ↦ b.2 x * g.2 x) :=
      integrable_of_continuous_circle (hb2.mul hg2)
    rw [heq, integral_const_mul, integral_add ia2 ib2]
    ring
  change (∫ x : UnitAddCircle, ((a.1 x + b.1 x) / 2) * g.1 x) +
      (∫ x : UnitAddCircle, ((a.2 x + b.2 x) / 2) * g.2 x) = _
  linarith

private lemma continuous_gtLinearizedOp (φ Pe : ℝ)
    {f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)} (hf : IsSmoothGTPair 2 f) :
    Continuous (gtLinearizedOp φ Pe f).1 ∧ Continuous (gtLinearizedOp φ Pe f).2 := by
  have hf1 : IsSmoothCircle 1 f.1 := isSmoothCircle_of_le hf.1 (by norm_num)
  have hf2 : IsSmoothCircle 1 f.2 := isSmoothCircle_of_le hf.2 (by norm_num)
  have hdf1 := isSmoothCircle_one_addCircleDeriv hf.1
  have hdf2 := isSmoothCircle_one_addCircleDeriv hf.2
  have hfpc := continuous_of_isSmoothCircle (hf1.gtPolarisation hf2)
  have huR : IsSmoothCircle 1 (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y) :=
    (hf1.const_mul (1 - φ)).sub ((hf1.gtDensity hf2).const_mul (φ / 2))
  have huL : IsSmoothCircle 1 (fun y ↦ -(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y) :=
    (hf2.const_mul (-(1 - φ))).add ((hf1.gtDensity hf2).const_mul (φ / 2))
  exact ⟨(hdf1.continuous_addCircleDeriv.sub hfpc).sub
      (continuous_const.mul huR.continuous_addCircleDeriv),
    (hdf2.continuous_addCircleDeriv.add hfpc).sub
      (continuous_const.mul huL.continuous_addCircleDeriv)⟩

private lemma continuous_gtAdjointOp (φ Pe : ℝ)
    {f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)} (hf : IsSmoothGTPair 2 f) :
    Continuous (gtAdjointOp φ Pe f).1 ∧ Continuous (gtAdjointOp φ Pe f).2 := by
  have hf1 : IsSmoothCircle 1 f.1 := isSmoothCircle_of_le hf.1 (by norm_num)
  have hf2 : IsSmoothCircle 1 f.2 := isSmoothCircle_of_le hf.2 (by norm_num)
  have hdf1 := isSmoothCircle_one_addCircleDeriv hf.1
  have hdf2 := isSmoothCircle_one_addCircleDeriv hf.2
  have hfp := hf1.gtPolarisation hf2
  have hfpc := continuous_of_isSmoothCircle hfp
  have hvR : IsSmoothCircle 1 (fun y ↦ (1 - φ) * f.1 y - (φ / 2) * gtPolarisation f.1 f.2 y) :=
    (hf1.const_mul (1 - φ)).sub (hfp.const_mul (φ / 2))
  have hvL : IsSmoothCircle 1 (fun y ↦ -(1 - φ) * f.2 y - (φ / 2) * gtPolarisation f.1 f.2 y) :=
    (hf2.const_mul (-(1 - φ))).sub (hfp.const_mul (φ / 2))
  exact ⟨(hdf1.continuous_addCircleDeriv.sub hfpc).add
      (continuous_const.mul hvR.continuous_addCircleDeriv),
    (hdf2.continuous_addCircleDeriv.add hfpc).add
      (continuous_const.mul hvL.continuous_addCircleDeriv)⟩

/-- Symmetry `⟨L^S f, g⟩ = ⟨f, L^S g⟩` of `gtSymmetricOp φ Pe` in `gtInner` for `C²` pairs. -/
theorem gtInner_gtSymmetricOp_eq (φ Pe : ℝ)
    {f g : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)}
    (hf : IsSmoothGTPair 2 f) (hg : IsSmoothGTPair 2 g) :
    gtInner (gtSymmetricOp φ Pe f) g = gtInner f (gtSymmetricOp φ Pe g) := by
  have hf1 : IsSmoothGTPair 1 f := ⟨isSmoothCircle_of_le hf.1 (by norm_num),
    isSmoothCircle_of_le hf.2 (by norm_num)⟩
  have hg1 : IsSmoothGTPair 1 g := ⟨isSmoothCircle_of_le hg.1 (by norm_num),
    isSmoothCircle_of_le hg.2 (by norm_num)⟩
  have hcLf := continuous_gtLinearizedOp φ Pe hf
  have hcAf := continuous_gtAdjointOp φ Pe hf
  have hcLg := continuous_gtLinearizedOp φ Pe hg
  have hcAg := continuous_gtAdjointOp φ Pe hg
  have hcf1 := continuous_of_isSmoothCircle hf1.1
  have hcf2 := continuous_of_isSmoothCircle hf1.2
  have hcg1 := continuous_of_isSmoothCircle hg1.1
  have hcg2 := continuous_of_isSmoothCircle hg1.2
  have h1 : gtInner (gtLinearizedOp φ Pe f) g = gtInner (gtAdjointOp φ Pe g) f := by
    rw [gtInner_gtLinearizedOp_eq_adjoint φ Pe hf hg, gtInner_comm]
  have h2 : gtInner (gtAdjointOp φ Pe f) g = gtInner (gtLinearizedOp φ Pe g) f := by
    rw [gtInner_comm, ← gtInner_gtLinearizedOp_eq_adjoint φ Pe hg hf]
  rw [← gtSymmetricOp_eq_half_add_adjoint φ Pe hf1,
    ← gtSymmetricOp_eq_half_add_adjoint φ Pe hg1,
    gtInner_half_add _ _ g hcLf.1 hcLf.2 hcAf.1 hcAf.2 hcg1 hcg2,
    gtInner_comm f ((gtLinearizedOp φ Pe g + gtAdjointOp φ Pe g) / 2),
    gtInner_half_add _ _ f hcLg.1 hcLg.2 hcAg.1 hcAg.2 hcf1 hcf2]
  linarith

/-- Quadratic-form identity `⟨L f, f⟩ = ⟨L^S f, f⟩` and vanishing of `⟨L^{AS} f, f⟩` for `C²`
pairs `f`, showing that stability (`⟨L^S f, f⟩ ≤ 0`) of the symmetric operator implies
dissipativity (`⟨L f, f⟩ ≤ 0`) of the full linearized operator. -/
theorem gtInner_gtLinearizedOp_self_eq_symmetric (φ Pe : ℝ)
    {f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)} (hf : IsSmoothGTPair 2 f) :
    gtInner (gtLinearizedOp φ Pe f) f = gtInner (gtSymmetricOp φ Pe f) f ∧
      gtInner (gtAntisymmetricOp φ Pe f) f = 0 := by
  have hf1 : IsSmoothGTPair 1 f := ⟨isSmoothCircle_of_le hf.1 (by norm_num),
    isSmoothCircle_of_le hf.2 (by norm_num)⟩
  have hcL := continuous_gtLinearizedOp φ Pe hf
  have hcA := continuous_gtAdjointOp φ Pe hf
  have hcf1 := continuous_of_isSmoothCircle hf1.1
  have hcf2 := continuous_of_isSmoothCircle hf1.2
  have hadj : gtInner (gtAdjointOp φ Pe f) f = gtInner (gtLinearizedOp φ Pe f) f := by
    rw [gtInner_comm, ← gtInner_gtLinearizedOp_eq_adjoint φ Pe hf hf]
  have hsym : gtInner (gtSymmetricOp φ Pe f) f = gtInner (gtLinearizedOp φ Pe f) f := by
    rw [← gtSymmetricOp_eq_half_add_adjoint φ Pe hf1,
      gtInner_half_add _ _ f hcL.1 hcL.2 hcA.1 hcA.2 hcf1 hcf2, hadj]
    ring
  refine ⟨hsym.symm, ?_⟩
  have has : gtAntisymmetricOp φ Pe f =
      ((gtLinearizedOp φ Pe f + (-gtAdjointOp φ Pe f)) / 2) := by
    ext x <;> simp [gtAntisymmetricOp_fst, gtAntisymmetricOp_snd, sub_eq_add_neg]
  rw [has, gtInner_half_add _ _ f hcL.1 hcL.2 hcA.1.neg hcA.2.neg hcf1 hcf2]
  have hneg : gtInner (-gtAdjointOp φ Pe f) f = -gtInner (gtAdjointOp φ Pe f) f := by
    rw [gtInner_apply, gtInner_apply]
    change (∫ x : UnitAddCircle, -(gtAdjointOp φ Pe f).1 x * f.1 x) +
        (∫ x : UnitAddCircle, -(gtAdjointOp φ Pe f).2 x * f.2 x) = _
    simp_rw [neg_mul, integral_neg]
    ring
  rw [hneg, hadj]
  ring

/-! ### Appendix A.2: Exact 1D Contact Derivative and Refutation of Printed `1 / ε` Omission -/

/-- Exact left spatial derivative of `z ↦ u(|z - (x₁ + x̃)| / ε)` at `z = x₁` (`x̃ ≠ 0`, `ε > 0`),
recovering the `1 / ε` factor and `-Real.sign x̃` sign omitted in `p1_arxivF.tex:1009–1010`. -/
theorem hasDerivAt_gtRescaledPairPotential_left {u : ℝ → ℝ} {u' ε x₁ x_tilde : ℝ}
    (hε : 0 < ε) (hx : x_tilde ≠ 0) (hu : HasDerivAt u u' (|x_tilde| / ε)) :
    HasDerivAt (fun z : ℝ ↦ u (|z - (x₁ + x_tilde)| / ε)) (-(Real.sign x_tilde / ε) * u') x₁ := by
  have hsub : HasDerivAt (fun z : ℝ ↦ z - (x₁ + x_tilde)) 1 x₁ := (hasDerivAt_id x₁).sub_const _
  have heq : |x_tilde| / ε = |x₁ - (x₁ + x_tilde)| / ε := by
    rw [show x₁ - (x₁ + x_tilde) = -x_tilde by ring, abs_neg]
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have ha := (hasDerivAt_abs_pos (by linarith : 0 < x₁ - (x₁ + x_tilde))).comp x₁ hsub
    refine (hu.comp_of_eq x₁ (ha.div_const ε) heq).congr_deriv ?_
    rw [Real.sign_of_neg hxneg]; field_simp [hε.ne']
  · have ha := (hasDerivAt_abs_neg (by linarith : x₁ - (x₁ + x_tilde) < 0)).comp x₁ hsub
    refine (hu.comp_of_eq x₁ (ha.div_const ε) heq).congr_deriv ?_
    rw [Real.sign_of_pos hxpos]; field_simp [hε.ne']

/-- Refutation of the printed derivative `-u'(|x̃| / ε)` (`p1_arxivF.tex:1009–1010`): for `x̃ ≠ 0`,
`0 < ε`, `u' ≠ 0`, and `(0 < ε ∧ ε ≠ 1) ∨ x̃ < 0`, `-(Real.sign x̃ / ε) * u' ≠ -u'`. -/
theorem gtRescaledPairPotential_deriv_ne_printed {u : ℝ → ℝ} {u' ε x₁ x_tilde : ℝ}
    (hε : 0 < ε) (hx : x_tilde ≠ 0) (hu' : u' ≠ 0) (hne : (0 < ε ∧ ε ≠ 1) ∨ x_tilde < 0)
    (hu : HasDerivAt u u' (|x_tilde| / ε)) :
    -(Real.sign x_tilde / ε) * u' ≠ -u' ∧
      deriv (fun z : ℝ ↦ u (|z - (x₁ + x_tilde)| / ε)) x₁ ≠ -u' := by
  have hd := hasDerivAt_gtRescaledPairPotential_left (x₁ := x₁) hε hx hu
  have hne_val : -(Real.sign x_tilde / ε) * u' ≠ -u' := fun h ↦ by
    have hs : Real.sign x_tilde = ε :=
      (div_eq_one_iff_eq hε.ne').1 (mul_right_cancel₀ hu' (by linarith))
    rcases hne with ⟨_, hε1⟩ | hxneg
    · rcases lt_or_gt_of_ne hx with h1 | h1
      · rw [Real.sign_of_neg h1] at hs; linarith
      · rw [Real.sign_of_pos h1] at hs; exact hε1 hs.symm
    · rw [Real.sign_of_neg hxneg] at hs; linarith
  exact ⟨hne_val, by rw [hd.deriv]; exact hne_val⟩

/-- Concrete exponential witness `u(r) = exp(-r)` for `gtRescaledPairPotential_deriv_ne_printed`. -/
theorem gtRescaledPairPotential_exp_witness {ε x₁ x_tilde : ℝ}
    (hε : 0 < ε) (hx : x_tilde ≠ 0) (hne : (0 < ε ∧ ε ≠ 1) ∨ x_tilde < 0) :
    let u : ℝ → ℝ := fun r ↦ Real.exp (-r); let u' : ℝ := -Real.exp (-(|x_tilde| / ε))
    HasDerivAt u u' (|x_tilde| / ε) ∧
      HasDerivAt (fun z : ℝ ↦ u (|z - (x₁ + x_tilde)| / ε)) (-(Real.sign x_tilde / ε) * u') x₁ ∧
      deriv (fun z : ℝ ↦ u (|z - (x₁ + x_tilde)| / ε)) x₁ ≠ -u' := by
  intro u u'
  have hu : HasDerivAt u u' (|x_tilde| / ε) := ((Real.hasDerivAt_exp (-(|x_tilde| / ε))).comp
    (|x_tilde| / ε) (hasDerivAt_neg (|x_tilde| / ε))).congr_deriv (by simp [u'])
  exact ⟨hu, hasDerivAt_gtRescaledPairPotential_left hε hx hu,
    (gtRescaledPairPotential_deriv_ne_printed hε hx (neg_ne_zero.2 (Real.exp_ne_zero _)) hne hu).2⟩

/-! ### Appendix A.2: Contact Interaction Integral, Even Vanishing, and Asymmetry Positivity -/

/-- Exact 1D contact interaction integral `∫_{-R}^{R} -(Real.sign x / ε) u'(|x| / ε) g(x) dx`. -/
def gtContactIntegral (u' g : ℝ → ℝ) (ε R : ℝ) : ℝ :=
  ∫ x in Set.Ioo (-R) R, -(Real.sign x / ε) * u' (|x| / ε) * g x

theorem gtContactIntegral_def (u' g : ℝ → ℝ) (ε R : ℝ) : gtContactIntegral u' g ε R =
    ∫ x in Set.Ioo (-R) R, -(Real.sign x / ε) * u' (|x| / ε) * g x := by rfl

@[simp, grind =]
theorem gtContactIntegral_apply (u' g : ℝ → ℝ) (ε R : ℝ) : gtContactIntegral u' g ε R =
    ∫ x in Set.Ioo (-R) R, -(Real.sign x / ε) * u' (|x| / ε) * g x := by rfl

/-- If `g` is even (`g(-x) = g(x)`), `gtContactIntegral u' g ε R = 0` for all `u'`, `ε`, `R`. -/
theorem gtContactIntegral_eq_zero_of_even (u' : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, g (-x) = g x) (ε R : ℝ) : gtContactIntegral u' g ε R = 0 := by
  let h : ℝ → ℝ := fun x ↦ -(Real.sign x / ε) * u' (|x| / ε) * g x
  have hodd : ∀ x : ℝ, h (-x) = -h x := fun x ↦ by simp only [h, Real.sign_neg, abs_neg, hg x]; ring
  rcases le_or_gt R 0 with hR | hR
  · rw [gtContactIntegral_apply, Set.Ioo_eq_empty (by linarith), setIntegral_empty]
  · have hI : gtContactIntegral u' g ε R = ∫ x in (-R)..R, h x := by
      rw [gtContactIntegral_apply, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith)]
    have heq : (∫ x in (-R)..R, h x) = -∫ x in (-R)..R, h x := calc
      (∫ x in (-R)..R, h x) = ∫ x in (-R)..R, h (-x) := by
        have hc := (intervalIntegral.integral_comp_neg (a := -R) (b := R) (f := h)).symm
        simp only [neg_neg] at hc; exact hc
      _ = ∫ x in (-R)..R, -h x := intervalIntegral.integral_congr fun x _ ↦ hodd x
      _ = -∫ x in (-R)..R, h x := intervalIntegral.integral_neg
    linarith

/-- Half-interval form `gtContactIntegral u' g ε R = ∫ x in 0..R, (1/ε)(-u'(x/ε))(g x - g(-x))`. -/
theorem gtContactIntegral_eq_intervalIntegral {u' g : ℝ → ℝ} {ε R : ℝ}
    (hR : 0 < R) (hu' : Continuous u') (hg : Continuous g) :
    gtContactIntegral u' g ε R = ∫ x in (0 : ℝ)..R, (1 / ε) * (-u' (x / ε)) * (g x - g (-x)) := by
  let h : ℝ → ℝ := fun x ↦ -(Real.sign x / ε) * u' (|x| / ε) * g x
  let hpos : ℝ → ℝ := fun x ↦ -(1 / ε) * u' (x / ε) * g x
  let hneg : ℝ → ℝ := fun x ↦ (1 / ε) * u' (x / ε) * g (-x)
  have hcpos : Continuous hpos :=
    (continuous_const.mul (hu'.comp (continuous_id.div_const ε))).mul hg
  have hcneg : Continuous hneg :=
    (continuous_const.mul (hu'.comp (continuous_id.div_const ε))).mul (hg.comp continuous_neg)
  have hpeq : ∀ x ∈ Set.Ioc 0 R, h x = hpos x := fun x hx ↦ by
    simp only [h, hpos, Real.sign_of_pos hx.1, abs_of_pos hx.1]
  have hneq : ∀ x ∈ Set.Ioc 0 R, h (-x) = hneg x := fun x hx ↦ by
    simp only [h, hneg, Real.sign_neg, Real.sign_of_pos hx.1, abs_neg, abs_of_pos hx.1]; ring
  have hipos : IntervalIntegrable h volume 0 R := (hcpos.intervalIntegrable 0 R).congr
    fun x hx ↦ by rw [Set.uIoc_of_le hR.le] at hx; exact (hpeq x hx).symm
  have hineg : IntervalIntegrable h volume (-R) 0 := by
    have hiff := IntervalIntegrable.iff_comp_neg (f := h) (a := -R) (b := 0)
    simp only [neg_neg, neg_zero] at hiff
    exact hiff.2 ((hcneg.intervalIntegrable 0 R).congr fun x hx ↦ by
      rw [Set.uIoc_of_le hR.le] at hx; exact (hneq x hx).symm).symm
  rw [gtContactIntegral_apply, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals hineg hipos,
    show (∫ x in (0 : ℝ)..R, h x) = ∫ x in (0 : ℝ)..R, hpos x from
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Set.uIoc_of_le hR.le] at hx; exact hpeq x hx),
    show (∫ x in (-R)..0, h x) = ∫ x in (0 : ℝ)..R, hneg x from by
      have hc := (intervalIntegral.integral_comp_neg (a := 0) (b := R) (f := h)).symm
      simp only [neg_zero] at hc; rw [hc]
      exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Set.uIoc_of_le hR.le] at hx; exact hneq x hx),
    ← intervalIntegral.integral_add (hcneg.intervalIntegrable 0 R) (hcpos.intervalIntegrable 0 R)]
  exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [hneg, hpos]; ring

/-- Positivity of `gtContactIntegral` for continuous repulsive `u'` (`u' ≤ 0` on `[0, R/ε]`,
`u'(r₀) < 0` on `(0, R/ε)`) and continuous asymmetric `g` (`g(-x) < g(x)` on `(0, R)`). -/
theorem gtContactIntegral_pos_of_asymmetric {u' g : ℝ → ℝ} {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hu'_cont : Continuous u') (hu'_nonpos : ∀ r ∈ Set.Icc 0 (R / ε), u' r ≤ 0)
    (hu'_neg : ∃ r₀ ∈ Set.Ioo 0 (R / ε), u' r₀ < 0) (hg_cont : Continuous g)
    (hg_asym : ∀ x ∈ Set.Ioo 0 R, g (-x) < g x) : 0 < gtContactIntegral u' g ε R := by
  rw [gtContactIntegral_eq_intervalIntegral hR hu'_cont hg_cont]
  have hFc : Continuous fun x ↦ (1 / ε) * (-u' (x / ε)) * (g x - g (-x)) :=
    (continuous_const.mul (hu'_cont.comp (continuous_id.div_const ε)).neg).mul
      (hg_cont.sub (hg_cont.comp continuous_neg))
  have hdiff : ∀ x ∈ Set.Icc 0 R, 0 ≤ g x - g (-x) := fun x hx ↦ by
    have hp : Continuous fun y : ℝ ↦ g y - g (-y) := hg_cont.sub (hg_cont.comp continuous_neg)
    have hcl := (isClosed_Ici.preimage hp).closure_subset_iff.2
      fun y hy ↦ sub_nonneg.2 (hg_asym y hy).le
    rw [closure_Ioo hR.ne] at hcl; exact hcl hx
  obtain ⟨r₀, hr₀, hu'r₀⟩ := hu'_neg
  have h1 : ε * r₀ < R := (mul_lt_mul_of_pos_left hr₀.2 hε).trans_eq (mul_div_cancel₀ R hε.ne')
  refine intervalIntegral.integral_pos hR hFc.continuousOn (fun x hx ↦ mul_nonneg (mul_nonneg
    (one_div_nonneg.2 hε.le) (neg_nonneg.2 (hu'_nonpos _ ⟨div_nonneg hx.1.le hε.le,
      div_le_div_of_nonneg_right hx.2 hε.le⟩))) (hdiff x ⟨hx.1.le, hx.2⟩))
    ⟨ε * r₀, ⟨(mul_pos hε hr₀.1).le, h1.le⟩, ?_⟩
  have hdiv : ε * r₀ / ε = r₀ := by field_simp [hε.ne']
  exact mul_pos (mul_pos (one_div_pos.2 hε) (by rw [hdiv]; linarith))
    (sub_pos.2 (hg_asym _ ⟨mul_pos hε hr₀.1, h1⟩))

/-! ### Appendix A.2: 1D Non-Dimensional Rescaling to `\label{model21d_c}` -/

/-- Lifted real-line right-hand side of the unrescaled 1D crowded Goldstein–Taylor system. -/
def unrescaledGTRHSReal (v₀ DT k φ : ℝ) (f : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ -v₀ * deriv (fun y ↦ f.1 y * (1 - φ * (f.1 y + f.2 y))) x +
      DT * deriv (deriv f.1) x + k * (f.2 x - f.1 x),
   fun x ↦ v₀ * deriv (fun y ↦ f.2 y * (1 - φ * (f.1 y + f.2 y))) x +
      DT * deriv (deriv f.2) x + k * (f.1 x - f.2 x))

@[simp, grind =] theorem unrescaledGTRHSReal_fst (v₀ DT k φ : ℝ) (f : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (unrescaledGTRHSReal v₀ DT k φ f).1 x = -v₀ * deriv (fun y ↦ f.1 y * (1 - φ *
      (f.1 y + f.2 y))) x + DT * deriv (deriv f.1) x + k * (f.2 x - f.1 x) := by rfl

@[simp, grind =] theorem unrescaledGTRHSReal_snd (v₀ DT k φ : ℝ) (f : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (unrescaledGTRHSReal v₀ DT k φ f).2 x = v₀ * deriv (fun y ↦ f.2 y * (1 - φ *
      (f.1 y + f.2 y))) x + DT * deriv (deriv f.2) x + k * (f.1 x - f.2 x) := by rfl

/-- Lifted real-line right-hand side of `\label{model21d_c}`. -/
def rescaledGTRHSReal (Pe : ℝ) (f : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ deriv (deriv f.1) x - (f.1 x - f.2 x) -
      Pe * deriv (fun y ↦ f.1 y * (1 - (f.1 y + f.2 y))) x,
   fun x ↦ deriv (deriv f.2) x + (f.1 x - f.2 x) +
      Pe * deriv (fun y ↦ f.2 y * (1 - (f.1 y + f.2 y))) x)

@[simp, grind =] theorem rescaledGTRHSReal_fst (Pe : ℝ) (f : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (rescaledGTRHSReal Pe f).1 x = deriv (deriv f.1) x - (f.1 x - f.2 x) -
      Pe * deriv (fun y ↦ f.1 y * (1 - (f.1 y + f.2 y))) x := by rfl

@[simp, grind =] theorem rescaledGTRHSReal_snd (Pe : ℝ) (f : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (rescaledGTRHSReal Pe f).2 x = deriv (deriv f.2) x + (f.1 x - f.2 x) +
      Pe * deriv (fun y ↦ f.2 y * (1 - (f.1 y + f.2 y))) x := by rfl

/-- Bridge equating `unrescaledGTRHSReal` and `rescaledGTRHSReal` on lifts to `UnitAddCircle`. -/
theorem unrescaledGTRHSReal_coe (v₀ DT k φ Pe : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) (s : ℝ) :
    let fL := (fun r : ℝ ↦ f.1 (r : UnitAddCircle), fun r : ℝ ↦ f.2 (r : UnitAddCircle))
    (unrescaledGTRHSReal v₀ DT k φ fL).1 s = (unrescaledGTRHS v₀ DT k φ f).1 (s : UnitAddCircle) ∧
      (unrescaledGTRHSReal v₀ DT k φ fL).2 s = (unrescaledGTRHS v₀ DT k φ f).2 (s : UnitAddCircle) ∧
      (rescaledGTRHSReal Pe fL).1 s = (rescaledGTRHS Pe f).1 (s : UnitAddCircle) ∧
      (rescaledGTRHSReal Pe fL).2 s = (rescaledGTRHS Pe f).2 (s : UnitAddCircle) := by
  intro fL
  simp only [fL, unrescaledGTRHSReal_fst, unrescaledGTRHSReal_snd, rescaledGTRHSReal_fst,
    rescaledGTRHSReal_snd, unrescaledGTRHS_fst, unrescaledGTRHS_snd, rescaledGTRHS_fst,
    rescaledGTRHS_snd, gtDensity_apply, gtPolarisation_apply, addCircleDeriv_coe, and_self]

private lemma deriv_mul_scale {c L x : ℝ} {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g (L * x)) :
    deriv (fun y : ℝ ↦ c * g (L * y)) x = (c * L) * deriv g (L * x) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ L * y) L x := by simpa using (hasDerivAt_id x).const_mul L
  have h2 : HasDerivAt (fun y : ℝ ↦ c * g (L * y)) (c * (deriv g (L * x) * L)) x :=
    (hg.hasDerivAt.comp x h1).const_mul c
  rw [h2.deriv]; ring

private lemma deriv_two_mul_scale {c L x : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    deriv (deriv (fun y : ℝ ↦ c * g (L * y))) x = (c * L ^ 2) * deriv (deriv g) (L * x) := by
  have hg1 : Differentiable ℝ g := (hg.of_le one_le_two).differentiable one_ne_zero
  have hdg : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv.1 hg).2.2).differentiable one_ne_zero
  rw [show deriv (fun y ↦ c * g (L * y)) = fun y ↦ (c * L) * deriv g (L * y) from
    funext fun y ↦ deriv_mul_scale (hg1 (L * y)), deriv_mul_scale (hdg (L * x))]; ring

private lemma deriv_gt_flux_scale (φ L x_hat : ℝ) {g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂) (hg₃ : Differentiable ℝ g₃) :
    deriv (fun y ↦ (φ * g₁ (L * y)) * (1 - (φ * g₂ (L * y) + φ * g₃ (L * y)))) x_hat =
      (φ * L) * deriv (fun y ↦ g₁ y * (1 - φ * (g₂ y + g₃ y))) (L * x_hat) := by
  rw [show (fun y ↦ (φ * g₁ (L * y)) * (1 - (φ * g₂ (L * y) + φ * g₃ (L * y)))) =
    fun y ↦ φ * (g₁ (L * y) * (1 - φ * (g₂ (L * y) + g₃ (L * y)))) from funext fun _ ↦ by ring]
  exact deriv_mul_scale ((hg₁ _).mul ((differentiableAt_const 1).sub
    ((differentiableAt_const φ).mul ((hg₂ _).add (hg₃ _)))))

/-- Exact 1D non-dimensionalization identity transforming `unrescaledGTRHSReal` into
`rescaledGTRHSReal Pe` (`k = gtTumblingRate DR`, `x = √(D_T / k) x_hat`, `Pe = v₀ / √(k D_T)`). -/
theorem unrescaledGTRHS_rescale (v₀ φ : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    {f : (ℝ → ℝ) × (ℝ → ℝ)} (hf1 : ContDiff ℝ 2 f.1) (hf2 : ContDiff ℝ 2 f.2) (x_hat : ℝ) :
    let k : ℝ := gtTumblingRate DR; let L : ℝ := Real.sqrt (DT / k)
    let Pe : ℝ := v₀ / Real.sqrt (k * DT)
    let f_hat : (ℝ → ℝ) × (ℝ → ℝ) := (fun y ↦ φ * f.1 (L * y), fun y ↦ φ * f.2 (L * y))
    k⁻¹ * (φ * (unrescaledGTRHSReal v₀ DT k φ f).1 (L * x_hat)) = (rescaledGTRHSReal Pe f_hat).1
      x_hat ∧ k⁻¹ * (φ * (unrescaledGTRHSReal v₀ DT k φ f).2 (L * x_hat)) =
      (rescaledGTRHSReal Pe f_hat).2 x_hat := by
  intro k L Pe f_hat
  have hk : 0 < k := div_pos (mul_pos zero_lt_two hDR) (sq_pos_of_pos Real.pi_pos)
  have hf1_d : Differentiable ℝ f.1 := (hf1.of_le one_le_two).differentiable one_ne_zero
  have hf2_d : Differentiable ℝ f.2 := (hf2.of_le one_le_two).differentiable one_ne_zero
  have hLsq : L ^ 2 = DT / k := Real.sq_sqrt (div_pos hDT hk).le
  have hpe : Pe * L = v₀ * k⁻¹ := by
    have h1 := Real.sqrt_ne_zero'.2 hDT; have h2 := Real.sqrt_ne_zero'.2 hk
    dsimp only [Pe, L]; rw [Real.sqrt_mul hk.le, Real.sqrt_div hDT.le]
    calc (v₀ / (√k * √DT)) * (√DT / √k) = v₀ * (√k ^ 2)⁻¹ := by field_simp [h1, h2]
      _ = v₀ * k⁻¹ := by rw [Real.sq_sqrt hk.le]
  constructor
  · rw [rescaledGTRHSReal_fst, unrescaledGTRHSReal_fst, deriv_two_mul_scale hf1]; dsimp only [f_hat]
    rw [deriv_gt_flux_scale φ L x_hat hf1_d hf1_d hf2_d, hLsq, show Pe * (φ * L * deriv (fun y ↦
      f.1 y * (1 - φ * (f.1 y + f.2 y))) (L * x_hat)) = (Pe * L) * (φ * deriv (fun y ↦ f.1 y *
      (1 - φ * (f.1 y + f.2 y))) (L * x_hat)) by ring, hpe]; field_simp [hk.ne']; ring
  · rw [rescaledGTRHSReal_snd, unrescaledGTRHSReal_snd, deriv_two_mul_scale hf2]; dsimp only [f_hat]
    rw [deriv_gt_flux_scale φ L x_hat hf2_d hf1_d hf2_d, hLsq, show Pe * (φ * L * deriv (fun y ↦
      f.2 y * (1 - φ * (f.1 y + f.2 y))) (L * x_hat)) = (Pe * L) * (φ * deriv (fun y ↦ f.2 y *
      (1 - φ * (f.1 y + f.2 y))) (L * x_hat)) by ring, hpe]; field_simp [hk.ne']; ring

/-- Time-dependent non-dimensionalization equivalence `\label{model21d_c}` transforming the
unrescaled 1D Goldstein–Taylor PDE into `∂_{t_hat} f_hat = rescaledGTRHSReal Pe f_hat`. -/
theorem unrescaledGT_eq_rescaledGT (v₀ φ : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    {f : ℝ → (ℝ → ℝ) × (ℝ → ℝ)} (hf_smooth : ∀ t : ℝ, ContDiff ℝ 2 (f t).1 ∧ ContDiff ℝ 2 (f t).2)
    (hf_sol : ∀ t x : ℝ, HasDerivAt (fun s ↦ (f s).1 x) ((unrescaledGTRHSReal v₀ DT
      (gtTumblingRate DR) φ (f t)).1 x) t ∧ HasDerivAt (fun s ↦ (f s).2 x)
      ((unrescaledGTRHSReal v₀ DT (gtTumblingRate DR) φ (f t)).2 x) t) :
    let k : ℝ := gtTumblingRate DR; let Pe : ℝ := v₀ / Real.sqrt (k * DT)
    let f_hat : ℝ → (ℝ → ℝ) × (ℝ → ℝ) := fun t_hat ↦
      (fun x_hat ↦ φ * (f (k⁻¹ * t_hat)).1 (Real.sqrt (DT / k) * x_hat),
       fun x_hat ↦ φ * (f (k⁻¹ * t_hat)).2 (Real.sqrt (DT / k) * x_hat))
    (∀ t x : ℝ, ((f_hat (k * t)).1 (Real.sqrt (k / DT) * x), (f_hat (k * t)).2 (Real.sqrt (k / DT)
      * x)) = (φ * (f t).1 x, φ * (f t).2 x)) ∧ (∀ t_hat x_hat : ℝ,
      HasDerivAt (fun s ↦ (f_hat s).1 x_hat) ((rescaledGTRHSReal Pe (f_hat t_hat)).1 x_hat) t_hat ∧
      HasDerivAt (fun s ↦ (f_hat s).2 x_hat) ((rescaledGTRHSReal Pe (f_hat t_hat)).2 x_hat)
        t_hat) := by
  intro k Pe f_hat
  have hk : 0 < k := div_pos (mul_pos zero_lt_two hDR) (sq_pos_of_pos Real.pi_pos)
  refine ⟨fun t x ↦ ?_, fun t_hat x_hat ↦ ?_⟩
  · have h1 : Real.sqrt (DT / k) * Real.sqrt (k / DT) = 1 := by
      rw [← Real.sqrt_mul (div_pos hDT hk).le, show (DT / k) * (k / DT) = 1 by
        field_simp [hk.ne', hDT.ne'], Real.sqrt_one]
    simp only [f_hat, inv_mul_cancel_left₀ hk.ne', ← mul_assoc, h1, one_mul]
  · have ht : HasDerivAt (fun s : ℝ ↦ k⁻¹ * s) k⁻¹ t_hat := by
      simpa using (hasDerivAt_id t_hat).const_mul k⁻¹
    have hr := unrescaledGTRHS_rescale v₀ φ hDT hDR (hf_smooth (k⁻¹ * t_hat)).1
      (hf_smooth (k⁻¹ * t_hat)).2 x_hat
    exact ⟨(((hf_sol (k⁻¹ * t_hat) (Real.sqrt (DT / k) * x_hat)).1.comp t_hat ht).const_mul
      φ).congr_deriv (by rw [← hr.1]; ring), (((hf_sol (k⁻¹ * t_hat) (Real.sqrt (DT / k) *
      x_hat)).2.comp t_hat ht).const_mul φ).congr_deriv (by rw [← hr.2]; ring)⟩

end Papers.arxiv_2110_07054
end
