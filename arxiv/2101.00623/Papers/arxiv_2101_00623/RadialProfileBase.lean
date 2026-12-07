module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Liouville-type results in two dimensions for stationary points of functionals with linear
   growth", arXiv:2101.00623 (v2), https://arxiv.org/abs/2101.00623. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient

/-!
# Scalar Euler–Lagrange Calculus and Smooth Radial Density Regularity

This module develops the foundational scalar variational calculus and global `C²` regularity of
radial densities `Z ↦ g ‖Z‖` in Lean with standard axioms for `arXiv:2101.00623v2`:

- **Scalar divergence and weak/linearized Euler–Lagrange equations**: coordinate divergence
  `divVecField`, strong stationary solutions `IsScalarEulerSolution F u`, equivalence with the
  weak `C¹_c` variational form, difference-quotient linearization under `C²` regularity of `F` and
  `u`, and orthonormal-basis trace vanishing of `D²F(∇ u(x)) ∘ D(∇ u)(x)`.
- **`C²` regularity and eigenstructure of radial densities `Z ↦ g ‖Z‖`**: for `g ∈ C²([0, ∞))`
  with `g'_+(0) = 0`, continuous extension of `a(t) = g'(t) / t` by `a(0) = g''(0)`, global `C²`
  smoothness of `Z ↦ g ‖Z‖` across the origin, and exact gradient, Hessian, and radial/orthogonal
  eigenvalue formulas.

## Main declarations

* `Papers.arxiv_2101_00623.divVecField`, `Papers.arxiv_2101_00623.IsScalarEulerSolution`,
  `Papers.arxiv_2101_00623.isScalarEulerSolution_iff_weakForm`,
  `Papers.arxiv_2101_00623.IsScalarEulerSolution.linearized_weakForm`,
  `Papers.arxiv_2101_00623.IsScalarEulerSolution.trace_hessian_eq_zero`,
  `Papers.arxiv_2101_00623.IsScalarEulerSolution.trace_hessian_orthonormalBasis_eq_zero`
* `Papers.arxiv_2101_00623.radialSlope`,
  `Papers.arxiv_2101_00623.continuousOn_radialSlope`,
  `Papers.arxiv_2101_00623.hasDerivAt_radialSlope`,
  `Papers.arxiv_2101_00623.radialSlope_add_mul_deriv_eq`,
  `Papers.arxiv_2101_00623.contDiff_two_comp_norm_of_contDiffOn_Ici`,
  `Papers.arxiv_2101_00623.gradient_comp_norm`,
  `Papers.arxiv_2101_00623.hessian_comp_norm_zero`,
  `Papers.arxiv_2101_00623.hessian_comp_norm_of_ne_zero`,
  `Papers.arxiv_2101_00623.hessian_comp_norm_self_dir`,
  `Papers.arxiv_2101_00623.hessian_comp_norm_orth_dir`

## Source correspondence

* Section 1, Eq. (1.1), scalar weak/linearized forms: `divVecField`, `IsScalarEulerSolution`,
  `isScalarEulerSolution_iff_weakForm`, `IsScalarEulerSolution.linearized_weakForm`,
  `IsScalarEulerSolution.trace_hessian_eq_zero`.
* Section 1, Remark 1.2(a) and Section 4, Eqs. (4.1)–(4.4): `radialSlope`,
  `continuousOn_radialSlope`, `radialSlope_add_mul_deriv_eq`,
  `contDiff_two_comp_norm_of_contDiffOn_Ici`, `gradient_comp_norm`, `hessian_comp_norm_zero`,
  `hessian_comp_norm_of_ne_zero`, `hessian_comp_norm_self_dir`, `hessian_comp_norm_orth_dir`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00623

/-! ### Section 1: Scalar Divergence and Weak/Linearized Euler–Lagrange Equation -/

section ScalarEulerLagrange

/-- Divergence of a vector field `V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `x`,
defined as the trace of its directional derivatives along the standard orthonormal basis. -/
noncomputable def divVecField {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ α : Fin n, fderiv ℝ (fun y ↦ V y α) x (EuclideanSpace.single α 1)

/-- Definitional expansion of `divVecField`. -/
theorem divVecField_def {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    divVecField V x = ∑ α : Fin n, fderiv ℝ (fun y ↦ V y α) x (EuclideanSpace.single α 1) :=
  rfl

/-- Pointwise scalar Euler–Lagrange equation `\mathrm{div}(\nabla F(\nabla u)) = 0` on
`EuclideanSpace ℝ (Fin 2)`. -/
def IsScalarEulerSolution (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ x, divVecField (fun y ↦ ∇ F (∇ u y)) x = 0

/-- Definitional equality for `IsScalarEulerSolution`. -/
theorem isScalarEulerSolution_def (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsScalarEulerSolution F u = ∀ x, divVecField (fun y ↦ ∇ F (∇ u y)) x = 0 :=
  rfl

/-- Pointwise characterization of `IsScalarEulerSolution`. -/
@[simp, grind =]
theorem isScalarEulerSolution_iff (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsScalarEulerSolution F u ↔ ∀ x, divVecField (fun y ↦ ∇ F (∇ u y)) x = 0 :=
  Iff.rfl

/-- Every constant scalar function solves the Euler–Lagrange equation for any density `F`. -/
theorem isScalarEulerSolution_const (F : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ) :
    IsScalarEulerSolution F (fun _ ↦ c) := by
  intro x
  simp [divVecField_def, gradient_fun_const]

/-- Every real-valued affine map on `EuclideanSpace ℝ (Fin 2)` solves the Euler–Lagrange equation
for any density `F`, since its gradient is spatially constant. -/
theorem isScalarEulerSolution_affineMap (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    IsScalarEulerSolution F f := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := f.linear.toContinuousLinearMap
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∇ (fun z ↦ f z) y = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm L := by
    intro y
    have hdecomp : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f z) = fun z ↦ L z + f 0 := by
      ext z
      have hz := congr_fun f.decomp z
      simpa [L] using hz
    rw [hdecomp, gradient, ((L.hasFDerivAt (x := y)).add_const (f 0)).fderiv]
  intro x
  simp [divVecField_def, hgrad]

private lemma coord_eq_inner_single {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (α : Fin n) :
    w α = ⟪EuclideanSpace.single α (1 : ℝ), w⟫ := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma hasFDerivAt_coord {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hV : HasFDerivAt V V' x) (α : Fin n) :
    HasFDerivAt (fun y ↦ V y α)
      ((innerSL ℝ (EuclideanSpace.single α (1 : ℝ))).comp V') x := by
  have heq : (fun y ↦ V y α) = fun y ↦ innerSL ℝ (EuclideanSpace.single α (1 : ℝ)) (V y) := by
    ext y
    exact coord_eq_inner_single (V y) α
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.single α (1 : ℝ))).hasFDerivAt.comp x hV

private lemma fderiv_coord_apply {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x v : EuclideanSpace ℝ (Fin n)} (hV : DifferentiableAt ℝ V x) (α : Fin n) :
    fderiv ℝ (fun y ↦ V y α) x v = (fderiv ℝ V x v) α := by
  rw [(hasFDerivAt_coord hV.hasFDerivAt α).fderiv, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ← coord_eq_inner_single]

private lemma inner_fderiv_gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (Z X Y : E) :
    ⟪fderiv ℝ (∇ F) Z X, Y⟫ = fderiv ℝ (fderiv ℝ F) Z X Y := by
  let L : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : L ∘ ∇ F = fderiv ℝ F := by
    ext W v
    simp [L]
  have hdiff : DifferentiableAt ℝ (∇ F) Z :=
    (hF.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero Z
  have hfd : fderiv ℝ (fderiv ℝ F) Z = L.comp (fderiv ℝ (∇ F) Z) := by
    rw [← hcomp]
    exact (L.hasFDerivAt.comp Z hdiff.hasFDerivAt).fderiv
  rw [hfd]
  simp [L]

private lemma gradient_coord_gradient_eq {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) (α : Fin n) :
    ∇ (fun y ↦ (∇ u y) α) x = fderiv ℝ (∇ u) x (EuclideanSpace.single α 1) := by
  have hu1 : ContDiff ℝ 1 (∇ u) := hu.gradient_right (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (∇ u) x := hu1.differentiable one_ne_zero x
  have hsymm : (fderiv ℝ (∇ u) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Filter.Eventually.of_forall (hu.differentiable (by norm_num)))
      hdiff.hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_coord_apply hdiff α, coord_eq_inner_single _ α]
  have h1 : ⟪EuclideanSpace.single α 1, (fderiv ℝ (∇ u) x) v⟫ =
      ⟪(fderiv ℝ (∇ u) x) (EuclideanSpace.single α 1), v⟫ := by
    simpa [real_inner_comm] using (hsymm (EuclideanSpace.single α 1) v).symm
  exact h1

private lemma integral_inner_grad_eq_neg_integral_divVecField {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hV : ContDiff ℝ 1 V)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪V x, ∇ φ x⟫ = -∫ x, divVecField V x * φ x := by
  have hV_coord : ∀ α : Fin n, ContDiff ℝ 1 (fun y ↦ V y α) := fun α ↦ by
    have heq : (fun y ↦ V y α) = innerSL ℝ (EuclideanSpace.single α (1 : ℝ)) ∘ V :=
      funext fun y ↦ coord_eq_inner_single (V y) α
    rw [heq]
    exact (innerSL ℝ (EuclideanSpace.single α (1 : ℝ))).contDiff.comp hV
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪V x, ∇ φ x⟫ =
        ∑ α : Fin n, V x α * fderiv ℝ φ x (EuclideanSpace.single α 1) := fun x ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hgrad_coord : (∇ φ x) α = fderiv ℝ φ x (EuclideanSpace.single α 1) := by
      rw [coord_eq_inner_single, real_inner_comm, inner_gradient_left]
    rw [RCLike.inner_apply, conj_trivial, hgrad_coord, mul_comm]
  have hint_lhs : ∀ α : Fin n,
      Integrable (fun x ↦ V x α * fderiv ℝ φ x (EuclideanSpace.single α 1)) := fun α ↦ by
    have hc : Continuous (fun x ↦ V x α * fderiv ℝ φ x (EuclideanSpace.single α 1)) :=
      (hV_coord α).continuous.mul
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hsupp : HasCompactSupport
        (fun x ↦ V x α * fderiv ℝ φ x (EuclideanSpace.single α 1)) :=
      (hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single α 1)).mono fun x hx ↦ by
        simp only [Function.mem_support] at hx ⊢
        exact fun h ↦ hx (mul_eq_zero_of_right _ h)
    exact hc.integrable_of_hasCompactSupport hsupp
  have hint_rhs : ∀ α : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ V y α) x (EuclideanSpace.single α 1) * φ x) :=
    fun α ↦ by
      have hc : Continuous
          (fun x ↦ fderiv ℝ (fun y ↦ V y α) x (EuclideanSpace.single α 1) * φ x) :=
        (((hV_coord α).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          hφ.continuous
      exact hc.integrable_of_hasCompactSupport hφc.mul_left
  have hibp : ∀ α : Fin n,
      ∫ x, V x α * fderiv ℝ φ x (EuclideanSpace.single α 1) =
        -∫ x, fderiv ℝ (fun y ↦ V y α) x (EuclideanSpace.single α 1) * φ x := fun α ↦ by
    have hprod : Integrable (fun x ↦ V x α * φ x) :=
      ((hV_coord α).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hint_rhs α) (hint_lhs α) hprod
      (fun x _ ↦ (hV_coord α).differentiable one_ne_zero x)
      (fun x _ ↦ hφ.differentiable one_ne_zero x)
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun α _ ↦ hint_lhs α)]
  simp_rw [hibp, Finset.sum_neg_distrib, ← integral_finsetSum _ (fun α _ ↦ hint_rhs α),
    ← integral_neg]
  congr 1
  ext x
  simp [divVecField_def, Finset.sum_mul]

private lemma eq_zero_of_integral_mul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : E → ℝ} (hh : Continuous h)
    (hint : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ x, h x * φ x = 0)
    (x₀ : E) : h x₀ = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnhds : {x : E | h x < h x₀ / 2} ∈ 𝓝 x₀ :=
      (isOpen_lt hh continuous_const).mem_nhds (by simp; linarith)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hb_int : Integrable (b : E → ℝ) :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hhb_int : Integrable (fun x ↦ h x * b x) :=
      (hh.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
    have hle : ∀ x : E, h x * b x ≤ (h x₀ / 2) * b x := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ r
      · exact mul_le_mul_of_nonneg_right (le_of_lt (hball hx)) b.nonneg
      · have hb0 : b x = 0 := Function.notMem_support.1 (by rwa [b.support_eq])
        simp [hb0]
    have hcmp := integral_mono hhb_int (hb_int.const_mul (h x₀ / 2)) hle
    rw [hint b b.contDiff b.hasCompactSupport, integral_const_mul] at hcmp
    have hbpos : 0 < ∫ x, b x := b.integral_pos
    nlinarith
  · have hnhds : {x : E | h x₀ / 2 < h x} ∈ 𝓝 x₀ :=
      (isOpen_lt continuous_const hh).mem_nhds (by simp; linarith)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hb_int : Integrable (b : E → ℝ) :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hhb_int : Integrable (fun x ↦ h x * b x) :=
      (hh.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
    have hge : ∀ x : E, (h x₀ / 2) * b x ≤ h x * b x := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ r
      · exact mul_le_mul_of_nonneg_right (le_of_lt (hball hx)) b.nonneg
      · have hb0 : b x = 0 := Function.notMem_support.1 (by rwa [b.support_eq])
        simp [hb0]
    have hcmp := integral_mono (hb_int.const_mul (h x₀ / 2)) hhb_int hge
    rw [hint b b.contDiff b.hasCompactSupport, integral_const_mul] at hcmp
    have hbpos : 0 < ∫ x, b x := b.integral_pos
    nlinarith

/-- Weak variational characterization of `IsScalarEulerSolution`: for `C²` density `F` and `C²`
function `u`, the pointwise Euler–Lagrange equation holds everywhere on `ℝ²` if and only if
`∫ x, ⟪∇ F (∇ u x), ∇ φ x⟫_ℝ = 0` for every compactly supported `C¹` test function `φ`. -/
theorem isScalarEulerSolution_iff_weakForm {F u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u) :
    IsScalarEulerSolution F u ↔
      ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, ⟪∇ F (∇ u x), ∇ φ x⟫ = 0 := by
  let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ ∇ F (∇ u y)
  have hV : ContDiff ℝ 1 V :=
    (hF.gradient_right (m := 1) (by norm_num)).comp (hu.gradient_right (m := 1) (by norm_num))
  constructor
  · intro hsol φ hφ hφc
    rw [integral_inner_grad_eq_neg_integral_divVecField hV hφ hφc]
    simp [V, hsol _]
  · intro hweak x
    have hcont : Continuous (divVecField V) := by
      change Continuous fun y ↦ ∑ α : Fin 2, fderiv ℝ (fun z ↦ V z α) y (EuclideanSpace.single α 1)
      refine continuous_finsetSum _ fun α _ ↦ ?_
      have heq : (fun y ↦ V y α) = innerSL ℝ (EuclideanSpace.single α (1 : ℝ)) ∘ V :=
        funext fun y ↦ coord_eq_inner_single (V y) α
      have hfd_cont : Continuous (fderiv ℝ (fun y ↦ V y α)) := by
        rw [heq]
        exact ((innerSL ℝ (EuclideanSpace.single α (1 : ℝ))).contDiff.comp hV).continuous_fderiv
          one_ne_zero
      exact hfd_cont.clm_apply continuous_const
    refine eq_zero_of_integral_mul_eq_zero hcont (fun φ hφ hφc ↦ ?_) x
    have hibp := integral_inner_grad_eq_neg_integral_divVecField hV hφ hφc
    rw [hweak φ hφ hφc] at hibp
    linarith

private lemma linearized_weakForm_diffQuot_eq_zero
    {F u φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u)
    (hweak : ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x, ⟪∇ F (∇ u x), ∇ ψ x⟫ = 0)
    (α : Fin 2) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (t : ℝ) :
    let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ ∇ F (∇ u y)
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single α 1
    ∫ x, ⟪t⁻¹ • (V (x + t • v) - V x), ∇ φ x⟫ = 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let V : E → E := fun y ↦ ∇ F (∇ u y)
  let v : E := EuclideanSpace.single α 1
  have hV : ContDiff ℝ 1 V :=
    (hF.gradient_right (m := 1) (by norm_num)).comp (hu.gradient_right (m := 1) (by norm_num))
  let ψ : E → ℝ := fun x ↦ t⁻¹ * (φ (x - t • v) - φ x)
  have htr_cont : ContDiff ℝ 1 (fun x : E ↦ x - t • v) := contDiff_id.sub contDiff_const
  have hψ : ContDiff ℝ 1 ψ := contDiff_const.mul ((hφ.comp htr_cont).sub hφ)
  have htr_supp : HasCompactSupport (fun x : E ↦ φ (x - t • v)) :=
    hφc.comp_homeomorph (Homeomorph.subRight (t • v))
  have hψc : HasCompactSupport ψ := (htr_supp.sub hφc).mul_left
  have hgrad_ψ : ∀ x : E, ∇ ψ x = t⁻¹ • (∇ φ (x - t • v) - ∇ φ x) := fun x ↦ by
    have hd1 : DifferentiableAt ℝ (fun y : E ↦ φ (y - t • v)) x :=
      (hφ.differentiable one_ne_zero (x - t • v)).comp x
        (differentiableAt_id.sub (differentiableAt_const (t • v)))
    have hd2 : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
    have hgrad_tr : ∇ (fun y : E ↦ φ (y - t • v)) x = ∇ φ (x - t • v) := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, inner_gradient_left]
      have hfd : fderiv ℝ (fun y : E ↦ φ (y - t • v)) x =
          fderiv ℝ φ (x - t • v) := by
        have h1 := ((hφ.differentiable one_ne_zero (x - t • v)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const (t • v))).fderiv
        simpa [Function.comp_def] using h1
      rw [hfd]
    have hsmul : ∇ ψ x = t⁻¹ • ∇ (fun y : E ↦ φ (y - t • v) - φ y) x := by
      have hfn : ψ = t⁻¹ • ((fun y : E ↦ φ (y - t • v)) - φ) := rfl
      rw [hfn, TauCeti.gradient_const_smul, conj_trivial]
      rfl
    have hsub : ∇ (fun y : E ↦ φ (y - t • v) - φ y) x =
        ∇ (fun y : E ↦ φ (y - t • v)) x - ∇ φ x :=
      TauCeti.gradient_sub hd1 hd2
    rw [hsmul, hsub, hgrad_tr]
  have h0 := hweak ψ hψ hψc
  simp_rw [hgrad_ψ, inner_smul_right, inner_sub_right] at h0
  have hint1 : Integrable (fun x : E ↦ ⟪V x, ∇ φ (x - t • v)⟫) := by
    have hc : Continuous (fun x : E ↦ ⟪V x, ∇ φ (x - t • v)⟫) :=
      hV.continuous.inner ((hφ.continuous_gradient one_ne_zero).comp
        (continuous_id.sub continuous_const))
    have hs : HasCompactSupport (fun x : E ↦ ⟪V x, ∇ φ (x - t • v)⟫) :=
      (hφc.gradient.comp_homeomorph (Homeomorph.subRight (t • v))).mono fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, Function.comp_apply,
          Homeomorph.subRight_apply] at hx ⊢
        exact fun h ↦ hx (by rw [h, inner_zero_right])
    exact hc.integrable_of_hasCompactSupport hs
  have hint2 : Integrable (fun x : E ↦ ⟪V x, ∇ φ x⟫) :=
    (hV.continuous.inner (hφ.continuous_gradient one_ne_zero)).integrable_of_hasCompactSupport
      (hφc.gradient.mono fun x hx ↦ by
        simp only [Function.mem_support, ne_eq] at hx ⊢
        exact fun h ↦ hx (by rw [h, inner_zero_right]))
  have hint1_shift : Integrable (fun x : E ↦ ⟪V (x + t • v), ∇ φ x⟫) := by
    have hc : Continuous (fun x : E ↦ ⟪V (x + t • v), ∇ φ x⟫) :=
      (hV.continuous.comp (continuous_id.add continuous_const)).inner
        (hφ.continuous_gradient one_ne_zero)
    exact hc.integrable_of_hasCompactSupport (hφc.gradient.mono fun x hx ↦ by
      simp only [Function.mem_support, ne_eq] at hx ⊢
      exact fun h ↦ hx (by rw [h, inner_zero_right]))
  rw [integral_const_mul, integral_sub hint1 hint2] at h0
  have hshift : ∫ x : E, ⟪V x, ∇ φ (x - t • v)⟫ = ∫ x : E, ⟪V (x + t • v), ∇ φ x⟫ := by
    have h := integral_add_right_eq_self (μ := volume)
      (fun x : E ↦ ⟪V x, ∇ φ (x - t • v)⟫) (t • v)
    simpa only [add_sub_cancel_right] using h.symm
  rw [hshift, ← integral_sub hint1_shift hint2, ← integral_const_mul] at h0
  convert h0 using 2
  ext x
  rw [inner_smul_left, inner_sub_left, conj_trivial]

private lemma linearized_weakForm_bound_lim
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hV : ContDiff ℝ 1 V)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    let tseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    ∃ M₀ : ℝ, Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ M₀ * ‖v‖ * ‖∇ φ x‖) ∧
      (∀ k : ℕ, ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
        ‖⟪(tseq k)⁻¹ • (V (x + tseq k • v) - V x), ∇ φ x⟫‖ ≤ M₀ * ‖v‖ * ‖∇ φ x‖) ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin 2), Tendsto
        (fun k : ℕ ↦ ⟪(tseq k)⁻¹ • (V (x + tseq k • v) - V x), ∇ φ x⟫)
        atTop (𝓝 ⟪fderiv ℝ V x v, ∇ φ x⟫)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let tseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have ht_pos : ∀ k : ℕ, 0 < tseq k := fun k ↦ inv_pos.2 (by positivity)
  have ht_le_one : ∀ k : ℕ, tseq k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ht_tendsto : Tendsto tseq atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ (ht_pos k).ne'⟩
    have hlin : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hlin
  obtain ⟨R, hR_sub⟩ := hφc.gradient.isBounded.subset_closedBall (0 : E)
  let K' : Set E := Metric.closedBall (0 : E) (max R 0 + ‖v‖)
  have hK'_compact : IsCompact K' := isCompact_closedBall (0 : E) _
  obtain ⟨M, hM_bound⟩ := hK'_compact.exists_bound_of_continuousOn
    (hV.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max M 0, ?_, ?_, ?_⟩
  · exact (continuous_const.mul
      (hφ.continuous_gradient one_ne_zero).norm).integrable_of_hasCompactSupport
      hφc.gradient.norm.mul_left
  · intro k
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ tsupport (∇ φ)
    · have hxR : ‖x‖ ≤ max R 0 :=
        (mem_closedBall_zero_iff.1 (hR_sub hx)).trans (le_max_left R 0)
      have hxK : x ∈ K' := mem_closedBall_zero_iff.2 (by linarith [norm_nonneg v])
      have hyK : x + tseq k • v ∈ K' := mem_closedBall_zero_iff.2 <| by
        calc ‖x + tseq k • v‖
            ≤ ‖x‖ + ‖tseq k • v‖ := norm_add_le _ _
          _ = ‖x‖ + tseq k * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]
          _ ≤ max R 0 + 1 * ‖v‖ := add_le_add hxR (mul_le_mul_of_nonneg_right (ht_le_one k)
              (norm_nonneg v))
          _ = max R 0 + ‖v‖ := by ring
      have hmvt : ‖V (x + tseq k • v) - V x‖ ≤ max M 0 * ‖x + tseq k • v - x‖ :=
        (convex_closedBall (0 : E) _).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hV.differentiable one_ne_zero z)
          (fun z hz ↦ (hM_bound z hz).trans (le_max_left M 0)) hxK hyK
      have hquot : ‖(tseq k)⁻¹ • (V (x + tseq k • v) - V x)‖ ≤ max M 0 * ‖v‖ := by
        rw [add_sub_cancel_left] at hmvt
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)]
        rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le] at hmvt
        calc (tseq k)⁻¹ * ‖V (x + tseq k • v) - V x‖
            ≤ (tseq k)⁻¹ * (max M 0 * (tseq k * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (ht_pos k).le)
          _ = max M 0 * ‖v‖ := by field_simp [(ht_pos k).ne']
      calc ‖⟪(tseq k)⁻¹ • (V (x + tseq k • v) - V x), ∇ φ x⟫‖
          ≤ ‖(tseq k)⁻¹ • (V (x + tseq k • v) - V x)‖ * ‖∇ φ x‖ := norm_inner_le_norm _ _
        _ ≤ max M 0 * ‖v‖ * ‖∇ φ x‖ := mul_le_mul_of_nonneg_right hquot (norm_nonneg _)
    · have h0 : ∇ φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hline : HasDerivAt (fun s : ℝ ↦ V (x + s • v)) (fderiv ℝ V x v) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have h2 := (hV.differentiable one_ne_zero (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 h1
      simpa only [Function.comp_def, zero_smul, add_zero] using h2
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hline).comp ht_tendsto
    have hslope' : Tendsto (fun k : ℕ ↦ (tseq k)⁻¹ • (V (x + tseq k • v) - V x))
        atTop (𝓝 (fderiv ℝ V x v)) := by
      simpa [Function.comp_def, zero_add] using hslope
    exact Filter.Tendsto.inner hslope' tendsto_const_nhds

/-- Linearized weak Euler–Lagrange equation for `C²` solutions, proved via spatial difference
quotients without assuming `C³` regularity: for each coordinate `α : Fin 2` and every compactly
supported `C¹` test function `φ`,
`∫ x, D²F(∇ u(x))(∇(∂_α u)(x), ∇ φ(x)) = 0`. -/
theorem IsScalarEulerSolution.linearized_weakForm
    {F u φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution F u) (α : Fin 2) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ (fun y ↦ (∇ u y) α) x) (∇ φ x) = 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let V : E → E := fun y ↦ ∇ F (∇ u y)
  let v : E := EuclideanSpace.single α 1
  have hV : ContDiff ℝ 1 V :=
    (hF.gradient_right (m := 1) (by norm_num)).comp (hu.gradient_right (m := 1) (by norm_num))
  have hweak := (isScalarEulerSolution_iff_weakForm hF hu).1 hsol
  have hintegrand : ∀ x : E,
      fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ (fun y ↦ (∇ u y) α) x) (∇ φ x) =
        ⟪fderiv ℝ V x v, ∇ φ x⟫ := fun x ↦ by
    have hdF : DifferentiableAt ℝ (∇ F) (∇ u x) :=
      (hF.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero (∇ u x)
    have hdu : DifferentiableAt ℝ (∇ u) x :=
      (hu.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hchain : fderiv ℝ V x v = fderiv ℝ (∇ F) (∇ u x) (fderiv ℝ (∇ u) x v) := by
      change (fderiv ℝ ((∇ F) ∘ (∇ u)) x) v = _
      rw [fderiv_comp x hdF hdu, ContinuousLinearMap.comp_apply]
    rw [gradient_coord_gradient_eq hu x α, ← inner_fderiv_gradient_eq hF, hchain]
  simp_rw [hintegrand]
  have hdiff_zero : ∀ t : ℝ, ∫ x, ⟪t⁻¹ • (V (x + t • v) - V x), ∇ φ x⟫ = 0 :=
    linearized_weakForm_diffQuot_eq_zero hF hu hweak α hφ hφc
  let tseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  obtain ⟨M₀, hdom_int, hbound, hlim⟩ := linearized_weakForm_bound_lim hV hφ hφc v
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x : E ↦ ⟪(tseq k)⁻¹ • (V (x + tseq k • v) - V x), ∇ φ x⟫) volume := fun k ↦ by
    have hc : Continuous (fun x : E ↦
        ⟪(tseq k)⁻¹ • (V (x + tseq k • v) - V x), ∇ φ x⟫) := by
      have h1 : Continuous (fun x : E ↦ V (x + tseq k • v) - V x) :=
        (hV.continuous.comp (continuous_id.add continuous_const)).sub hV.continuous
      have h2 : Continuous (fun x : E ↦ (tseq k)⁻¹ • (V (x + tseq k • v) - V x)) :=
        h1.const_smul (tseq k)⁻¹
      exact h2.inner (hφ.continuous_gradient one_ne_zero)
    exact hc.aestronglyMeasurable
  have htend_int := tendsto_integral_of_dominated_convergence
    (fun x : E ↦ M₀ * ‖v‖ * ‖∇ φ x‖) hmeas hdom_int hbound hlim
  have hzero_seq : (fun k : ℕ ↦ ∫ x : E, ⟪(tseq k)⁻¹ • (V (x + tseq k • v) - V x), ∇ φ x⟫) =
      fun _ ↦ 0 := funext fun k ↦ hdiff_zero (tseq k)
  rw [hzero_seq] at htend_int
  exact tendsto_nhds_unique htend_int tendsto_const_nhds

/-- Pointwise trace form of the scalar Euler–Lagrange equation: for `C²` density `F` and `C²`
solution `u`, the standard-basis trace of `D²F(∇ u(x)) ∘ D(∇ u)(x)` vanishes at every `x`. -/
theorem IsScalarEulerSolution.trace_hessian_eq_zero
    {F u : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution F u) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
      (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1)) (EuclideanSpace.single α 1) = 0 := by
  have hdF : DifferentiableAt ℝ (∇ F) (∇ u x) :=
    (hF.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero (∇ u x)
  have hdu : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hV_diff : DifferentiableAt ℝ (fun y ↦ ∇ F (∇ u y)) x := hdF.comp x hdu
  have hx := hsol x
  rw [divVecField_def] at hx
  rw [← hx]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hchain : fderiv ℝ (fun y ↦ ∇ F (∇ u y)) x (EuclideanSpace.single α 1) =
      fderiv ℝ (∇ F) (∇ u x) (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1)) := by
    change (fderiv ℝ ((∇ F) ∘ (∇ u)) x) (EuclideanSpace.single α 1) = _
    rw [fderiv_comp x hdF hdu, ContinuousLinearMap.comp_apply]
  rw [fderiv_coord_apply hV_diff α, coord_eq_inner_single _ α, real_inner_comm, hchain,
    inner_fderiv_gradient_eq hF]

/-- Orthonormal-basis invariance of the Hessian trace for a `C²` scalar Euler–Lagrange solution:
for any orthonormal basis `b` of `EuclideanSpace ℝ (Fin 2)`, the trace along `b` vanishes. -/
theorem IsScalarEulerSolution.trace_hessian_orthonormalBasis_eq_zero
    {F u : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution F u) (x : EuclideanSpace ℝ (Fin 2))
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
      (fderiv ℝ (∇ u) x (b i)) (b i) = 0 := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (fderiv ℝ (∇ F) (∇ u x)).comp (fderiv ℝ (∇ u) x)
  have hterm : ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ F) (∇ u x) (fderiv ℝ (∇ u) x v) v = ⟪T v, v⟫ := fun v ↦ by
    rw [← inner_fderiv_gradient_eq hF]
    rfl
  simp_rw [hterm]
  have hswap : ∑ i : Fin 2, ⟪T (b i), b i⟫ = ∑ α : Fin 2, ⟪T (e α), e α⟫ := by
    have hexp : ∀ i : Fin 2, ⟪T (b i), b i⟫ =
        ∑ α : Fin 2, ⟪e α, b i⟫ * ⟪T (e α), b i⟫ := fun i ↦ by
      have h1 : T (b i) = ∑ α : Fin 2, ⟪e α, b i⟫ • T (e α) := by
        conv_lhs => rw [← e.sum_repr' (b i)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_smul]
      rw [h1, sum_inner]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [inner_smul_left, conj_trivial]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h2 : ∑ i : Fin 2, ⟪e α, b i⟫ * ⟪T (e α), b i⟫ =
        ⟪T (e α), ∑ i : Fin 2, ⟪b i, e α⟫ • b i⟫ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm (b i) (e α)]
    rw [h2, b.sum_repr' (e α)]
  rw [hswap]
  have h0 := hsol.trace_hessian_eq_zero hF hu x
  simpa only [hterm, e, EuclideanSpace.basisFun_apply] using h0

end ScalarEulerLagrange

/-! ### Section 2: `C²` Regularity and Eigenstructure of Radial Densities `Z ↦ g ‖Z‖` -/

section RadialDensityRegularity

/-- On `(0, ∞)`, `derivWithin g (Set.Ici 0)` agrees with the ordinary derivative `deriv g`. -/
theorem derivWithin_Ici_eq_deriv_of_pos (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    derivWithin g (Set.Ici 0) t = deriv g t :=
  derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- On `(0, ∞)`, `derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0)` agrees with
`deriv (deriv g)`. -/
theorem derivWithin_derivWithin_Ici_eq_deriv2_of_pos (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t = deriv (deriv g) t := by
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact derivWithin_Ici_eq_deriv_of_pos g hs

/-- Radial slope `a(t) = g'_+(t) / t` for `t ≠ 0`, continuously extended at `t = 0` by
`a(0) = g''_+(0)`. -/
noncomputable def radialSlope (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then
    derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0
  else
    derivWithin g (Set.Ici 0) t / t

/-- Definitional expansion of `radialSlope`. -/
theorem radialSlope_def (g : ℝ → ℝ) (t : ℝ) :
    radialSlope g t =
      if t = 0 then
        derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0
      else
        derivWithin g (Set.Ici 0) t / t :=
  rfl

/-- At `t = 0`, `radialSlope g 0` equals the second right-hand derivative `g''_+(0)`. -/
@[simp, grind =]
theorem radialSlope_zero (g : ℝ → ℝ) :
    radialSlope g 0 = derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 := by
  simp [radialSlope_def]

/-- Away from `0`, `radialSlope g t = derivWithin g (Set.Ici 0) t / t`. -/
theorem radialSlope_of_ne_zero (g : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) :
    radialSlope g t = derivWithin g (Set.Ici 0) t / t := by
  simp [radialSlope_def, ht]

/-- Mean-value representation of `radialSlope g t = g''(c)` for some `c ∈ (0, t)` when `t > 0`
and `g'_+(0) = 0`. -/
theorem radialSlope_exists_eq_deriv2 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg0 : derivWithin g (Set.Ici 0) 0 = 0) {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Set.Ioo 0 t,
      radialSlope g t = derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) c := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  have hg₁_cont : ContinuousOn g₁ (Set.Ici 0) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Set.Ici 0) :=
    hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)
  have hg₁_hasDeriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt g₁ (g₂ x) x := fun x hx ↦
    ((hg₁_c1.differentiableOn one_ne_zero x hx.1.le).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds hx.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g₁ g₂ ht
    (hg₁_cont.mono (Icc_subset_Ici_self)) (fun x hx ↦ hg₁_hasDeriv x hx)
  refine ⟨c, hc, ?_⟩
  rw [radialSlope_of_ne_zero g ht.ne']
  simpa [g₁, g₂, hg0] using hslope.symm

/-- For `g ∈ C²([0, ∞))` with `g'_+(0) = 0`, the radial slope `radialSlope g` is continuous on
`[0, ∞)`. -/
theorem continuousOn_radialSlope {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg0 : derivWithin g (Set.Ici 0) 0 = 0) :
    ContinuousOn (radialSlope g) (Set.Ici 0) := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  have hg₁_cont : ContinuousOn g₁ (Set.Ici 0) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hg₂_cont : ContinuousOn g₂ (Set.Ici 0) :=
    (hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)).continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) le_rfl
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hg₂_at0 := Metric.continuousWithinAt_iff.1 (hg₂_cont 0 self_mem_Ici) ε hε
    obtain ⟨δ, hδ, hclose⟩ := hg₂_at0
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.1 hs) with rfl | hs_pos
    · simpa using hε
    · obtain ⟨c, hc, hval⟩ := radialSlope_exists_eq_deriv2 hg hg0 hs_pos
      rw [hval, radialSlope_zero]
      refine hclose hc.1.le ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hdist
      exact hc.2.trans hdist
  · have hev : radialSlope g =ᶠ[𝓝 t] fun s ↦ g₁ s / s := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      exact radialSlope_of_ne_zero g hs.ne'
    have hcont_at : ContinuousAt (fun s ↦ g₁ s / s) t :=
      (hg₁_cont.continuousAt (Ici_mem_nhds ht_pos)).div continuousAt_id ht_pos.ne'
    exact (hcont_at.congr_of_eventuallyEq hev).continuousWithinAt

/-- Differentiability and derivative formula for `radialSlope g` at any `t > 0`. -/
theorem hasDerivAt_radialSlope {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialSlope g)
      ((derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t * t -
        derivWithin g (Set.Ici 0) t) / t ^ 2) t := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Set.Ici 0) :=
    hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)
  have hg₁_der : HasDerivAt g₁ (g₂ t) t :=
    ((hg₁_c1.differentiableOn one_ne_zero t ht.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds ht)
  have hdiv : HasDerivAt (fun s ↦ g₁ s / s) ((g₂ t * t - g₁ t) / t ^ 2) t := by
    have h := hg₁_der.fun_div (hasDerivAt_id t) ht.ne'
    simpa only [id_eq, mul_one] using h
  have hev : radialSlope g =ᶠ[𝓝 t] fun s ↦ g₁ s / s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact radialSlope_of_ne_zero g hs.ne'
  exact hdiv.congr_of_eventuallyEq hev

/-- Differential identity `a(t) + t a'(t) = g''(t)` for the radial slope on `(0, ∞)`. -/
theorem radialSlope_add_mul_deriv_eq {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    radialSlope g t + t * deriv (radialSlope g) t =
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t := by
  rw [radialSlope_of_ne_zero g ht.ne', (hasDerivAt_radialSlope hg ht).deriv]
  field_simp [ht.ne']
  ring

private noncomputable def innerCLM {n : ℕ} :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  { toFun := innerSL ℝ
    map_add' := map_add (innerSL ℝ)
    map_smul' := fun _ _ ↦ by simp
    cont := (innerSL ℝ).continuous }

private lemma innerCLM_apply {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n)) :
    innerCLM X Y = ⟪X, Y⟫ :=
  rfl

private lemma hasFDerivAt_norm_euclidean {n : ℕ} {Z : EuclideanSpace ℝ (Fin n)} (hZ : Z ≠ 0) :
    HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n) ↦ ‖W‖)
      (‖Z‖⁻¹ • innerSL ℝ Z) Z := by
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  have hsq : HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n) ↦ ‖W‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ Z) Z := by
    simpa only [Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul ℝ 2] using
      (hasStrictFDerivAt_norm_sq Z).hasFDerivAt
  have hsqrt := hsq.sqrt (sq_pos_of_pos hZ_pos).ne'
  have hfun : (Real.sqrt ∘ fun W : EuclideanSpace ℝ (Fin n) ↦ ‖W‖ ^ 2) = fun W ↦ ‖W‖ := by
    ext W
    exact Real.sqrt_sq (norm_nonneg W)
  have hder : (1 / (2 * √(‖Z‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ Z) = ‖Z‖⁻¹ • innerSL ℝ Z := by
    rw [Real.sqrt_sq (norm_nonneg Z), smul_smul]
    congr 1
    field_simp [hZ_pos.ne']
  change HasFDerivAt (Real.sqrt ∘ fun W : EuclideanSpace ℝ (Fin n) ↦ ‖W‖ ^ 2) _ Z at hsqrt
  rwa [hfun, hder] at hsqrt

private lemma hasFDerivAt_comp_norm {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (Z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)
      (radialSlope g ‖Z‖ • innerCLM Z) Z := by
  let g₁ := derivWithin g (Set.Ici 0)
  by_cases hZ : Z = 0
  · subst hZ
    have hzero : radialSlope g ‖(0 : EuclideanSpace ℝ (Fin n))‖ •
        innerCLM (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
      simp
    rw [hzero, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hg₁_cont : ContinuousWithinAt g₁ (Set.Ici 0) 0 :=
      (hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)) 0 self_mem_Ici
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 hg₁_cont c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with W hW
    simp only [zero_add, zero_apply, sub_zero, Real.norm_eq_abs]
    by_cases hW0 : W = 0
    · subst hW0; simp
    · have hW_pos : 0 < ‖W‖ := norm_pos_iff.2 hW0
      have hg_diff : ∀ s ∈ Set.Ioo 0 ‖W‖, HasDerivAt g (g₁ s) s := fun s hs ↦
        (((hg.differentiableOn (by norm_num)) s hs.1.le).hasDerivWithinAt).hasDerivAt
          (Ici_mem_nhds hs.1)
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope g g₁ hW_pos
        (hg.continuousOn.mono Icc_subset_Ici_self) hg_diff
      have hval : g ‖W‖ - g 0 = g₁ ξ * ‖W‖ := by
        rw [sub_zero] at hmvt
        exact (eq_div_iff hW_pos.ne').1 hmvt |>.symm
      have hξ_lt : dist ξ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
        rw [mem_ball_zero_iff] at hW
        exact hξ.2.trans hW
      have hg₁_small : |g₁ ξ| ≤ c := by
        have h := hclose hξ.1.le hξ_lt
        have hg1_0 : g₁ 0 = 0 := hg0
        rw [Real.dist_eq] at h
        change |g₁ ξ - g₁ 0| < c at h
        rw [hg1_0, sub_zero] at h
        exact h.le
      rw [norm_zero, hval, abs_mul, abs_of_pos hW_pos]
      exact mul_le_mul_of_nonneg_right hg₁_small hW_pos.le
  · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
    have hg_der : HasDerivAt g (g₁ ‖Z‖) ‖Z‖ :=
      (((hg.differentiableOn (by norm_num)) ‖Z‖ hZ_pos.le).hasDerivWithinAt).hasDerivAt
        (Ici_mem_nhds hZ_pos)
    have hcomp := hg_der.comp_hasFDerivAt Z (hasFDerivAt_norm_euclidean hZ)
    have hder : g₁ ‖Z‖ • (‖Z‖⁻¹ • innerSL ℝ Z) = radialSlope g ‖Z‖ • innerCLM Z := by
      rw [smul_smul, radialSlope_of_ne_zero g hZ_pos.ne', div_eq_mul_inv]
      rfl
    simpa only [Function.comp_def, hder] using hcomp

/-- Exact gradient formula for a radial density `Z ↦ g ‖Z‖` at every `Z` (including `Z = 0`):
`∇ (fun W ↦ g ‖W‖) Z = radialSlope g ‖Z‖ • Z`. -/
theorem gradient_comp_norm {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (Z : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖) Z = radialSlope g ‖Z‖ • Z := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_comp_norm hg hg0 Z).congr_fderiv ?_
  ext Y
  simp [innerCLM_apply]

private noncomputable def radialHessianCLM {n : ℕ} (g : ℝ → ℝ)
    (Z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if Z = 0 then
    derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 • innerCLM
  else
    radialSlope g ‖Z‖ • innerCLM +
      (((derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ - radialSlope g ‖Z‖) /
        ‖Z‖ ^ 2) • innerSL ℝ Z).smulRight (innerCLM Z)

private lemma hasFDerivAt_fderiv_comp_norm {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (Z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖))
      (radialHessianCLM g Z) Z := by
  have hfd1 : fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖) =
      fun W ↦ radialSlope g ‖W‖ • innerCLM W :=
    funext fun W ↦ (hasFDerivAt_comp_norm hg hg0 W).fderiv
  rw [hfd1]
  by_cases hZ : Z = 0
  · subst hZ
    simp only [radialHessianCLM, ↓reduceIte]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : ContinuousWithinAt (radialSlope g) (Set.Ici 0) 0 :=
      continuousOn_radialSlope hg hg0 0 self_mem_Ici
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 hcont c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with W hW
    simp only [zero_add, norm_zero, radialSlope_zero, map_zero, smul_zero, sub_zero]
    have hdiff : radialSlope g ‖W‖ • innerCLM W -
        derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 • innerCLM W =
        (radialSlope g ‖W‖ - derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0) •
          innerCLM W :=
      (sub_smul _ _ _).symm
    change ‖radialSlope g ‖W‖ • innerCLM W -
        derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 • innerCLM W‖ ≤ c * ‖W‖
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hnorm_inner : ‖innerCLM W‖ ≤ ‖W‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) fun Y ↦ ?_
      rw [innerCLM_apply]
      exact norm_inner_le_norm W Y
    have hdist : dist ‖W‖ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg W)]
      simpa [mem_ball_zero_iff] using hW
    have habs :
        |radialSlope g ‖W‖ - derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0| ≤ c := by
      have h := hclose (norm_nonneg W) hdist
      rw [Real.dist_eq, radialSlope_zero] at h
      exact h.le
    calc |radialSlope g ‖W‖ - derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0| *
          ‖innerCLM W‖
        ≤ c * ‖innerCLM W‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ ≤ c * ‖W‖ := mul_le_mul_of_nonneg_left hnorm_inner hc.le
  · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
    simp only [radialHessianCLM, hZ, ↓reduceIte]
    have hcoeff : HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n) ↦ radialSlope g ‖W‖)
        (((derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ - radialSlope g ‖Z‖) /
          ‖Z‖ ^ 2) • innerSL ℝ Z) Z := by
      have h1 := (hasDerivAt_radialSlope hg hZ_pos).comp_hasFDerivAt Z
        (hasFDerivAt_norm_euclidean hZ)
      have hder : ((derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ * ‖Z‖ -
            derivWithin g (Set.Ici 0) ‖Z‖) / ‖Z‖ ^ 2) • (‖Z‖⁻¹ • innerSL ℝ Z) =
          ((derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ - radialSlope g ‖Z‖) /
            ‖Z‖ ^ 2) • innerSL ℝ Z := by
        rw [smul_smul, radialSlope_of_ne_zero g hZ_pos.ne']
        congr 1
        field_simp [hZ_pos.ne']
      simpa only [Function.comp_def, hder] using h1
    exact (hcoeff.fun_smul (innerCLM (n := n)).hasFDerivAt).congr_fderiv (by
      ext X Y
      simp [innerCLM_apply])

private lemma continuous_radialHessianCLM {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0) :
    Continuous (radialHessianCLM (n := n) g) := by
  let g₂ := derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0)
  have hg₂_cont : ContinuousOn g₂ (Set.Ici 0) :=
    (hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)).continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) le_rfl
  have ha_cont : ContinuousOn (radialSlope g) (Set.Ici 0) := continuousOn_radialSlope hg hg0
  rw [continuous_iff_continuousAt]
  intro Z
  by_cases hZ : Z = 0
  · subst hZ
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, ha_close⟩ :=
      Metric.continuousWithinAt_iff.1 (ha_cont 0 self_mem_Ici) (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, hg₂_close⟩ :=
      Metric.continuousWithinAt_iff.1 (hg₂_cont 0 self_mem_Ici) (ε / 4) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun W hW ↦ ?_⟩
    rw [dist_eq_norm]
    by_cases hW0 : W = 0
    · subst hW0; simpa [dist_self] using hε
    · have hW_pos : 0 < ‖W‖ := norm_pos_iff.2 hW0
      have hW_lt₁ : dist ‖W‖ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hW_pos]
        exact (mem_ball_zero_iff.1 hW).trans_le (min_le_left _ _)
      have hW_lt₂ : dist ‖W‖ 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hW_pos]
        exact (mem_ball_zero_iff.1 hW).trans_le (min_le_right _ _)
      have hb₁ : |radialSlope g ‖W‖ - g₂ 0| ≤ ε / 4 := by
        have h := ha_close hW_pos.le hW_lt₁
        rw [Real.dist_eq, radialSlope_zero] at h
        exact h.le
      have hb₂ : |g₂ ‖W‖ - g₂ 0| ≤ ε / 4 := by
        have h := hg₂_close hW_pos.le hW_lt₂
        rw [Real.dist_eq] at h
        exact h.le
      have hb₃ : |g₂ ‖W‖ - radialSlope g ‖W‖| ≤ 2 * (ε / 4) := by
        calc |g₂ ‖W‖ - radialSlope g ‖W‖|
            = |(g₂ ‖W‖ - g₂ 0) - (radialSlope g ‖W‖ - g₂ 0)| := by ring_nf
          _ ≤ |g₂ ‖W‖ - g₂ 0| + |radialSlope g ‖W‖ - g₂ 0| := abs_sub _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add hb₂ hb₁
          _ = 2 * (ε / 4) := by ring
      have hop : ‖radialHessianCLM g W - radialHessianCLM g 0‖ ≤
          |radialSlope g ‖W‖ - g₂ 0| + |g₂ ‖W‖ - radialSlope g ‖W‖| := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y ↦ ?_
        simp only [radialHessianCLM, hW0, ↓reduceIte, sub_apply, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, innerCLM_apply, innerSL_apply_apply,
          Real.norm_eq_abs, smul_eq_mul]
        have hrew : radialSlope g ‖W‖ * ⟪X, Y⟫ +
              (g₂ ‖W‖ - radialSlope g ‖W‖) / ‖W‖ ^ 2 * ⟪W, X⟫ * ⟪W, Y⟫ -
              g₂ 0 * ⟪X, Y⟫ =
            (radialSlope g ‖W‖ - g₂ 0) * ⟪X, Y⟫ +
              (g₂ ‖W‖ - radialSlope g ‖W‖) * ((⟪W, X⟫ * ⟪W, Y⟫) / ‖W‖ ^ 2) := by
          ring
        change |(radialSlope g ‖W‖ * ⟪X, Y⟫ +
              (g₂ ‖W‖ - radialSlope g ‖W‖) / ‖W‖ ^ 2 * ⟪W, X⟫ * ⟪W, Y⟫) -
              g₂ 0 * ⟪X, Y⟫| ≤ _
        rw [hrew]
        have hcs1 : |⟪X, Y⟫| ≤ ‖X‖ * ‖Y‖ := abs_real_inner_le_norm X Y
        have hcs2 : |(⟪W, X⟫ * ⟪W, Y⟫) / ‖W‖ ^ 2| ≤ ‖X‖ * ‖Y‖ := by
          rw [abs_div, abs_mul, abs_pow, abs_norm, div_le_iff₀ (sq_pos_of_pos hW_pos)]
          have h1 := abs_real_inner_le_norm W X
          have h2 := abs_real_inner_le_norm W Y
          calc |⟪W, X⟫| * |⟪W, Y⟫|
              ≤ (‖W‖ * ‖X‖) * (‖W‖ * ‖Y‖) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = ‖X‖ * ‖Y‖ * ‖W‖ ^ 2 := by ring
        calc |(radialSlope g ‖W‖ - g₂ 0) * ⟪X, Y⟫ +
              (g₂ ‖W‖ - radialSlope g ‖W‖) * ((⟪W, X⟫ * ⟪W, Y⟫) / ‖W‖ ^ 2)|
            ≤ |(radialSlope g ‖W‖ - g₂ 0) * ⟪X, Y⟫| +
              |(g₂ ‖W‖ - radialSlope g ‖W‖) * ((⟪W, X⟫ * ⟪W, Y⟫) / ‖W‖ ^ 2)| :=
              abs_add_le _ _
          _ = |radialSlope g ‖W‖ - g₂ 0| * |⟪X, Y⟫| +
              |g₂ ‖W‖ - radialSlope g ‖W‖| * |(⟪W, X⟫ * ⟪W, Y⟫) / ‖W‖ ^ 2| := by
              rw [abs_mul, abs_mul]
          _ ≤ |radialSlope g ‖W‖ - g₂ 0| * (‖X‖ * ‖Y‖) +
              |g₂ ‖W‖ - radialSlope g ‖W‖| * (‖X‖ * ‖Y‖) :=
              add_le_add (mul_le_mul_of_nonneg_left hcs1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hcs2 (abs_nonneg _))
          _ = (|radialSlope g ‖W‖ - g₂ 0| + |g₂ ‖W‖ - radialSlope g ‖W‖|) * ‖X‖ * ‖Y‖ := by
              ring
      calc ‖radialHessianCLM g W - radialHessianCLM g 0‖
          ≤ |radialSlope g ‖W‖ - g₂ 0| + |g₂ ‖W‖ - radialSlope g ‖W‖| := hop
        _ ≤ ε / 4 + 2 * (ε / 4) := add_le_add hb₁ hb₃
        _ < ε := by linarith
  · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
    let G : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun W ↦ radialSlope g ‖W‖ • innerCLM +
        (((g₂ ‖W‖ - radialSlope g ‖W‖) / ‖W‖ ^ 2) • innerSL ℝ W).smulRight (innerCLM W)
    have hev : radialHessianCLM g =ᶠ[𝓝 Z] G := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hZ] with W hW
      have hW0 : W ≠ 0 := mem_compl_singleton_iff.1 hW
      simp [radialHessianCLM, G, g₂, hW0]
    have ha_at : ContinuousAt (fun W : EuclideanSpace ℝ (Fin n) ↦ radialSlope g ‖W‖) Z :=
      (ha_cont.continuousAt (Ici_mem_nhds hZ_pos)).comp continuous_norm.continuousAt
    have hg₂_at : ContinuousAt (fun W : EuclideanSpace ℝ (Fin n) ↦ g₂ ‖W‖) Z :=
      (hg₂_cont.continuousAt (Ici_mem_nhds hZ_pos)).comp continuous_norm.continuousAt
    have hsc_at : ContinuousAt
        (fun W : EuclideanSpace ℝ (Fin n) ↦ (g₂ ‖W‖ - radialSlope g ‖W‖) / ‖W‖ ^ 2) Z :=
      (hg₂_at.sub ha_at).div (continuous_norm.pow 2).continuousAt (sq_pos_of_pos hZ_pos).ne'
    have hsmulRight : ContinuousAt
        (fun W : EuclideanSpace ℝ (Fin n) ↦
          (((g₂ ‖W‖ - radialSlope g ‖W‖) / ‖W‖ ^ 2) • innerSL ℝ W).smulRight (innerCLM W)) Z :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).continuous₂.continuousAt.comp
        ((hsc_at.smul (innerSL ℝ).continuous.continuousAt).prodMk
          (innerCLM (n := n)).continuous.continuousAt)
    have hG_at : ContinuousAt G Z :=
      (ha_at.smul continuousAt_const).add hsmulRight
    exact hG_at.congr_of_eventuallyEq hev

/-- Global `C²` regularity of `Z ↦ g ‖Z‖` on `EuclideanSpace ℝ (Fin n)`: if `g ∈ C²([0, ∞))` and
`g'_+(0) = 0`, then `fun Z : EuclideanSpace ℝ (Fin n) ↦ g ‖Z‖` is `ContDiff ℝ 2` across the
origin without depending on values of `g` on `(-∞, 0)`. -/
theorem contDiff_two_comp_norm_of_contDiffOn_Ici {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0) :
    ContDiff ℝ 2 (fun Z : EuclideanSpace ℝ (Fin n) ↦ g ‖Z‖) := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun Z ↦ g ‖Z‖
  have hdiffF : Differentiable ℝ F := fun Z ↦ (hasFDerivAt_comp_norm hg hg0 Z).differentiableAt
  have hdiff_fdF : Differentiable ℝ (fderiv ℝ F) :=
    fun Z ↦ (hasFDerivAt_fderiv_comp_norm hg hg0 Z).differentiableAt
  have hfd2_eq : fderiv ℝ (fderiv ℝ F) = radialHessianCLM g :=
    funext fun Z ↦ (hasFDerivAt_fderiv_comp_norm hg hg0 Z).fderiv
  have hc1 : ContDiff ℝ 1 (fderiv ℝ F) := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨hdiff_fdF, hfd2_eq ▸ continuous_radialHessianCLM hg hg0⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  exact ⟨hdiffF, by simp, hc1⟩

/-- Second Fréchet derivative of `Z ↦ g ‖Z‖` at the origin:
`D²F(0)(X, Y) = g''_+(0) * ⟪X, Y⟫_ℝ`. -/
theorem hessian_comp_norm_zero {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (X Y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun Z : EuclideanSpace ℝ (Fin n) ↦ g ‖Z‖)) 0 X Y =
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 * ⟪X, Y⟫ := by
  rw [(hasFDerivAt_fderiv_comp_norm hg hg0 (0 : EuclideanSpace ℝ (Fin n))).fderiv]
  simp [radialHessianCLM, innerCLM_apply]

/-- Orthogonal-radial decomposition of the second Fréchet derivative of `W ↦ g ‖W‖` at `Z ≠ 0`. -/
theorem hessian_comp_norm_of_ne_zero {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {Z : EuclideanSpace ℝ (Fin n)} (hZ : Z ≠ 0) (X Y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) Z X Y =
      (derivWithin g (Set.Ici 0) ‖Z‖ / ‖Z‖) * (⟪X, Y⟫ - ⟪X, Z⟫ * ⟪Y, Z⟫ / ‖Z‖ ^ 2) +
        derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ *
          (⟪X, Z⟫ * ⟪Y, Z⟫ / ‖Z‖ ^ 2) := by
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  rw [(hasFDerivAt_fderiv_comp_norm hg hg0 Z).fderiv]
  simp only [radialHessianCLM, hZ, ↓reduceIte, radialSlope_of_ne_zero g hZ_pos.ne',
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_comm Z X, real_inner_comm Z Y]
  field_simp [hZ_pos.ne']
  ring

/-- Radial eigenvalue action of the Hessian bilinear form of `W ↦ g ‖W‖` along `Z ≠ 0`. -/
theorem hessian_comp_norm_self_dir {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {Z : EuclideanSpace ℝ (Fin n)} (hZ : Z ≠ 0) (Y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) Z Z Y =
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ * ⟪Z, Y⟫ := by
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  rw [hessian_comp_norm_of_ne_zero hg hg0 hZ Z Y, real_inner_self_eq_norm_sq, real_inner_comm Y Z]
  field_simp [hZ_pos.ne']
  ring

/-- Radial eigenvalue action of `fderiv ℝ (∇ (fun W ↦ g ‖W‖)) Z` along `Z ≠ 0`:
`fderiv ℝ (∇ F) Z Z = g''_+(‖Z‖) • Z`. -/
theorem fderiv_gradient_comp_norm_self_dir {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {Z : EuclideanSpace ℝ (Fin n)} (hZ : Z ≠ 0) :
    fderiv ℝ (∇ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) Z Z =
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ • Z := by
  have hF : ContDiff ℝ 2 (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖) :=
    contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0
  refine ext_inner_right ℝ fun Y ↦ ?_
  rw [inner_fderiv_gradient_eq hF, hessian_comp_norm_self_dir hg hg0 hZ Y, inner_smul_left,
    conj_trivial]

/-- Tangential eigenvalue action of the Hessian bilinear form of `W ↦ g ‖W‖` on `τ` orthogonal to
`Z ≠ 0`. -/
theorem hessian_comp_norm_orth_dir {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {Z τ : EuclideanSpace ℝ (Fin n)} (hZ : Z ≠ 0) (hτ : ⟪τ, Z⟫ = 0)
    (Y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) Z τ Y =
      (derivWithin g (Set.Ici 0) ‖Z‖ / ‖Z‖) * ⟪τ, Y⟫ := by
  rw [hessian_comp_norm_of_ne_zero hg hg0 hZ τ Y, hτ]
  ring

/-- Tangential eigenvalue action of `fderiv ℝ (∇ (fun W ↦ g ‖W‖)) Z` on `τ` orthogonal to `Z ≠ 0`:
`fderiv ℝ (∇ F) Z τ = (g'_+(‖Z‖) / ‖Z‖) • τ`. -/
theorem fderiv_gradient_comp_norm_orth_dir {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {Z τ : EuclideanSpace ℝ (Fin n)} (hZ : Z ≠ 0) (hτ : ⟪τ, Z⟫ = 0) :
    fderiv ℝ (∇ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) Z τ =
      (derivWithin g (Set.Ici 0) ‖Z‖ / ‖Z‖) • τ := by
  have hF : ContDiff ℝ 2 (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖) :=
    contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0
  refine ext_inner_right ℝ fun Y ↦ ?_
  rw [inner_fderiv_gradient_eq hF, hessian_comp_norm_orth_dir hg hg0 hZ hτ Y, inner_smul_left,
    conj_trivial]

/-- Action of `fderiv ℝ (∇ (fun W ↦ g ‖W‖))` at the origin `0`. -/
theorem fderiv_gradient_comp_norm_zero {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (X : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (∇ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) 0 X =
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 • X := by
  have hF : ContDiff ℝ 2 (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖) :=
    contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0
  refine ext_inner_right ℝ fun Y ↦ ?_
  rw [inner_fderiv_gradient_eq hF, hessian_comp_norm_zero hg hg0 X Y, inner_smul_left,
    conj_trivial]

end RadialDensityRegularity

end Papers.arxiv_2101_00623

end
