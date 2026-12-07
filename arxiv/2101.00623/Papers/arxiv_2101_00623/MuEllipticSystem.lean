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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Matrix Gradients, Weak and Linearized Euler–Lagrange Systems, and Linear Growth

This module formalizes the foundational analytic and variational framework for entire vector-valued
solutions `u : ℝ² → ℝ^N` of degenerate `μ`-elliptic Euler–Lagrange systems of linear growth in
Lean with standard axioms:

- **Euclidean matrix gradients, rank-one tensor products, and Frobenius Hessians**:
  `gradMat`, `tensorVec`, `hessianMatSq`, the product rule `gradMat_smul_fun`, and the affine
  characterization `hessianMatSq_eq_zero_iff_exists_affineMap` (along with the continuous linear
  map form `hessianMatSq_eq_zero_iff_exists_clm_add`) of maps with identically vanishing second
  derivatives.
- **Strong, weak, shifted-weak, and linearized Euler–Lagrange systems**:
  `divMatField`, `IsEulerSystemSolution`, the equivalence `isEulerSystemSolution_iff_weakForm`
  with compactly supported `C¹` weak solutions, the shifted identity
  `IsEulerSystemSolution.integral_grad_sub_grad_zero_eq_zero`, and the difference-quotient
  derivation of `IsEulerSystemSolution.linearized_weakForm` for `C²` solutions without `C³`
  regularity assumptions.
- **Auxiliary coercivity inequality and linear growth**:
  `auxTheta`, the general monotone-profile inequality `norm_le_add_inv_theta_of_monotoneOn`,
  the `μ`-elliptic coercivity estimates `auxTheta_mul_norm_le_inner_grad_sub` and
  `norm_le_add_inv_auxTheta_mul_inner_grad_sub`, repaired linear growth after subtracting the
  linear drift `⟪∇ F 0, Z⟫_ℝ` (`exists_linear_growth_sub_grad_zero`), and unshifted linear growth
  when `‖∇ F 0‖ < lam / (μ - 1)` (`exists_linear_growth_of_norm_grad_zero_lt`).

## Main declarations

* `Papers.arxiv_2101_00623.gradMat`, `Papers.arxiv_2101_00623.tensorVec`,
  `Papers.arxiv_2101_00623.hessianMatSq`,
  `Papers.arxiv_2101_00623.hessianMatSq_eq_zero_iff_exists_affineMap`,
  `Papers.arxiv_2101_00623.hessianMatSq_eq_zero_iff_exists_clm_add`: Euclidean matrix
  gradient, rank-one tensor product, squared Frobenius Hessian, and characterizations of affine
  maps.
* `Papers.arxiv_2101_00623.divMatField`, `Papers.arxiv_2101_00623.IsEulerSystemSolution`,
  `Papers.arxiv_2101_00623.isEulerSystemSolution_iff_weakForm`,
  `Papers.arxiv_2101_00623.IsEulerSystemSolution.integral_grad_sub_grad_zero_eq_zero`,
  `Papers.arxiv_2101_00623.IsEulerSystemSolution.linearized_weakForm`: strong, weak,
  shifted-weak, and linearized Euler–Lagrange equations.
* `Papers.arxiv_2101_00623.auxTheta`,
  `Papers.arxiv_2101_00623.norm_le_add_inv_theta_of_monotoneOn`,
  `Papers.arxiv_2101_00623.auxTheta_mul_norm_le_inner_grad_sub`,
  `Papers.arxiv_2101_00623.norm_le_add_inv_auxTheta_mul_inner_grad_sub`,
  `Papers.arxiv_2101_00623.exists_linear_growth_sub_grad_zero`,
  `Papers.arxiv_2101_00623.exists_linear_growth_of_norm_grad_zero_lt`: auxiliary coercivity
  profile, norm-control estimates, and linear-growth bounds.

## Source correspondence

Read against `arXiv:2101.00623v2` (`Liouville_linear_extended.tex`):

* Section 1, Eq. (1.1): `divMatField`, `IsEulerSystemSolution`,
  `isEulerSystemSolution_const`, `isEulerSystemSolution_affineMap`.
* Section 1, Eqs. (1.2)–(1.3) (, ) and linear growth (lines
  163–178): `exists_linear_growth_sub_grad_zero`, `exists_linear_growth_of_norm_grad_zero_lt`
  (with the drift counterexample and explicit model densities in
  `Papers.arxiv_2101_00623.MuEllipticModels`).
* Section 2, Eqs. (2.1), (2.2), (2.6) (, , ):
  `isEulerSystemSolution_iff_weakForm`, `IsEulerSystemSolution.linearized_weakForm`,
  `IsEulerSystemSolution.integral_grad_sub_grad_zero_eq_zero`, together with `tensorVec`,
  `gradMat_smul_fun`, and `hessianMatSq` for Eqs. (2.3)–(2.7).
* Section 2, Lemma 2.1 (, Eqs. (2.10)–(2.11)) and Remark 2.1:
  `auxTheta`, `norm_le_add_inv_theta_of_monotoneOn`, `auxTheta_mul_norm_le_inner_grad_sub`,
  `norm_le_add_inv_auxTheta_mul_inner_grad_sub`.

## Formalization Notes

* Section 1, lines 173–178 (`arXiv:2101.00623v2`): the introductory remark states that (1.2) and
  (1.3) imply raw lower linear growth `a |Z| - b ≤ F(Z)` with `a > 0`. Because (1.2) and (1.3) are
  invariant under adding a linear functional `Z ↦ L · Z`, raw lower linear growth can fail when a
  large linear drift is present (explicitly witnessed in
  `Papers.arxiv_2101_00623.MuEllipticModels` by `linearDriftCounterexampleDensity`). Subtracting
  the linear drift at the origin restores coercive linear growth for `Z ↦ F(Z) - ⟪∇ F 0, Z⟫_ℝ`
  (`exists_linear_growth_sub_grad_zero`), and raw lower linear growth holds whenever
  `‖∇ F 0‖ < lam / (μ - 1)` (`exists_linear_growth_of_norm_grad_zero_lt`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_00623

/-! ### 1. Euclidean Matrix Gradient, Tensor Product & Second-Order Frobenius Norm -/

/-- The Euclidean matrix gradient `∇u(x) ∈ ℝ^{n × N}` of a map
`u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)`, equipped with the Frobenius (`L²`)
inner product and norm on `EuclideanSpace ℝ (Fin n × Fin N)`. Its `(α, i)` entry is the directional
derivative `(∂_α u_i)(x)`. -/
def gradMat {n N : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n × Fin N) :=
  WithLp.toLp 2 fun p : Fin n × Fin N ↦ (fderiv ℝ u x (EuclideanSpace.single p.1 1)) p.2

/-- Definitional expansion of `gradMat`. -/
theorem gradMat_def {n N : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) :
    gradMat u x =
      WithLp.toLp 2 fun p : Fin n × Fin N ↦ (fderiv ℝ u x (EuclideanSpace.single p.1 1)) p.2 :=
  rfl

/-- Coordinate evaluation of `gradMat`. -/
@[simp, grind =]
theorem gradMat_apply {n N : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) (p : Fin n × Fin N) :
    gradMat u x p = (fderiv ℝ u x (EuclideanSpace.single p.1 1)) p.2 :=
  rfl

/-- The matrix gradient of a constant map vanishes identically. -/
@[simp]
theorem gradMat_const {n N : ℕ} (c : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    gradMat (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  refine PiLp.ext fun p ↦ ?_
  simp [gradMat_apply]

/-- Additivity of `gradMat` at a point where both maps are differentiable. -/
theorem gradMat_add {n N : ℕ} {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradMat (fun y ↦ u y + v y) x = gradMat u x + gradMat v x := by
  refine PiLp.ext fun p ↦ ?_
  simp only [gradMat_apply, PiLp.add_apply, fderiv_fun_add hu hv, add_apply]

/-- Subtractivity of `gradMat` at a point where both maps are differentiable. -/
theorem gradMat_sub {n N : ℕ} {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradMat (fun y ↦ u y - v y) x = gradMat u x - gradMat v x := by
  refine PiLp.ext fun p ↦ ?_
  have hsub : fderiv ℝ (fun y ↦ u y - v y) x = fderiv ℝ u x - fderiv ℝ v x :=
    (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  simp only [gradMat_apply, PiLp.sub_apply, hsub, sub_apply]

/-- Constant scalar multiplication commutes with `gradMat`. -/
theorem gradMat_smul_const {n N : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    gradMat (fun y ↦ c • u y) x = c • gradMat u x := by
  refine PiLp.ext fun p ↦ ?_
  have hsmul : fderiv ℝ (fun y ↦ c • u y) x = c • fderiv ℝ u x :=
    congrFun (fderiv_const_smul_field (f := u) c) x
  simp only [gradMat_apply, PiLp.smul_apply, hsmul, smul_apply]

/-- If `u` is `C²`, then its matrix gradient `gradMat u` is `C¹`. -/
theorem contDiff_gradMat {n N : ℕ} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (gradMat u) := by
  rw [contDiff_euclidean]
  intro p
  have hu' : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hdir : ContDiff ℝ 1 (fun x ↦ fderiv ℝ u x (EuclideanSpace.single p.1 1)) :=
    hu'.clm_apply contDiff_const
  exact (EuclideanSpace.proj p.2).contDiff.comp hdir

/-- The matrix gradient of an affine map is constant in `x`. -/
theorem gradMat_affineMap {n N : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))
    (x y : EuclideanSpace ℝ (Fin n)) :
    gradMat f x = gradMat f y := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) := f.linear.toContinuousLinearMap
  have hf_eq : ∀ z : EuclideanSpace ℝ (Fin n), f z = L z + f 0 := fun z ↦ by
    have h := f.map_vadd (0 : EuclideanSpace ℝ (Fin n)) z
    simpa [L, vadd_eq_add, add_comm] using h
  have hfd : ∀ z : EuclideanSpace ℝ (Fin n), fderiv ℝ f z = L := fun z ↦ by
    have h1 : HasFDerivAt (fun w ↦ L w + f 0) L z := L.hasFDerivAt.add_const (f 0)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall hf_eq)).fderiv
  refine PiLp.ext fun p ↦ ?_
  simp [gradMat_apply, hfd]

/-- The rank-one tensor product `ξ ⊗ v ∈ ℝ^{n × N}` of `ξ ∈ ℝ^n` and `v ∈ ℝ^N`, with `(α, i)`
component `ξ_α v_i`. -/
def tensorVec {n N : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin n × Fin N) :=
  WithLp.toLp 2 fun p : Fin n × Fin N ↦ ξ p.1 * v p.2

/-- Definitional expansion of `tensorVec`. -/
theorem tensorVec_def {n N : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin N)) :
    tensorVec ξ v = WithLp.toLp 2 fun p : Fin n × Fin N ↦ ξ p.1 * v p.2 :=
  rfl

/-- Coordinate evaluation of `tensorVec`. -/
@[simp, grind =]
theorem tensorVec_apply {n N : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin N))
    (p : Fin n × Fin N) :
    tensorVec ξ v p = ξ p.1 * v p.2 :=
  rfl

/-- The Frobenius norm of a rank-one tensor `ξ ⊗ v` factors as `‖ξ‖ * ‖v‖`. -/
@[simp]
theorem norm_tensorVec {n N : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin N)) :
    ‖tensorVec ξ v‖ = ‖ξ‖ * ‖v‖ := by
  have hsq : ‖tensorVec ξ v‖ ^ 2 = (‖ξ‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [tensorVec_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hnn : 0 ≤ ‖ξ‖ * ‖v‖ := mul_nonneg (norm_nonneg ξ) (norm_nonneg v)
  nlinarith [norm_nonneg (tensorVec ξ v)]

/-- Summing the squared Frobenius norms of `ξ ⊗ ∂_α u(x)` over `α` yields `‖ξ‖² ‖∇u(x)‖²`. -/
theorem sum_norm_sq_tensorVec_dir {n N : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ α : Fin n, ‖tensorVec ξ (fderiv ℝ u x (EuclideanSpace.single α 1))‖ ^ 2) =
      ‖ξ‖ ^ 2 * ‖gradMat u x‖ ^ 2 := by
  simp_rw [norm_tensorVec, mul_pow, ← Finset.mul_sum]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Product rule for the matrix gradient of a scalar-multiplied vector field `y ↦ φ y • u y`:
`∇(φ u) = φ ∇u + ∇φ ⊗ u`. -/
theorem gradMat_smul_fun {n N : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    gradMat (fun y ↦ φ y • u y) x = φ x • gradMat u x + tensorVec (∇ φ x) (u x) := by
  refine PiLp.ext fun p ↦ ?_
  simp only [gradMat_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tensorVec_apply]
  have hsmul : HasFDerivAt (fun y ↦ φ y • u y)
      (φ x • fderiv ℝ u x + (fderiv ℝ φ x).smulRight (u x)) x :=
    HasFDerivAt.smul hφ.hasFDerivAt hu.hasFDerivAt
  rw [hsmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hgrad : fderiv ℝ φ x (EuclideanSpace.single p.1 1) = ∇ φ x p.1 := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  rw [hgrad]

/-- The squared Frobenius second-order norm `|∇²u(x)|² = ∑_α |∇(∂_α u)(x)|²` of a map
`u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)`. -/
def hessianMatSq {n N : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ α : Fin n, ‖gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x‖ ^ 2

/-- Definitional expansion of `hessianMatSq`. -/
theorem hessianMatSq_def {n N : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatSq u x =
      ∑ α : Fin n, ‖gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x‖ ^ 2 :=
  rfl

/-- Pointwise nonnegativity of `hessianMatSq`. -/
theorem hessianMatSq_nonneg {n N : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hessianMatSq u x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma continuous_gradMat_of_contDiff {n N : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} (hv : ContDiff ℝ 1 v) :
    Continuous (gradMat v) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hc_pi :
      Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ fun p : Fin n × Fin N ↦ gradMat v y p) :=
    continuous_pi fun p ↦ (EuclideanSpace.proj p.2).continuous.comp
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp hc_pi.continuousAt

/-- For a `C²` map `u`, `hessianMatSq u` is continuous. -/
theorem continuous_hessianMatSq {n N : ℕ} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) : Continuous (hessianMatSq u) := by
  have hg : ∀ α : Fin n,
      Continuous (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1))) := fun α ↦ by
    have hu' : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
    exact continuous_gradMat_of_contDiff (hu'.clm_apply contDiff_const)
  unfold hessianMatSq
  fun_prop

private lemma basis_expand_euclidean {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    w = ∑ α : Fin n, w α • EuclideanSpace.single α (1 : ℝ) := by
  refine PiLp.ext fun β ↦ ?_
  have hsum : (WithLp.ofLp (∑ α : Fin n, w α • EuclideanSpace.single α (1 : ℝ))) β =
      ∑ α : Fin n, (WithLp.ofLp (w α • EuclideanSpace.single α (1 : ℝ))) β := by
    have hmap := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
      (fun α : Fin n ↦ w α • EuclideanSpace.single α (1 : ℝ)) Finset.univ
    exact (congrFun hmap β).trans (Finset.sum_apply _ _ _)
  change w.ofLp β = (WithLp.ofLp (∑ α : Fin n, w α • EuclideanSpace.single α (1 : ℝ))) β
  rw [hsum]
  simp

/-- A `C²` map `u : ℝ^n → ℝ^N` has identically vanishing `hessianMatSq` if and only if `u` is
equal to a continuous linear map plus a constant translation `x ↦ A x + a`. -/
theorem hessianMatSq_eq_zero_iff_exists_clm_add {n N : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u) :
    (∀ x, hessianMatSq u x = 0) ↔
      ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N),
        ∃ a : EuclideanSpace ℝ (Fin N), ∀ x, u x = A x + a := by
  constructor
  · intro hzero
    have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
    have hpart_const : ∀ α : Fin n, ∀ x : EuclideanSpace ℝ (Fin n),
        fderiv ℝ u x (EuclideanSpace.single α 1) =
          fderiv ℝ u 0 (EuclideanSpace.single α 1) := by
      intro α x
      let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
        fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)
      have hg_diff : Differentiable ℝ g :=
        (hu1.clm_apply contDiff_const).differentiable one_ne_zero
      have hg_fderiv : ∀ y, fderiv ℝ g y = 0 := by
        intro y
        have hy := hzero y
        rw [hessianMatSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hy
        have hgy : gradMat g y = 0 := by
          have hsq := hy α (Finset.mem_univ α)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        ext w
        rw [basis_expand_euclidean w, map_sum, zero_apply]
        have hsum_v : (∑ β : Fin n, fderiv ℝ g y (w β • EuclideanSpace.single β 1)) = 0 := by
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          rw [map_smul]
          have hvec : fderiv ℝ g y (EuclideanSpace.single β 1) = 0 := by
            refine PiLp.ext fun i ↦ ?_
            have hentry : (fderiv ℝ g y (EuclideanSpace.single β 1)) i = gradMat g y (β, i) := rfl
            rw [hentry, hgy, PiLp.zero_apply, PiLp.zero_apply]
          rw [hvec, smul_zero]
        rw [hsum_v]
      exact is_const_of_fderiv_eq_zero hg_diff hg_fderiv x 0
    have hfderiv_const : ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ u x = fderiv ℝ u 0 := by
      intro x
      ext w
      rw [basis_expand_euclidean w, map_sum, map_sum]
      simp_rw [map_smul, hpart_const _ x]
    let A := fderiv ℝ u 0
    let a := u 0
    refine ⟨A, a, fun x ↦ ?_⟩
    let r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := fun y ↦ u y - A y
    have hr_diff : Differentiable ℝ r :=
      (hu.differentiable (by norm_num)).sub A.differentiable
    have hr_fderiv : ∀ y, fderiv ℝ r y = 0 := fun y ↦ by
      have hsub : HasFDerivAt r (fderiv ℝ u y - A) y :=
        ((hu.differentiable (by norm_num) y).hasFDerivAt).sub A.hasFDerivAt
      rw [hsub.fderiv, hfderiv_const y, sub_self]
    have hconst : r x = r 0 := is_const_of_fderiv_eq_zero hr_diff hr_fderiv x 0
    simp only [r, map_zero, sub_zero] at hconst
    rw [sub_eq_iff_eq_add] at hconst
    simpa [a, add_comm] using hconst
  · rintro ⟨A, a, hA⟩ x
    have hfderiv : fderiv ℝ u = fun _ ↦ A := by
      ext y v
      have hu_eq : u = fun z ↦ A z + a := funext hA
      rw [hu_eq, (A.hasFDerivAt.add_const a).fderiv]
    rw [hessianMatSq_def]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hconst : (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) =
        fun _ ↦ A (EuclideanSpace.single α 1) := by
      ext y
      rw [hfderiv]
    rw [hconst, gradMat_const, norm_zero, sq]
    ring

/-- A `C²` map `u : ℝ^n → ℝ^N` has identically vanishing `hessianMatSq` if and only if `u` agrees
everywhere with an affine map `EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)`. -/
theorem hessianMatSq_eq_zero_iff_exists_affineMap {n N : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u) :
    (∀ x, hessianMatSq u x = 0) ↔
      ∃ f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N), ∀ x, u x = f x := by
  rw [hessianMatSq_eq_zero_iff_exists_clm_add hu]
  constructor
  · rintro ⟨A, a, hA⟩
    refine ⟨A.toLinearMap.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) a, fun x ↦ ?_⟩
    simpa using hA x
  · rintro ⟨f, hf⟩
    let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      f.linear.toContinuousLinearMap
    refine ⟨A, f 0, fun x ↦ ?_⟩
    rw [hf x]
    have h := f.map_vadd (0 : EuclideanSpace ℝ (Fin n)) x
    simpa [A, vadd_eq_add, add_comm] using h

/-! ### 2. Euler–Lagrange System & Weak / Linearized Formulations -/

/-- Row-wise divergence `div S(x) ∈ ℝ^N` of a matrix field
`S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin N)`, with `i`-th component
`∑_α ∂_α S_{α, i}(x)`. -/
def divMatField {n N : ℕ}
    (S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    ∑ α : Fin n, fderiv ℝ (fun y ↦ S y (α, i)) x (EuclideanSpace.single α 1)

/-- Definitional expansion of `divMatField`. -/
theorem divMatField_def {n N : ℕ}
    (S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin N))
    (x : EuclideanSpace ℝ (Fin n)) :
    divMatField S x =
      WithLp.toLp 2 fun i : Fin N ↦
        ∑ α : Fin n, fderiv ℝ (fun y ↦ S y (α, i)) x (EuclideanSpace.single α 1) :=
  rfl

/-- Coordinate evaluation of `divMatField`. -/
@[simp, grind =]
theorem divMatField_apply {n N : ℕ}
    (S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin N))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    divMatField S x i =
      ∑ α : Fin n, fderiv ℝ (fun y ↦ S y (α, i)) x (EuclideanSpace.single α 1) :=
  rfl

/-- Strong global Euler–Lagrange system `div [∇F(∇u)] = 0` on `ℝ²` for an energy density
`F : ℝ^{2 × N} → ℝ` and map `u : ℝ² → ℝ^N`. -/
def IsEulerSystemSolution {N : ℕ} (F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 2), divMatField (fun y ↦ ∇ F (gradMat u y)) x = 0

/-- Definitional expansion of `IsEulerSystemSolution`. -/
theorem isEulerSystemSolution_def {N : ℕ} (F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    IsEulerSystemSolution F u =
      ∀ x : EuclideanSpace ℝ (Fin 2), divMatField (fun y ↦ ∇ F (gradMat u y)) x = 0 :=
  rfl

/-- Simp characterization of `IsEulerSystemSolution`. -/
@[simp, grind =]
theorem isEulerSystemSolution_iff {N : ℕ} {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} :
    IsEulerSystemSolution F u ↔
      ∀ x : EuclideanSpace ℝ (Fin 2), divMatField (fun y ↦ ∇ F (gradMat u y)) x = 0 :=
  Iff.rfl

/-- Every constant map `u(x) = c` solves the Euler–Lagrange system for any density `F`. -/
theorem isEulerSystemSolution_const {N : ℕ} (F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ)
    (c : EuclideanSpace ℝ (Fin N)) :
    IsEulerSystemSolution F (fun _ ↦ c) := by
  intro x
  refine PiLp.ext fun i ↦ ?_
  simp [divMatField_apply, gradMat_const]

/-- Every affine map `f : ℝ² →ᵃ[ℝ] ℝ^N` solves the Euler–Lagrange system for any density `F`. -/
theorem isEulerSystemSolution_affineMap {N : ℕ} (F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)) :
    IsEulerSystemSolution F f := by
  intro x
  refine PiLp.ext fun i ↦ ?_
  rw [divMatField_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hconst : (fun y ↦ ∇ F (gradMat f y) (α, i)) = fun _ ↦ ∇ F (gradMat f 0) (α, i) := by
    ext y
    rw [gradMat_affineMap f y 0]
  rw [hconst, fderiv_const_apply, zero_apply]

private lemma integral_inner_divMatField_eq_neg {N : ℕ}
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin N)}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hS : ContDiff ℝ 1 S) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪S x, gradMat φ x⟫_ℝ = -∫ x, ⟪divMatField S x, φ x⟫_ℝ := by
  have hφ_coord : ∀ i : Fin N, ContDiff ℝ 1 (fun x ↦ φ x i) :=
    contDiff_euclidean.mp hφ
  have hS_coord : ∀ p : Fin 2 × Fin N, ContDiff ℝ 1 (fun x ↦ S x p) :=
    contDiff_euclidean.mp hS
  have hφc_coord : ∀ i : Fin N, HasCompactSupport (fun x ↦ φ x i) := fun i ↦
    hφc.mono fun x hx ↦ by
      simp only [Function.mem_support] at hx ⊢
      intro h0
      exact hx (by rw [h0, PiLp.zero_apply])
  have hgrad_coord_cont : ∀ p : Fin 2 × Fin N, Continuous (fun x ↦ gradMat φ x p) := fun p ↦ by
    have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    exact (EuclideanSpace.proj p.2).continuous.comp (hd.clm_apply continuous_const)
  have hgrad_coord_supp : ∀ p : Fin 2 × Fin N,
      HasCompactSupport (fun x ↦ gradMat φ x p) := fun p ↦
    (hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single p.1 1)).mono fun x hx ↦ by
      simp only [Function.mem_support] at hx ⊢
      intro h0
      exact hx (by rw [gradMat_apply, h0, PiLp.zero_apply])
  have hterm_ibp : ∀ (α : Fin 2) (i : Fin N),
      ∫ x, S x (α, i) * gradMat φ x (α, i) =
        -∫ x, fderiv ℝ (fun y ↦ S y (α, i)) x (EuclideanSpace.single α 1) * φ x i := by
    intro α i
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ S y (α, i)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y i
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single α 1
    have hf : ContDiff ℝ 1 f := hS_coord (α, i)
    have hg : ContDiff ℝ 1 g := hφ_coord i
    have hgc : HasCompactSupport g := hφc_coord i
    have hgrad_eq : ∀ x, gradMat φ x (α, i) = fderiv ℝ g x v := fun x ↦ by
      have hproj : HasFDerivAt (⇑(EuclideanSpace.proj i) ∘ φ)
          ((EuclideanSpace.proj i).comp (fderiv ℝ φ x)) x :=
        (EuclideanSpace.proj i).hasFDerivAt.comp x ((hφ.differentiable one_ne_zero x).hasFDerivAt)
      change _ = fderiv ℝ (⇑(EuclideanSpace.proj i) ∘ φ) x v
      rw [hproj.fderiv]
      rfl
    simp_rw [hgrad_eq]
    have hf'g : Integrable (fun x ↦ fderiv ℝ f x v * g x) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hgc.mul_left
      exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg.continuous
    have hfg' : Integrable (fun x ↦ f x * fderiv ℝ g x v) := by
      refine Continuous.integrable_of_hasCompactSupport ?_
        (hgc.fderiv_apply (𝕜 := ℝ) v).mul_left
      exact hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hfg : Integrable (fun x ↦ f x * g x) :=
      (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
      (fun x _ ↦ hf.differentiable one_ne_zero x)
      (fun x _ ↦ hg.differentiable one_ne_zero x)
  have hlhs_int : ∀ p : Fin 2 × Fin N,
      Integrable (fun x ↦ S x p * gradMat φ x p) := fun p ↦
    ((hS_coord p).continuous.mul (hgrad_coord_cont p)).integrable_of_hasCompactSupport
      (hgrad_coord_supp p).mul_left
  have hrhs_int : ∀ (i : Fin N) (α : Fin 2),
      Integrable (fun x ↦
        fderiv ℝ (fun y ↦ S y (α, i)) x (EuclideanSpace.single α 1) * φ x i) := fun i α ↦
    ((((hS_coord (α, i)).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hφ_coord i).continuous).integrable_of_hasCompactSupport (hφc_coord i).mul_left
  have hlhs : ∫ x, ⟪S x, gradMat φ x⟫_ℝ =
      ∑ i : Fin N, ∑ α : Fin 2, ∫ x, S x (α, i) * gradMat φ x (α, i) := by
    have hinner : ∀ x, ⟪S x, gradMat φ x⟫_ℝ =
        ∑ p : Fin 2 × Fin N, S x p * gradMat φ x p := fun x ↦ by
      simp [PiLp.inner_apply, mul_comm]
    simp_rw [hinner]
    rw [integral_finsetSum _ fun p _ ↦ hlhs_int p, Fintype.sum_prod_type_right]
  have hrhs : ∫ x, ⟪divMatField S x, φ x⟫_ℝ =
      ∑ i : Fin N, ∑ α : Fin 2,
        ∫ x, fderiv ℝ (fun y ↦ S y (α, i)) x (EuclideanSpace.single α 1) * φ x i := by
    have hinner : ∀ x, ⟪divMatField S x, φ x⟫_ℝ =
        ∑ i : Fin N, ∑ α : Fin 2,
          fderiv ℝ (fun y ↦ S y (α, i)) x (EuclideanSpace.single α 1) * φ x i := fun x ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, divMatField_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    simp_rw [hinner]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact integral_finsetSum _ fun α _ ↦ hrhs_int i α
    · intro i _
      exact integrable_finsetSum _ fun α _ ↦ hrhs_int i α
  rw [hlhs, hrhs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ hterm_ibp α i

/-- Equivalence between strong solutions of `div [∇F(∇u)] = 0` and the compactly supported `C¹`
weak formulation `∫ ⟪∇F(∇u), ∇φ⟫ = 0` for `C²` energy densities `F` and `C²` maps `u`. -/
theorem isEulerSystemSolution_iff_weakForm {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u) :
    IsEulerSystemSolution F u ↔
      ∀ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N),
        ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, ⟪∇ F (gradMat u x), gradMat φ x⟫_ℝ = 0 := by
  let S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin N) :=
    fun y ↦ ∇ F (gradMat u y)
  have hS : ContDiff ℝ 1 S :=
    (hF.gradient_right (m := 1) (by norm_num)).comp (contDiff_gradMat hu)
  constructor
  · intro hsol φ hφ hφc
    rw [integral_inner_divMatField_eq_neg hS hφ hφc]
    have hzero : ∀ x, divMatField S x = 0 := hsol
    simp [hzero]
  · intro hweak x₀
    refine PiLp.ext fun i ↦ ?_
    rw [PiLp.zero_apply]
    let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ divMatField S x i
    have hd_cont : Continuous d := by
      unfold d divMatField
      have hS_coord : ∀ α : Fin 2,
          Continuous (fun x ↦ fderiv ℝ (fun y ↦ S y (α, i)) x (EuclideanSpace.single α 1)) :=
        fun α ↦ (((contDiff_euclidean.mp hS (α, i)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
      fun_prop
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hnhds : {x | d x < 0} ∈ 𝓝 x₀ := (isOpen_lt hd_cont continuous_const).mem_nhds hneg
      obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let χ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
      let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) :=
        fun x ↦ χ x • EuclideanSpace.single i (1 : ℝ)
      have hφ : ContDiff ℝ 1 φ := (χ.contDiff (n := 1)).smul contDiff_const
      have hφc : HasCompactSupport φ :=
        χ.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [φ, h0])
      have hibp := integral_inner_divMatField_eq_neg hS hφ hφc
      rw [hweak φ hφ hφc] at hibp
      have hinner : ∀ x, ⟪divMatField S x, φ x⟫_ℝ = χ x * (-d x) * (-1) := fun x ↦ by
        simp only [φ, inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul, d]
        ring
      have hint_zero : ∫ x, χ x * (-d x) = 0 := by
        have h1 : ∫ x, ⟪divMatField S x, φ x⟫_ℝ = 0 := by linarith
        have h2 : (fun x ↦ ⟪divMatField S x, φ x⟫_ℝ) = fun x ↦ -(χ x * (-d x)) := by
          ext x; rw [hinner x]; ring
        rw [h2, integral_neg] at h1
        linarith
      let fpos : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * (-d x)
      have hfpos_cont : Continuous fpos := χ.continuous.mul hd_cont.neg
      have hfpos_supp : HasCompactSupport fpos :=
        χ.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [fpos, h0])
      have hfpos_nn : 0 ≤ fpos := fun x ↦ by
        by_cases hx : x ∈ Function.support χ
        · rw [χ.support_eq] at hx
          have hdx : d x < 0 := hball hx
          exact mul_nonneg χ.nonneg (by linarith)
        · rw [Function.notMem_support] at hx
          simp [fpos, hx]
      have hfpos_ne : fpos x₀ ≠ 0 := by
        have hχ1 : χ x₀ = 1 :=
          χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le)
        dsimp [fpos]
        rw [hχ1, one_mul]
        linarith
      have hpos_int : 0 < ∫ x, fpos x :=
        hfpos_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfpos_supp hfpos_nn hfpos_ne
      linarith
    · have hnhds : {x | 0 < d x} ∈ 𝓝 x₀ := (isOpen_lt continuous_const hd_cont).mem_nhds hpos
      obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let χ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
      let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) :=
        fun x ↦ χ x • EuclideanSpace.single i (1 : ℝ)
      have hφ : ContDiff ℝ 1 φ := (χ.contDiff (n := 1)).smul contDiff_const
      have hφc : HasCompactSupport φ :=
        χ.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [φ, h0])
      have hibp := integral_inner_divMatField_eq_neg hS hφ hφc
      rw [hweak φ hφ hφc] at hibp
      have hinner : ∀ x, ⟪divMatField S x, φ x⟫_ℝ = χ x * d x := fun x ↦ by
        simp only [φ, inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul, d]
      have hint_zero : ∫ x, χ x * d x = 0 := by
        have h1 : ∫ x, ⟪divMatField S x, φ x⟫_ℝ = 0 := by linarith
        simpa only [hinner] using h1
      let fpos : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * d x
      have hfpos_cont : Continuous fpos := χ.continuous.mul hd_cont
      have hfpos_supp : HasCompactSupport fpos :=
        χ.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [fpos, h0])
      have hfpos_nn : 0 ≤ fpos := fun x ↦ by
        by_cases hx : x ∈ Function.support χ
        · rw [χ.support_eq] at hx
          have hdx : 0 < d x := hball hx
          exact mul_nonneg χ.nonneg hdx.le
        · rw [Function.notMem_support] at hx
          simp [fpos, hx]
      have hfpos_ne : fpos x₀ ≠ 0 := by
        have hχ1 : χ x₀ = 1 :=
          χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le)
        dsimp [fpos]
        rw [hχ1, one_mul]
        linarith
      have hpos_int : 0 < ∫ x, fpos x :=
        hfpos_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfpos_supp hfpos_nn hfpos_ne
      linarith

/-- Shifted weak Euler–Lagrange identity: subtracting the constant drift `∇F(0)` preserves
orthogonality against every compactly supported `C¹` test map `φ`. -/
theorem IsEulerSystemSolution.integral_grad_sub_grad_zero_eq_zero {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    {u φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪∇ F (gradMat u x) - ∇ F 0, gradMat φ x⟫_ℝ = 0 := by
  have h1 : ∫ x, ⟪∇ F (gradMat u x), gradMat φ x⟫_ℝ = 0 :=
    (isEulerSystemSolution_iff_weakForm hF hu).mp hsol φ hφ hφc
  have hconst_sol : IsEulerSystemSolution F (fun _ ↦ (0 : EuclideanSpace ℝ (Fin N))) :=
    isEulerSystemSolution_const F 0
  have h2 : ∫ x, ⟪∇ F 0, gradMat φ x⟫_ℝ = 0 := by
    simpa only [gradMat_const] using
      (isEulerSystemSolution_iff_weakForm hF contDiff_const).mp hconst_sol φ hφ hφc
  have hS : ContDiff ℝ 1 (fun x ↦ ∇ F (gradMat u x)) :=
    (hF.gradient_right (m := 1) (by norm_num)).comp (contDiff_gradMat hu)
  have hgrad_cont : Continuous (gradMat φ) := continuous_gradMat_of_contDiff hφ
  have hgrad_supp : HasCompactSupport (gradMat φ) := by
    refine hφc.fderiv (𝕜 := ℝ) |>.mono fun x hx h0 ↦ hx ?_
    refine PiLp.ext fun p ↦ ?_
    simp [gradMat_apply, h0]
  have hint1 : Integrable (fun x ↦ ⟪∇ F (gradMat u x), gradMat φ x⟫_ℝ) :=
    (hS.continuous.inner hgrad_cont).integrable_of_hasCompactSupport
      (hgrad_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint2 : Integrable (fun x ↦ ⟪∇ F 0, gradMat φ x⟫_ℝ) :=
    (continuous_const.inner hgrad_cont).integrable_of_hasCompactSupport
      (hgrad_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hsub : (fun x ↦ ⟪∇ F (gradMat u x) - ∇ F 0, gradMat φ x⟫_ℝ) =
      fun x ↦ ⟪∇ F (gradMat u x), gradMat φ x⟫_ℝ - ⟪∇ F 0, gradMat φ x⟫_ℝ := by
    ext x
    exact inner_sub_left _ _ _
  rw [hsub, integral_sub hint1 hint2, h1, h2, sub_zero]

private lemma fderiv_gradMat_eq_gradMat_fderiv {n N : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) (α : Fin n) :
    fderiv ℝ (gradMat u) x (EuclideanSpace.single α 1) =
      gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x := by
  have hu' : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  refine PiLp.ext fun p ↦ ?_
  have hproj : HasFDerivAt (⇑(EuclideanSpace.proj p) ∘ gradMat u)
      ((EuclideanSpace.proj p : EuclideanSpace ℝ (Fin n × Fin N) →L[ℝ] ℝ).comp
        (fderiv ℝ (gradMat u) x)) x :=
    (EuclideanSpace.proj p).hasFDerivAt.comp x
      (((contDiff_gradMat hu).differentiable one_ne_zero x).hasFDerivAt)
  have hlhs : (fderiv ℝ (gradMat u) x (EuclideanSpace.single α 1)) p =
      fderiv ℝ (fun y ↦ gradMat u y p) x (EuclideanSpace.single α 1) := by
    change _ = fderiv ℝ (⇑(EuclideanSpace.proj p) ∘ gradMat u) x (EuclideanSpace.single α 1)
    rw [hproj.fderiv]; rfl
  rw [hlhs]
  have hdir1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single p.1 1)) x :=
    (hu'.differentiable one_ne_zero x).clm_apply (differentiableAt_const _)
  have hf1 : fderiv ℝ (fun y ↦ gradMat u y p) x (EuclideanSpace.single α 1) =
      (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single p.1 1)) x
        (EuclideanSpace.single α 1)) p.2 := by
    have hcomp := (EuclideanSpace.proj p.2).hasFDerivAt.comp x hdir1.hasFDerivAt
    change fderiv ℝ (⇑(EuclideanSpace.proj p.2) ∘
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single p.1 1)) x (EuclideanSpace.single α 1) = _
    rw [hcomp.fderiv]
    rfl
  rw [hf1, gradMat_apply]
  have hsnd : ∀ (v w : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := fun v w ↦ by
    rw [fderiv_clm_apply (hu'.differentiable one_ne_zero x) (differentiableAt_const v)]
    simp
  rw [hsnd, hsnd]
  have hsymm := (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) |>.eq
    (EuclideanSpace.single α 1) (EuclideanSpace.single p.1 1)
  exact congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v p.2) hsymm

/-- Differentiated (linearized) weak Euler–Lagrange identity for a `C²` solution `u` and `C²`
energy density `F`, tested against any compactly supported `C¹` map `φ`:
`∫ D²F(∇u)(∂_α ∇u, ∇φ) = 0`. Derived directly by finite-difference quotients without `C³`
assumptions. -/
theorem IsEulerSystemSolution.linearized_weakForm {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    {u φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (α : Fin 2) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ (fderiv ℝ F) (gradMat u x)
      (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x) (gradMat φ x) = 0 := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single α 1
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin N) :=
    fun x ↦ ∇ F (gradMat u x)
  have hG_cd : ContDiff ℝ 1 G :=
    (hF.gradient_right (m := 1) (by norm_num)).comp (contDiff_gradMat hu)
  have hG_diff : Differentiable ℝ G := hG_cd.differentiable one_ne_zero
  have hgradφ_cont : Continuous (gradMat φ) := continuous_gradMat_of_contDiff hφ
  have hgradφ_supp : HasCompactSupport (gradMat φ) := by
    refine hφc.fderiv (𝕜 := ℝ) |>.mono fun x hx h0 ↦ hx ?_
    refine PiLp.ext fun p ↦ ?_
    simp [gradMat_apply, h0]
  have hdiff_zero : ∀ h : ℝ, h ≠ 0 →
      ∫ x, ⟪h⁻¹ • (G (x + h • e) - G x), gradMat φ x⟫_ℝ = 0 := by
    intro h hh
    let φh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ h⁻¹ • (φ (x - h • e) - φ x)
    have hshift_cd : ContDiff ℝ 1 (fun x ↦ φ (x - h • e)) :=
      hφ.comp (contDiff_id.sub contDiff_const)
    have hφh_cd : ContDiff ℝ 1 φh := (hshift_cd.sub hφ).const_smul h⁻¹
    obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    have hφh_supp : HasCompactSupport φh := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R 0 + |h| * ‖e‖)) ?_
      intro x hx
      rw [Function.mem_support] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hx1 : x ∉ tsupport φ := by
        intro hm
        have hle := hR hm
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        have : R ≤ max R 0 + |h| * ‖e‖ :=
          (le_max_left R 0).trans (le_add_of_nonneg_right (by positivity))
        linarith
      have hx2 : x - h • e ∉ tsupport φ := by
        intro hm
        have hle := hR hm
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        have htri : ‖x‖ ≤ ‖x - h • e‖ + ‖h • e‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - h • e) (h • e)
        rw [norm_smul, Real.norm_eq_abs] at htri
        have : ‖x - h • e‖ ≤ max R 0 := hle.trans (le_max_left R 0)
        linarith
      have z1 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx1
      have z2 : φ (x - h • e) = 0 := image_eq_zero_of_notMem_tsupport hx2
      exact hx (by simp [φh, z1, z2])
    have hweak_h := (isEulerSystemSolution_iff_weakForm hF hu).mp hsol φh hφh_cd hφh_supp
    have hgrad_shift : ∀ x, gradMat (fun y ↦ φ (y - h • e)) x = gradMat φ (x - h • e) := by
      intro x
      refine PiLp.ext fun p ↦ ?_
      have hd : HasFDerivAt (φ ∘ fun y ↦ y - h • e) (fderiv ℝ φ (x - h • e)) x := by
        simpa using ((hφ.differentiable one_ne_zero (x - h • e)).hasFDerivAt).comp x
          ((hasFDerivAt_id x).sub_const (h • e))
      change (fderiv ℝ (φ ∘ fun y ↦ y - h • e) x (EuclideanSpace.single p.1 1)) p.2 = _
      rw [hd.fderiv]
      rfl
    have hgrad_φh : ∀ x, gradMat φh x = h⁻¹ • (gradMat φ (x - h • e) - gradMat φ x) := fun x ↦ by
      dsimp [φh]
      rw [gradMat_smul_const, gradMat_sub (hshift_cd.differentiable one_ne_zero x)
        (hφ.differentiable one_ne_zero x), hgrad_shift]
    have hint_shift : Integrable (fun x ↦ ⟪G x, gradMat φ (x - h • e)⟫_ℝ) := by
      have hc : HasCompactSupport (gradMat φ ∘ fun x ↦ x - h • e) :=
        hgradφ_supp.comp_homeomorph (Homeomorph.subRight (h • e))
      exact (hG_cd.continuous.inner (hgradφ_cont.comp (continuous_id.sub continuous_const)))
        |>.integrable_of_hasCompactSupport (hc.mono fun x hx h0 ↦ by
          simp only [Function.mem_support, Function.comp_apply] at hx h0
          exact hx (by simp [h0]))
    have hint_orig : Integrable (fun x ↦ ⟪G x, gradMat φ x⟫_ℝ) :=
      (hG_cd.continuous.inner hgradφ_cont).integrable_of_hasCompactSupport
        (hgradφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hrewrite : (fun x ↦ ⟪G x, gradMat φh x⟫_ℝ) =
        fun x ↦ h⁻¹ * (⟪G x, gradMat φ (x - h • e)⟫_ℝ - ⟪G x, gradMat φ x⟫_ℝ) := by
      ext x
      rw [hgrad_φh, inner_smul_right, inner_sub_right]
    rw [hrewrite, integral_const_mul, integral_sub hint_shift hint_orig] at hweak_h
    have hchange : ∫ x, ⟪G x, gradMat φ (x - h • e)⟫_ℝ = ∫ x, ⟪G (x + h • e), gradMat φ x⟫_ℝ := by
      have h1 := integral_add_right_eq_self
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        (fun y ↦ ⟪G y, gradMat φ (y - h • e)⟫_ℝ) (h • e)
      simpa only [add_sub_cancel_right] using h1.symm
    rw [hchange] at hweak_h
    have hint_plus : Integrable (fun x ↦ ⟪G (x + h • e), gradMat φ x⟫_ℝ) :=
      ((hG_cd.continuous.comp (continuous_id.add continuous_const)).inner hgradφ_cont)
        |>.integrable_of_hasCompactSupport (hgradφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hlhs_eq : ∫ x, ⟪h⁻¹ • (G (x + h • e) - G x), gradMat φ x⟫_ℝ =
        h⁻¹ * ((∫ x, ⟪G (x + h • e), gradMat φ x⟫_ℝ) - ∫ x, ⟪G x, gradMat φ x⟫_ℝ) := by
      have hpt : (fun x ↦ ⟪h⁻¹ • (G (x + h • e) - G x), gradMat φ x⟫_ℝ) =
          fun x ↦ h⁻¹ * (⟪G (x + h • e), gradMat φ x⟫_ℝ - ⟪G x, gradMat φ x⟫_ℝ) := by
        ext x
        rw [inner_smul_left, inner_sub_left, conj_trivial]
      have hint_sub : ∫ x, (⟪G (x + h • e), gradMat φ x⟫_ℝ - ⟪G x, gradMat φ x⟫_ℝ) =
          (∫ x, ⟪G (x + h • e), gradMat φ x⟫_ℝ) - ∫ x, ⟪G x, gradMat φ x⟫_ℝ :=
        integral_sub hint_plus hint_orig
      have hmul : ∫ x, h⁻¹ * (⟪G (x + h • e), gradMat φ x⟫_ℝ - ⟪G x, gradMat φ x⟫_ℝ) =
          h⁻¹ * ∫ x, (⟪G (x + h • e), gradMat φ x⟫_ℝ - ⟪G x, gradMat φ x⟫_ℝ) :=
        integral_const_mul _ _
      rw [hpt, hmul, hint_sub]
    rw [hlhs_eq]
    exact hweak_h
  let target : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    fderiv ℝ (fderiv ℝ F) (gradMat u x)
      (gradMat (fun y ↦ fderiv ℝ u y e) x) (gradMat φ x)
  have htarget_eq : ∀ x, target x = ⟪fderiv ℝ G x e, gradMat φ x⟫_ℝ := by
    intro x
    have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
    have hgrad_u_diff : DifferentiableAt ℝ (gradMat u) x :=
      (contDiff_gradMat hu).differentiable one_ne_zero x
    have hG_def : G = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2 × Fin N))).symm ∘
        fderiv ℝ F ∘ gradMat u := rfl
    have hcomp1 : HasFDerivAt (fderiv ℝ F ∘ gradMat u)
        ((fderiv ℝ (fderiv ℝ F) (gradMat u x)).comp (fderiv ℝ (gradMat u) x)) x :=
      ((hF1.differentiable one_ne_zero (gradMat u x)).hasFDerivAt).comp x hgrad_u_diff.hasFDerivAt
    have hcomp2 : HasFDerivAt G
        ((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin 2 × Fin N))).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fderiv ℝ F) (gradMat u x)).comp (fderiv ℝ (gradMat u) x))) x := by
      rw [hG_def]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2 × Fin N))).symm
        |>.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp x hcomp1
    rw [hcomp2.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    change target x =
      ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2 × Fin N))).symm
        (fderiv ℝ (fderiv ℝ F) (gradMat u x) (fderiv ℝ (gradMat u) x e)), gradMat φ x⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply, fderiv_gradMat_eq_gradMat_fderiv hu x α]
  obtain ⟨R₀, hR₀⟩ := hgradφ_supp.isCompact.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin 2))
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R₀ 0 + 1)
  obtain ⟨C, hC⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R₀ 0 + 1)
    |>.exists_bound_of_continuousOn (hG_cd.continuous_fderiv one_ne_zero).continuousOn
  have hC_nn : 0 ≤ C := by
    have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := by
      rw [Metric.mem_closedBall, dist_self]
      have : 0 ≤ max R₀ 0 := le_max_right R₀ 0
      linarith
    exact (norm_nonneg _).trans (hC 0 h0K)
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ C * ‖e‖ * ‖gradMat φ x‖
  have hbound_int : Integrable bound := by
    refine Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul hgradφ_cont.norm) ?_
    exact hgradφ_supp.mono fun x hx h0 ↦ hx (by simp [bound, h0])
  let Fh : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun h x ↦ ⟪h⁻¹ • (G (x + h • e) - G x), gradMat φ x⟫_ℝ
  have hmeas : ∀ᶠ h : ℝ in 𝓝[≠] 0, AEStronglyMeasurable (Fh h) volume := by
    refine Eventually.of_forall fun h ↦ ?_
    have hc : Continuous (Fh h) := by
      have h1 : Continuous (fun x ↦ h⁻¹ • (G (x + h • e) - G x)) :=
        ((hG_cd.continuous.comp (continuous_id.add continuous_const)).sub
          hG_cd.continuous).const_smul h⁻¹
      exact h1.inner hgradφ_cont
    exact hc.aestronglyMeasurable
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    exact EuclideanSpace.orthonormal_single.norm_eq_one α
  have hdom : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ x, ‖Fh h x‖ ≤ bound x := by
    have hball1 : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)
    filter_upwards [hball1, self_mem_nhdsWithin] with h hh_ball hh_ne
    refine Eventually.of_forall fun x ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh_ball
    by_cases hx : x ∈ tsupport (gradMat φ)
    · have hxR : ‖x‖ ≤ max R₀ 0 := by
        have h1 := hR₀ hx
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact h1.trans (le_max_left R₀ 0)
      have hseg_sub : segment ℝ x (x + h • e) ⊆ K := by
        intro z hz
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hznorm : ‖a • x + b • (x + h • e)‖ ≤ ‖x‖ + |h| * ‖e‖ := by
          have hcomb : a • x + b • (x + h • e) = x + (b * h) • e := by
            rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, smul_smul]
          rw [hcomb]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb]
          have hb1 : b ≤ 1 := by linarith
          gcongr
          exact mul_le_of_le_one_left (abs_nonneg h) hb1
        rw [he_norm, mul_one] at hznorm
        linarith
      have hmvt : ‖G (x + h • e) - G x‖ ≤ C * ‖(x + h • e) - x‖ :=
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R₀ 0 + 1))
          |>.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hG_diff z) hC
          (hseg_sub (left_mem_segment ℝ _ _)) (hseg_sub (right_mem_segment ℝ _ _))
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hmvt
      have hquot : ‖h⁻¹ • (G (x + h • e) - G x)‖ ≤ C * ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        have habs_pos : 0 < |h| := abs_pos.mpr hh_ne
        calc
          |h|⁻¹ * ‖G (x + h • e) - G x‖ ≤ |h|⁻¹ * (C * (|h| * ‖e‖)) :=
            mul_le_mul_of_nonneg_left hmvt (inv_pos.mpr habs_pos).le
          _ = C * ‖e‖ := by field_simp [habs_pos.ne']
      change |Fh h x| ≤ bound x
      dsimp [Fh, bound]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hquot (norm_nonneg _))
    · have hz : gradMat φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [Fh, bound, hz]
  have hlim : ∀ᵐ x, Tendsto (fun h ↦ Fh h x) (𝓝[≠] 0) (𝓝 (target x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [htarget_eq x]
    have hline : HasDerivAt (fun h : ℝ ↦ G (x + h • e)) (fderiv ℝ G x e) 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ x + h • e) e 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
      have hg0 : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using (hG_diff x).hasFDerivAt
      exact hg0.comp_hasDerivAt 0 h1
    have hslope := hasDerivAt_iff_tendsto_slope.mp hline
    have hslope_eq : slope (fun h : ℝ ↦ G (x + h • e)) 0 =
        fun h : ℝ ↦ h⁻¹ • (G (x + h • e) - G x) := by
      ext h
      simp [slope, sub_zero]
    rw [hslope_eq] at hslope
    exact Filter.Tendsto.inner hslope tendsto_const_nhds
  have htend := tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hlim
  have hev_zero : (fun h ↦ ∫ x, Fh h x) =ᶠ[𝓝[≠] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    exact hdiff_zero h hh
  have htend0 : Tendsto (fun h ↦ ∫ x, Fh h x) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' hev_zero.symm
  exact tendsto_nhds_unique htend htend0

/-! ### 3. Auxiliary Coercivity Lemma & Monotone Profile Inequality -/

/-- Auxiliary coercivity profile `θ_{λ, μ}(r) = (λ / (μ - 1)) * (1 - (1 + r)^{1 - μ})`. -/
def auxTheta (lam μ r : ℝ) : ℝ :=
  (lam / (μ - 1)) * (1 - (1 + r) ^ (1 - μ))

/-- Definitional expansion of `auxTheta`. -/
theorem auxTheta_def (lam μ r : ℝ) :
    auxTheta lam μ r = (lam / (μ - 1)) * (1 - (1 + r) ^ (1 - μ)) :=
  rfl

/-- At `r = 0`, `auxTheta lam μ 0 = 0`. -/
@[simp]
theorem auxTheta_zero (lam μ : ℝ) : auxTheta lam μ 0 = 0 := by
  simp [auxTheta_def]

/-- Strict positivity of `auxTheta lam μ r` for `0 < lam`, `1 < μ`, and `0 < r`. -/
theorem auxTheta_pos {lam μ r : ℝ} (hlam : 0 < lam) (hμ : 1 < μ) (hr : 0 < r) :
    0 < auxTheta lam μ r := by
  rw [auxTheta_def]
  have h1r : 1 < 1 + r := by linarith
  have hexp : 1 - μ < 0 := by linarith
  have hpow : (1 + r) ^ (1 - μ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1r hexp
  exact mul_pos (div_pos hlam (sub_pos.mpr hμ)) (sub_pos.mpr hpow)

/-- Monotonicity of `r ↦ auxTheta lam μ r` on `[0, ∞)` for `0 ≤ lam` and `1 < μ`. -/
theorem monotoneOn_auxTheta {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 1 < μ) :
    MonotoneOn (auxTheta lam μ) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr
  rw [mem_Ici] at hr₁ hr₂
  rw [auxTheta_def, auxTheta_def]
  have hcoeff : 0 ≤ lam / (μ - 1) := div_nonneg hlam (sub_pos.mpr hμ).le
  have hpow : (1 + r₂) ^ (1 - μ) ≤ (1 + r₁) ^ (1 - μ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hcoeff

/-- Nonnegativity of `auxTheta lam μ r` on `r ≥ 0` for `0 ≤ lam` and `1 < μ`. -/
theorem auxTheta_nonneg {lam μ r : ℝ} (hlam : 0 ≤ lam) (hμ : 1 < μ) (hr : 0 ≤ r) :
    0 ≤ auxTheta lam μ r := by
  simpa only [auxTheta_zero] using monotoneOn_auxTheta hlam hμ (le_refl 0) hr hr

/-- General coercivity inequality for a nonnegative increasing profile `θ` on `[0, ∞)`: if
`0 ≤ θ 0`, `MonotoneOn θ (Set.Ici 0)`, `θ ‖Z‖ * ‖Z‖ ≤ ⟪G Z, Z⟫_ℝ`, and `0 < θ ε` for `ε > 0`,
then `‖Z‖ ≤ ε + (θ ε)⁻¹ * ⟪G Z, Z⟫_ℝ`. -/
theorem norm_le_add_inv_theta_of_monotoneOn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {θ : ℝ → ℝ} {G : V → V} {ε : ℝ}
    (hθ0 : 0 ≤ θ 0) (hmono : MonotoneOn θ (Ici 0)) (hcoerc : ∀ Z : V, θ ‖Z‖ * ‖Z‖ ≤ ⟪G Z, Z⟫_ℝ)
    (hε : 0 < ε) (hθε : 0 < θ ε) (Z : V) :
    ‖Z‖ ≤ ε + (θ ε)⁻¹ * ⟪G Z, Z⟫_ℝ := by
  have hθZ_nn : 0 ≤ θ ‖Z‖ := hθ0.trans (hmono (le_refl 0) (norm_nonneg Z) (norm_nonneg Z))
  have hGZ_nn : 0 ≤ ⟪G Z, Z⟫_ℝ := (mul_nonneg hθZ_nn (norm_nonneg Z)).trans (hcoerc Z)
  rcases lt_or_ge ‖Z‖ ε with hlt | hge
  · have hprod_nn : 0 ≤ (θ ε)⁻¹ * ⟪G Z, Z⟫_ℝ := mul_nonneg (inv_pos.mpr hθε).le hGZ_nn
    linarith
  · have hθ_le : θ ε ≤ θ ‖Z‖ := hmono hε.le (norm_nonneg Z) hge
    have hmul : θ ε * ‖Z‖ ≤ ⟪G Z, Z⟫_ℝ :=
      (mul_le_mul_of_nonneg_right hθ_le (norm_nonneg Z)).trans (hcoerc Z)
    have hZ_le : ‖Z‖ ≤ (θ ε)⁻¹ * ⟪G Z, Z⟫_ℝ := by
      have h1 := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hθε).le
      rwa [← mul_assoc, inv_mul_cancel₀ hθε.ne', one_mul] at h1
    linarith

/-- Directional monotonicity lower bound from `μ`-ellipticity: if `F ∈ C²(ℝ^{n × N})` satisfies
`lam * (1 + ‖Z‖)^{-μ} * ‖Y‖² ≤ D²F(Z)(Y, Y)` with `0 < lam` and `1 < μ`, then
`auxTheta lam μ ‖Z‖ * ‖Z‖ ≤ ⟪∇F(Z) - ∇F(0), Z⟫_ℝ`. -/
theorem auxTheta_mul_norm_le_inner_grad_sub {n N : ℕ}
    {F : EuclideanSpace ℝ (Fin n × Fin N) → ℝ} {lam μ : ℝ}
    (hF : ContDiff ℝ 2 F) (hlam : 0 < lam) (hμ : 1 < μ)
    (hlow : ∀ Z Y : EuclideanSpace ℝ (Fin n × Fin N),
      lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y)
    (Z : EuclideanSpace ℝ (Fin n × Fin N)) :
    auxTheta lam μ ‖Z‖ * ‖Z‖ ≤ ⟪∇ F Z - ∇ F 0, Z⟫_ℝ := by
  by_cases hZ : Z = 0
  · subst hZ; simp
  · have hr_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
    have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
    let φ : ℝ → ℝ := fun t ↦ fderiv ℝ F (t • Z) Z
    have hφ_cd : ContDiff ℝ 1 φ := by
      have hline : ContDiff ℝ 1 (fun t : ℝ ↦ t • Z) := contDiff_id.smul contDiff_const
      exact (hF1.comp hline).clm_apply contDiff_const
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ (fderiv ℝ F) (t • Z) Z Z) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ s • Z) Z t := by
        simpa only [one_smul] using (hasDerivAt_id' t).smul_const Z
      have hcomp := ((hF1.differentiable one_ne_zero (t • Z)).hasFDerivAt).comp_hasDerivAt t hline
      exact (ContinuousLinearMap.apply ℝ ℝ Z).hasFDerivAt.comp_hasDerivAt t hcomp
    have hftc : ∫ t in (0 : ℝ)..1, deriv φ t = φ 1 - φ 0 :=
      intervalIntegral.integral_deriv_of_contDiffOn_Icc hφ_cd.contDiffOn zero_le_one
    have hφ_end : φ 1 - φ 0 = ⟪∇ F Z - ∇ F 0, Z⟫_ℝ := by
      dsimp [φ]
      rw [one_smul, zero_smul, inner_sub_left, inner_gradient_left, inner_gradient_left]
    let ψ : ℝ → ℝ := fun t ↦ -(lam * ‖Z‖ / (μ - 1)) * (1 + t * ‖Z‖) ^ (1 - μ)
    let ψ' : ℝ → ℝ := fun t ↦ lam * (1 + t * ‖Z‖) ^ (-μ) * ‖Z‖ ^ 2
    have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hpos : 0 < 1 + t * ‖Z‖ := by nlinarith [ht.1]
      have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s * ‖Z‖) ‖Z‖ t := by
        simpa only [one_mul] using ((hasDerivAt_id' t).mul_const ‖Z‖).const_add 1
      have hrpow := (Real.hasDerivAt_rpow_const (x := 1 + t * ‖Z‖) (p := 1 - μ)
        (Or.inl hpos.ne')).comp t hinner
      have hmul := hrpow.const_mul (-(lam * ‖Z‖ / (μ - 1)))
      refine hmul.congr_deriv ?_
      have hμ_ne : μ - 1 ≠ 0 := (sub_pos.mpr hμ).ne'
      have hexp : (1 - μ - 1 : ℝ) = -μ := by ring
      rw [hexp]
      dsimp [ψ']
      field_simp [hμ_ne]
      ring
    have hψ'_cont : ContinuousOn ψ' (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
      refine ContinuousOn.rpow_const
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) ?_
      intro t ht
      left
      have : 0 < 1 + t * ‖Z‖ := by nlinarith [ht.1]
      exact this.ne'
    have hftc_ψ : ∫ t in (0 : ℝ)..1, ψ' t = ψ 1 - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ'_cont.intervalIntegrable
    have hψ_end : ψ 1 - ψ 0 = auxTheta lam μ ‖Z‖ * ‖Z‖ := by
      dsimp [ψ, auxTheta]
      rw [one_mul, zero_mul, add_zero, Real.one_rpow]
      ring
    have hpt_le : ∀ t ∈ Icc (0 : ℝ) 1, ψ' t ≤ deriv φ t := by
      intro t ht
      rw [(hφ_deriv t).deriv]
      have hnorm_t : ‖t • Z‖ = t * ‖Z‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
      simpa only [ψ', hnorm_t] using hlow (t • Z) Z
    have hmono_int : ∫ t in (0 : ℝ)..1, ψ' t ≤ ∫ t in (0 : ℝ)..1, deriv φ t := by
      refine intervalIntegral.integral_mono_on zero_le_one hψ'_cont.intervalIntegrable ?_ hpt_le
      exact (hφ_cd.continuous_deriv le_rfl).intervalIntegrable 0 1
    linarith

/-- Quantitative `L¹`-coercivity bound for a `μ`-elliptic integrand `F ∈ C²(ℝ^{n × N})`: for every
`ε > 0` and `Z ∈ ℝ^{n × N}`,
`‖Z‖ ≤ ε + (auxTheta lam μ ε)⁻¹ * ⟪∇F(Z) - ∇F(0), Z⟫_ℝ`. -/
theorem norm_le_add_inv_auxTheta_mul_inner_grad_sub {n N : ℕ}
    {F : EuclideanSpace ℝ (Fin n × Fin N) → ℝ} {lam μ ε : ℝ}
    (hF : ContDiff ℝ 2 F) (hlam : 0 < lam) (hμ : 1 < μ)
    (hlow : ∀ Z Y : EuclideanSpace ℝ (Fin n × Fin N),
      lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y)
    (hε : 0 < ε) (Z : EuclideanSpace ℝ (Fin n × Fin N)) :
    ‖Z‖ ≤ ε + (auxTheta lam μ ε)⁻¹ * ⟪∇ F Z - ∇ F 0, Z⟫_ℝ :=
  norm_le_add_inv_theta_of_monotoneOn (by simp) (monotoneOn_auxTheta hlam.le hμ)
    (auxTheta_mul_norm_le_inner_grad_sub hF hlam hμ hlow) hε (auxTheta_pos hlam hμ hε) Z

/-! ### 4. Linear Growth Bounds, Linear-Drift Counterexample & Explicit Model Densities -/

/-- Repaired linear-growth bounds after subtracting the linear drift `⟪∇F(0), Z⟫_ℝ` at the origin:
if `F ∈ C²(ℝ^{2 × N})` has bounded gradient `‖∇F(Z)‖ ≤ M` and satisfies the `μ`-elliptic lower
bound `lam * (1 + ‖Z‖)^{-μ} * ‖Y‖² ≤ D²F(Z)(Y, Y)` with `0 < M`, `0 < lam`, `1 < μ`, then there
exist constants `a > 0`, `A > 0`, `b ≥ 0`, `B ≥ 0` such that
`a * ‖Z‖ - b ≤ F Z - ⟪∇F 0, Z⟫_ℝ ≤ A * ‖Z‖ + B` for all `Z : EuclideanSpace ℝ (Fin 2 × Fin N)`. -/
theorem exists_linear_growth_sub_grad_zero {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ} {M lam μ : ℝ}
    (hF : ContDiff ℝ 2 F) (hM : 0 < M) (hlam : 0 < lam) (hμ : 1 < μ)
    (hgrad_bdd : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hlow : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y) :
    ∃ a > 0, ∃ A > 0, ∃ b ≥ 0, ∃ B ≥ 0,
      ∀ Z : EuclideanSpace ℝ (Fin 2 × Fin N),
        a * ‖Z‖ - b ≤ F Z - ⟪∇ F 0, Z⟫_ℝ ∧ F Z - ⟪∇ F 0, Z⟫_ℝ ≤ A * ‖Z‖ + B := by
  let a : ℝ := auxTheta lam μ 1 / 2
  have ha_pos : 0 < a := div_pos (auxTheta_pos hlam hμ zero_lt_one) zero_lt_two
  let A : ℝ := 2 * M
  have hA_pos : 0 < A := by positivity
  let b : ℝ := |F 0| + 2 * a
  let B : ℝ := |F 0|
  refine ⟨a, ha_pos, A, hA_pos, b, by positivity, B, abs_nonneg _, fun Z ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ F (t • Z) - t * ⟪∇ F 0, Z⟫_ℝ
  have hg_cd : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ F (t • Z)) :=
      (hF.of_le (by norm_num)).comp (contDiff_id.smul contDiff_const)
    exact h1.sub (contDiff_id.mul contDiff_const)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • Z) Z t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const Z
    have hcomp := ((hF.differentiable (by norm_num) (t • Z)).hasFDerivAt).comp_hasDerivAt t hline
    have hsub := hcomp.sub ((hasDerivAt_id' t).mul_const ⟪∇ F 0, Z⟫_ℝ)
    refine hsub.congr_deriv ?_
    rw [one_mul, inner_sub_left, inner_gradient_left, inner_gradient_left]
  have hftc : ∫ t in (0 : ℝ)..1, ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ = (F Z - ⟪∇ F 0, Z⟫_ℝ) - F 0 := by
    have h1 := intervalIntegral.integral_deriv_of_contDiffOn_Icc hg_cd.contDiffOn zero_le_one
    have hder_eq : deriv g = fun t ↦ ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ :=
      funext fun t ↦ (hg_deriv t).deriv
    rw [hder_eq] at h1
    simpa [g] using h1
  have hint_cont : Continuous (fun t : ℝ ↦ ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ) := by
    have h1 : Continuous (∇ F) := hF.continuous_gradient (by norm_num)
    exact ((h1.comp (continuous_id.smul continuous_const)).sub continuous_const).inner
      continuous_const
  constructor
  · have hlow_t : ∀ t ∈ Icc (0 : ℝ) 1,
        auxTheta lam μ (t * ‖Z‖) * ‖Z‖ ≤ ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp
      · have hcoerc := auxTheta_mul_norm_le_inner_grad_sub hF hlam hμ hlow (t • Z)
        have hnorm : ‖t • Z‖ = t * ‖Z‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
        rw [hnorm, inner_smul_right] at hcoerc
        exact le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm] using hcoerc) ht_pos
    rcases le_or_gt ‖Z‖ 2 with hZ2 | hZ2
    · have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
        refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
        exact (mul_nonneg (auxTheta_nonneg hlam.le hμ (mul_nonneg ht.1 (norm_nonneg Z)))
          (norm_nonneg Z)).trans (hlow_t t ht)
      have hF0_ge : -|F 0| ≤ F 0 := neg_abs_le (F 0)
      have haZ_le : a * ‖Z‖ ≤ 2 * a := by nlinarith [ha_pos]
      dsimp [b]
      linarith
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
        (hint_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
        (hint_cont.intervalIntegrable (μ := volume) (1 / 2) 1)
      have h1_nn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
        refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
        exact (mul_nonneg (auxTheta_nonneg hlam.le hμ (mul_nonneg ht.1 (norm_nonneg Z)))
          (norm_nonneg Z)).trans (hlow_t t ⟨ht.1, ht.2.trans (by norm_num)⟩)
      have h2_ge : a * ‖Z‖ ≤ ∫ t in (1 / 2 : ℝ)..1, ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
        have hconst_le : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
            auxTheta lam μ 1 * ‖Z‖ ≤ ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
          intro t ht
          have htZ : 1 ≤ t * ‖Z‖ := by nlinarith [ht.1]
          have hθ : auxTheta lam μ 1 ≤ auxTheta lam μ (t * ‖Z‖) :=
            monotoneOn_auxTheta hlam.le hμ zero_le_one
              (mul_nonneg (by linarith [ht.1]) (norm_nonneg Z)) htZ
          exact (mul_le_mul_of_nonneg_right hθ (norm_nonneg Z)).trans
            (hlow_t t ⟨by linarith [ht.1], ht.2⟩)
        have hm := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (intervalIntegrable_const (μ := volume)) (hint_cont.intervalIntegrable (1 / 2) 1)
          hconst_le
        have hc_int : ∫ _ in (1 / 2 : ℝ)..1, auxTheta lam μ 1 * ‖Z‖ = a * ‖Z‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          dsimp [a]
          ring
        rwa [hc_int] at hm
      have hF0_ge : -|F 0| ≤ F 0 := neg_abs_le (F 0)
      dsimp [b]
      linarith
  · have hup_t : ∀ t ∈ Icc (0 : ℝ) 1, ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ ≤ A * ‖Z‖ := by
      intro t _
      calc
        ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ ≤ ‖∇ F (t • Z) - ∇ F 0‖ * ‖Z‖ :=
            abs_real_inner_le_norm _ _ |>.trans' (le_abs_self _)
        _ ≤ (‖∇ F (t • Z)‖ + ‖∇ F 0‖) * ‖Z‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg Z)
        _ ≤ (M + M) * ‖Z‖ :=
            mul_le_mul_of_nonneg_right (add_le_add (hgrad_bdd _) (hgrad_bdd 0)) (norm_nonneg Z)
        _ = A * ‖Z‖ := by dsimp [A]; ring
    have hint_le : ∫ t in (0 : ℝ)..1, ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ ≤ A * ‖Z‖ := by
      have h1 := intervalIntegral.integral_mono_on zero_le_one (hint_cont.intervalIntegrable 0 1)
        (intervalIntegrable_const (μ := volume)) hup_t
      simpa using h1
    have hF0_le : F 0 ≤ |F 0| := le_abs_self (F 0)
    dsimp [B]
    linarith

/-- Unshifted linear-growth bounds when the gradient at the origin satisfies
`‖∇F(0)‖ < lam / (μ - 1)` (in particular when `∇F(0) = 0`): under `C²` regularity, bounded
gradient `‖∇F(Z)‖ ≤ M`, and the `μ`-elliptic lower bound, `F` satisfies
`a * ‖Z‖ - b ≤ F Z ≤ A * ‖Z‖ + B` with `a > 0`, `A > 0`, `b ≥ 0`, `B ≥ 0`. -/
theorem exists_linear_growth_of_norm_grad_zero_lt {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ} {M lam μ : ℝ}
    (hF : ContDiff ℝ 2 F) (hM : 0 < M) (hlam : 0 < lam) (hμ : 1 < μ)
    (hgrad_bdd : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hlow : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y)
    (h0_lt : ‖∇ F 0‖ < lam / (μ - 1)) :
    ∃ a > 0, ∃ A > 0, ∃ b ≥ 0, ∃ B ≥ 0,
      ∀ Z : EuclideanSpace ℝ (Fin 2 × Fin N),
        a * ‖Z‖ - b ≤ F Z ∧ F Z ≤ A * ‖Z‖ + B := by
  have hlim : Tendsto (fun r : ℝ ↦ auxTheta lam μ r) atTop (𝓝 (lam / (μ - 1))) := by
    have hpow0 : Tendsto (fun r : ℝ ↦ (1 + r) ^ (-(μ - 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 + r) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hμ)).comp h1
    have hpow1 : Tendsto (fun r : ℝ ↦ (1 + r) ^ (1 - μ)) atTop (𝓝 0) :=
      hpow0.congr fun r ↦ by simp [neg_sub]
    have hsub : Tendsto (fun r : ℝ ↦ 1 - (1 + r) ^ (1 - μ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow1
    simpa [auxTheta_def] using hsub.const_mul (lam / (μ - 1))
  let c : ℝ := (lam / (μ - 1) + ‖∇ F 0‖) / 2
  have hc_lt : c < lam / (μ - 1) := by dsimp [c]; linarith
  have hc_gt : ‖∇ F 0‖ < c := by dsimp [c]; linarith
  have hev : ∀ᶠ r : ℝ in atTop, c < auxTheta lam μ r := hlim.eventually (Ioi_mem_nhds hc_lt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨r₀, hr₀⟩ := hev
  let R : ℝ := max r₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)
  have hθR : c < auxTheta lam μ R := hr₀ R (le_max_left r₀ 1)
  let δ : ℝ := (c - ‖∇ F 0‖) / (2 * c)
  have hc_pos : 0 < c := lt_of_le_of_lt (norm_nonneg _) hc_gt
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hc_gt) (by positivity)
  have hδ_lt_one : δ < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [norm_nonneg (∇ F 0)]
  let a : ℝ := (c - ‖∇ F 0‖) / 2
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hc_gt) zero_lt_two
  let R₁ : ℝ := R / δ
  have hR₁_pos : 0 < R₁ := div_pos hR_pos hδ_pos
  let b : ℝ := |F 0| + (a + ‖∇ F 0‖) * R₁
  let A : ℝ := M
  let B : ℝ := |F 0|
  refine ⟨a, ha_pos, A, hM, b, by positivity, B, abs_nonneg _, fun Z ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ F (t • Z) - t * ⟪∇ F 0, Z⟫_ℝ
  have hg_cd : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ F (t • Z)) :=
      (hF.of_le (by norm_num)).comp (contDiff_id.smul contDiff_const)
    exact h1.sub (contDiff_id.mul contDiff_const)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • Z) Z t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const Z
    have hcomp := ((hF.differentiable (by norm_num) (t • Z)).hasFDerivAt).comp_hasDerivAt t hline
    have hsub := hcomp.sub ((hasDerivAt_id' t).mul_const ⟪∇ F 0, Z⟫_ℝ)
    refine hsub.congr_deriv ?_
    rw [one_mul, inner_sub_left, inner_gradient_left, inner_gradient_left]
  have hftc : ∫ t in (0 : ℝ)..1, ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ = (F Z - ⟪∇ F 0, Z⟫_ℝ) - F 0 := by
    have h1 := intervalIntegral.integral_deriv_of_contDiffOn_Icc hg_cd.contDiffOn zero_le_one
    have hder_eq : deriv g = fun t ↦ ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ :=
      funext fun t ↦ (hg_deriv t).deriv
    rw [hder_eq] at h1
    simpa [g] using h1
  have hint_cont : Continuous (fun t : ℝ ↦ ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ) := by
    have h1 : Continuous (∇ F) := hF.continuous_gradient (by norm_num)
    exact ((h1.comp (continuous_id.smul continuous_const)).sub continuous_const).inner
      continuous_const
  have hlow_t : ∀ t ∈ Icc (0 : ℝ) 1,
      auxTheta lam μ (t * ‖Z‖) * ‖Z‖ ≤ ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have hcoerc := auxTheta_mul_norm_le_inner_grad_sub hF hlam hμ hlow (t • Z)
      have hnorm : ‖t • Z‖ = t * ‖Z‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      rw [hnorm, inner_smul_right] at hcoerc
      exact le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm] using hcoerc) ht_pos
  have hcs0 : -‖∇ F 0‖ * ‖Z‖ ≤ ⟪∇ F 0, Z⟫_ℝ := by
    have := abs_real_inner_le_norm (∇ F 0) Z
    linarith [neg_abs_le ⟪∇ F 0, Z⟫_ℝ]
  constructor
  · rcases le_or_gt ‖Z‖ R₁ with hZR | hZR
    · have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
        refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
        exact (mul_nonneg (auxTheta_nonneg hlam.le hμ (mul_nonneg ht.1 (norm_nonneg Z)))
          (norm_nonneg Z)).trans (hlow_t t ht)
      have hF0_ge : -|F 0| ≤ F 0 := neg_abs_le (F 0)
      have hmul_le : (a + ‖∇ F 0‖) * ‖Z‖ ≤ (a + ‖∇ F 0‖) * R₁ :=
        mul_le_mul_of_nonneg_left hZR (by positivity)
      dsimp [b]
      linarith
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := δ) (c := 1)
        (hint_cont.intervalIntegrable (μ := volume) 0 δ)
        (hint_cont.intervalIntegrable (μ := volume) δ 1)
      have h1_nn : 0 ≤ ∫ t in (0 : ℝ)..δ, ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
        refine intervalIntegral.integral_nonneg hδ_pos.le fun t ht ↦ ?_
        exact (mul_nonneg (auxTheta_nonneg hlam.le hμ (mul_nonneg ht.1 (norm_nonneg Z)))
          (norm_nonneg Z)).trans (hlow_t t ⟨ht.1, ht.2.trans hδ_lt_one.le⟩)
      have h2_ge : (1 - δ) * c * ‖Z‖ ≤ ∫ t in δ..1, ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
        have hconst_le : ∀ t ∈ Icc δ 1,
            c * ‖Z‖ ≤ ⟪∇ F (t • Z) - ∇ F 0, Z⟫_ℝ := by
          intro t ht
          have hRZ : R ≤ δ * ‖Z‖ := by
            have h1 : R / δ ≤ ‖Z‖ := hZR.le
            rwa [div_le_iff₀ hδ_pos, mul_comm] at h1
          have htZ : R ≤ t * ‖Z‖ := hRZ.trans (mul_le_mul_of_nonneg_right ht.1 (norm_nonneg Z))
          have hθ : c ≤ auxTheta lam μ (t * ‖Z‖) :=
            hθR.le.trans (monotoneOn_auxTheta hlam.le hμ hR_pos.le
              (mul_nonneg (hδ_pos.le.trans ht.1) (norm_nonneg Z)) htZ)
          exact (mul_le_mul_of_nonneg_right hθ (norm_nonneg Z)).trans
            (hlow_t t ⟨hδ_pos.le.trans ht.1, ht.2⟩)
        have hm := intervalIntegral.integral_mono_on hδ_lt_one.le
          (intervalIntegrable_const (μ := volume)) (hint_cont.intervalIntegrable δ 1) hconst_le
        have hc_int : ∫ _ in δ..1, c * ‖Z‖ = (1 - δ) * c * ‖Z‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        rwa [hc_int] at hm
      have hδc : (1 - δ) * c = a + ‖∇ F 0‖ := by
        dsimp [δ, a]
        field_simp [hc_pos.ne']
        ring
      rw [hδc] at h2_ge
      have hF0_ge : -|F 0| ≤ F 0 := neg_abs_le (F 0)
      have hb_ge : |F 0| ≤ b := le_add_of_nonneg_right (by positivity)
      linarith
  · let g₁ : ℝ → ℝ := fun t ↦ F (t • Z)
    have hg₁_cd : ContDiff ℝ 1 g₁ :=
      (hF.of_le (by norm_num)).comp (contDiff_id.smul contDiff_const)
    have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ ⟪∇ F (t • Z), Z⟫_ℝ t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ s • Z) Z t := by
        simpa only [one_smul] using (hasDerivAt_id' t).smul_const Z
      have hcomp := ((hF.differentiable (by norm_num) (t • Z)).hasFDerivAt).comp_hasDerivAt t hline
      exact hcomp.congr_deriv (inner_gradient_left.symm)
    have hftc₁ : ∫ t in (0 : ℝ)..1, ⟪∇ F (t • Z), Z⟫_ℝ = F Z - F 0 := by
      have h1 := intervalIntegral.integral_deriv_of_contDiffOn_Icc hg₁_cd.contDiffOn zero_le_one
      have hder_eq : deriv g₁ = fun t ↦ ⟪∇ F (t • Z), Z⟫_ℝ :=
        funext fun t ↦ (hg₁_deriv t).deriv
      rw [hder_eq] at h1
      simpa [g₁] using h1
    have hint₁_cont : Continuous (fun t : ℝ ↦ ⟪∇ F (t • Z), Z⟫_ℝ) :=
      ((hF.continuous_gradient (by norm_num)).comp
        (continuous_id.smul continuous_const)).inner continuous_const
    have hup_t : ∀ t ∈ Icc (0 : ℝ) 1, ⟪∇ F (t • Z), Z⟫_ℝ ≤ M * ‖Z‖ := fun t _ ↦
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right (hgrad_bdd _) (norm_nonneg Z))
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (hint₁_cont.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume)) hup_t
    have hc_int : ∫ _ in (0 : ℝ)..1, M * ‖Z‖ = M * ‖Z‖ := by simp
    rw [hc_int, hftc₁] at hm
    have hF0_le : F 0 ≤ |F 0| := le_abs_self (F 0)
    dsimp [A, B]
    linarith


end Papers.arxiv_2101_00623
