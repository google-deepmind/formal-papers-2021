module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu
   Meng, Zhouchen Lin, "Investigating Bi-Level Optimization for Learning and Vision from a
   Unified Perspective: A Survey and Beyond", arXiv:2101.11517 (v3),
   https://arxiv.org/abs/2101.11517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2101_11517.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate

/-!
# Implicit Gradient Differentiation, Best-Response Existence, and Linear-System Solvers

Implicit differentiation of lower-level first-order optimality conditions, existence of locally
smooth best-response mappings via the Implicit Function Theorem, and linear-system hypergradient
computation with finite-tolerance perturbation bounds on universe-polymorphic real Hilbert spaces,
formalized under standard Lean axioms:

1. **Self-adjointness of the lower-level Hessian and its inverse**: Schwarz symmetry of the
   second Fréchet derivative translated through the Riesz isomorphism proves that `hessYY f x y`
   and any continuous linear equivalence inverting it are self-adjoint on real Hilbert spaces.
2. **Implicit best-response Jacobian and indirect gradient**: differentiating the lower-level
   stationarity equation `partialGradY f x (y*(x)) = 0` yields the best-response Fréchet
   derivative `-(hessYY f x (y*(x)))⁻¹ ∘ (hessYX f x (y*(x)))` and the implicit indirect and
   total hypergradient formulas without transposing the inverse Hessian.
3. **Implicit Function Theorem existence of local best-response maps**: when `partialGradY f`
   vanishes at `(x₀, y₀)` with invertible `hessYY f x₀ y₀`, there exists a locally smooth map
   `y*` satisfying `y*(x₀) = y₀`, `partialGradY f x (y*(x)) = 0` near `x₀`, and the strict
   Fréchet derivative formula at `x₀`.
4. **Linear-system implicit hypergradient and tolerance stability**: exactness when the linear
   system `(hessYY f x y) q = partialGradY F x y` is solved without error, quantitative finite
   perturbation bounds under approximate lower-level optimization and inexact linear solves, and
   asymptotic convergence as tolerances tend to zero.

## Main declarations

- `Papers.«arxiv-2101.11517».inner_hessYY_eq_symm`,
  `Papers.«arxiv-2101.11517».adjoint_hessYY_eq_self`,
  `Papers.«arxiv-2101.11517».isSelfAdjoint_hessYY`,
  `Papers.«arxiv-2101.11517».adjoint_symm_of_eq_hessYY`
- `Papers.«arxiv-2101.11517».implicitIndirectGrad`,
  `Papers.«arxiv-2101.11517».implicitTotalHypergrad`,
  `Papers.«arxiv-2101.11517».hasFDerivAt_bestResponse_of_stationarity`,
  `Papers.«arxiv-2101.11517».indirectGrad_eq_implicitIndirectGrad`,
  `Papers.«arxiv-2101.11517».hasGradientAt_brValueFn_implicit`
- `Papers.«arxiv-2101.11517».exists_local_bestResponse_of_invertible_hessYY`
- `Papers.«arxiv-2101.11517».linSysHypergrad`,
  `Papers.«arxiv-2101.11517».linSysHypergrad_eq_implicitTotalHypergrad`,
  `Papers.«arxiv-2101.11517».norm_linSysHypergrad_sub_le`,
  `Papers.«arxiv-2101.11517».tendsto_linSysHypergrad`

## Source correspondence (`arXiv:2101.11517`, `Clean.tex`)

- Section VI (`Eq. (31)`, lines 1340–1358): implicit function theorem existence
  `exists_local_bestResponse_of_invertible_hessYY`, lower-level Hessian symmetry
  `adjoint_hessYY_eq_self` and `adjoint_symm_of_eq_hessYY`, best-response Jacobian identity
  `hasFDerivAt_bestResponse_of_stationarity`, and indirect/total hypergradient identities
  `implicitIndirectGrad`, `implicitTotalHypergrad`, `indirectGrad_eq_implicitIndirectGrad`,
  `hasGradientAt_brValueFn_implicit`.
- Section VI (`Algorithm 4`, lines 1369–1400): `linSysHypergrad`,
  `linSysHypergrad_eq_implicitTotalHypergrad`, `norm_linSysHypergrad_sub_le`,
  `tendsto_linSysHypergrad`.
-/

public section

namespace Papers.arxiv_2101_11517

open Filter
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Self-Adjointness of the Lower-Level Hessian and Its Inverse -/

section HessianSymmetry

variable {U V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- When `y' ↦ f x y'` is `C²` at `y`, the lower-level Hessian operator `hessYY f x y` is
symmetric with respect to the real inner product:
`⟪hessYY f x y v, w⟫ = ⟪v, hessYY f x y w⟫`. -/
theorem inner_hessYY_eq_symm {f : U → V → ℝ} {x : U} {y : V}
    (hf : ContDiffAt ℝ 2 (fun y' ↦ f x y') y) (v w : V) :
    ⟪hessYY f x y v, w⟫ = ⟪v, hessYY f x y w⟫ := by
  let L : V →L[ℝ] StrongDual ℝ V :=
    (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap
  have hdiff : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ (fun y'' ↦ f x y'') y' :=
    (hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hf₁ : ∀ᶠ y' in 𝓝 y, HasFDerivAt (fun y'' ↦ f x y'') (L (partialGradY f x y')) y' :=
    hdiff.mono fun _ hy' ↦ by simpa [L, partialGradY_def, toDual_gradient] using hy'.hasFDerivAt
  have hgrad_diff : DifferentiableAt ℝ (fun y' ↦ partialGradY f x y') y := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ (fun y'' ↦ f x y'')) y :=
      (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have heq : (fun y' ↦ partialGradY f x y') =
        (InnerProductSpace.toDual ℝ V).symm ∘ fderiv ℝ (fun y'' ↦ f x y'') := by
      ext y'; rw [Function.comp_apply, partialGradY_def, gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ V).symm.differentiableAt.comp y hfd
  have hH : HasFDerivAt (fun y' ↦ partialGradY f x y') (hessYY f x y) y :=
    hessYY_def f x y ▸ hgrad_diff.hasFDerivAt
  simpa [L, real_inner_comm] using
    second_derivative_symmetric_of_eventually hf₁ (L.hasFDerivAt.comp y hH) v w

/-- When `y' ↦ f x y'` is `C²` at `y`, the Hilbert adjoint of `hessYY f x y` equals itself. -/
theorem adjoint_hessYY_eq_self {f : U → V → ℝ} {x : U} {y : V}
    (hf : ContDiffAt ℝ 2 (fun y' ↦ f x y') y) :
    (hessYY f x y).adjoint = hessYY f x y :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr (inner_hessYY_eq_symm hf)).symm

/-- When `y' ↦ f x y'` is `C²` at `y`, `hessYY f x y` is a self-adjoint bounded operator. -/
theorem isSelfAdjoint_hessYY {f : U → V → ℝ} {x : U} {y : V}
    (hf : ContDiffAt ℝ 2 (fun y' ↦ f x y') y) :
    IsSelfAdjoint (hessYY f x y) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_hessYY_eq_self hf)

/-- Any continuous linear equivalence `H : V ≃L[ℝ] V` whose forward operator equals `hessYY f x y`
for `C²` lower-level objective `y' ↦ f x y'` has a self-adjoint inverse `H.symm`. -/
theorem adjoint_symm_of_eq_hessYY {f : U → V → ℝ} {x : U} {y : V} {H : V ≃L[ℝ] V}
    (hf : ContDiffAt ℝ 2 (fun y' ↦ f x y') y)
    (hH : (H : V →L[ℝ] V) = hessYY f x y) :
    (H.symm : V →L[ℝ] V).adjoint = (H.symm : V →L[ℝ] V) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  calc
    ⟪H.symm v, w⟫ = ⟪H.symm v, H (H.symm w)⟫ := by rw [H.apply_symm_apply]
    _ = ⟪H.symm v, hessYY f x y (H.symm w)⟫ := by rw [← ContinuousLinearEquiv.coe_coe H, hH]
    _ = ⟪hessYY f x y (H.symm v), H.symm w⟫ :=
      (inner_hessYY_eq_symm hf (H.symm v) (H.symm w)).symm
    _ = ⟪H (H.symm v), H.symm w⟫ := by rw [← ContinuousLinearEquiv.coe_coe H, hH]
    _ = ⟪v, H.symm w⟫ := by rw [H.apply_symm_apply]

end HessianSymmetry

/-! ### 2. Implicit Differentiation of Lower-Level Stationarity -/

section ImplicitDifferentiation

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Implicit indirect gradient `-(∂²f(x, y)/(∂y ∂x'))* Hinv (∂F(x, y)/∂y)` parameterized by an
inverse-Hessian operator `Hinv : V →L[ℝ] V`. -/
noncomputable def implicitIndirectGrad (F f : U → V → ℝ) (Hinv : V →L[ℝ] V)
    (x : U) (y : V) : U :=
  -(hessYX f x y).adjoint (Hinv (partialGradY F x y))

lemma implicitIndirectGrad_def (F f : U → V → ℝ) (Hinv : V →L[ℝ] V) (x : U) (y : V) :
    implicitIndirectGrad F f Hinv x y =
      -(hessYX f x y).adjoint (Hinv (partialGradY F x y)) := by rfl

@[simp]
lemma implicitIndirectGrad_apply (F f : U → V → ℝ) (Hinv : V →L[ℝ] V) (x : U) (y : V) :
    implicitIndirectGrad F f Hinv x y =
      -(hessYX f x y).adjoint (Hinv (partialGradY F x y)) := by rfl

/-- Implicit total hypergradient `∂F(x, y)/∂x - (∂²f(x, y)/(∂y ∂x'))* Hinv (∂F(x, y)/∂y)`
parameterized by an inverse-Hessian operator `Hinv : V →L[ℝ] V`. -/
noncomputable def implicitTotalHypergrad (F f : U → V → ℝ) (Hinv : V →L[ℝ] V)
    (x : U) (y : V) : U :=
  partialGradX F x y + implicitIndirectGrad F f Hinv x y

lemma implicitTotalHypergrad_def (F f : U → V → ℝ) (Hinv : V →L[ℝ] V) (x : U) (y : V) :
    implicitTotalHypergrad F f Hinv x y =
      partialGradX F x y + implicitIndirectGrad F f Hinv x y := by rfl

@[simp]
lemma implicitTotalHypergrad_apply (F f : U → V → ℝ) (Hinv : V →L[ℝ] V) (x : U) (y : V) :
    implicitTotalHypergrad F f Hinv x y =
      partialGradX F x y - (hessYX f x y).adjoint (Hinv (partialGradY F x y)) := by
  rw [implicitTotalHypergrad_def, implicitIndirectGrad_def, sub_eq_add_neg]

end ImplicitDifferentiation

section StationarityJacobian

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem hasFDerivAt_uncurry_partialGradY {f : U → V → ℝ} {x : U} {y : V}
    (hf : DifferentiableAt ℝ (Function.uncurry (partialGradY f)) (x, y)) :
    HasFDerivAt (Function.uncurry (partialGradY f))
      ((hessYX f x y).comp (ContinuousLinearMap.fst ℝ U V) +
        (hessYY f x y).comp (ContinuousLinearMap.snd ℝ U V))
      (x, y) := by
  have hx : HasFDerivAt (fun x' ↦ partialGradY f x' y) (hessYX f x y) x := by
    have hd : DifferentiableAt ℝ ((Function.uncurry (partialGradY f)) ∘ fun x' ↦ (x', y)) x :=
      hf.comp x (differentiableAt_id.prodMk (differentiableAt_const y))
    rw [hessYX_def]
    exact hd.hasFDerivAt
  have hy : HasFDerivAt (fun y' ↦ partialGradY f x y') (hessYY f x y) y := by
    have hd : DifferentiableAt ℝ ((Function.uncurry (partialGradY f)) ∘ fun y' ↦ (x, y')) y :=
      hf.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
    rw [hessYY_def]
    exact hd.hasFDerivAt
  have hfd := hf.hasFDerivAt
  convert hfd using 1
  ext p
  · have hc := hfd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))
    simpa using (DFunLike.congr_fun (hc.unique hx) p).symm
  · have hc := hfd.comp y ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
    simpa using (DFunLike.congr_fun (hc.unique hy) p).symm

/-- Differentiating the lower-level stationarity condition `partialGradY f x' (yStar x') = 0` in
a neighborhood of `x` yields the linearized optimality identity
`hessYX f x (yStar x) + (hessYY f x (yStar x)).comp (fderiv ℝ yStar x) = 0`. -/
theorem hessYX_add_hessYY_comp_fderiv_eq_zero {f : U → V → ℝ} {yStar : U → V} {x : U}
    (hstat : ∀ᶠ x' in 𝓝 x, partialGradY f x' (yStar x') = 0)
    (hf : DifferentiableAt ℝ (Function.uncurry (partialGradY f)) (x, yStar x))
    (hy : DifferentiableAt ℝ yStar x) :
    hessYX f x (yStar x) + (hessYY f x (yStar x)).comp (fderiv ℝ yStar x) = 0 := by
  have hpair : HasFDerivAt (fun x' ↦ (x', yStar x'))
      ((ContinuousLinearMap.id ℝ U).prod (fderiv ℝ yStar x)) x :=
    (hasFDerivAt_id x).prodMk hy.hasFDerivAt
  have hcomp := (hasFDerivAt_uncurry_partialGradY hf).comp x hpair
  have hzero : HasFDerivAt (fun x' ↦ partialGradY f x' (yStar x')) (0 : U →L[ℝ] V) x :=
    (hasFDerivAt_const (0 : V) x).congr_of_eventuallyEq hstat
  have heq := hcomp.unique hzero
  ext u
  simpa using DFunLike.congr_fun heq u

/-- Implicit Fréchet derivative formula for a best-response map satisfying local lower-level
stationarity `partialGradY f x' (yStar x') = 0` with invertible lower-level Hessian `H`:
`HasFDerivAt yStar (-(H.symm : V →L[ℝ] V).comp (hessYX f x (yStar x))) x`. -/
theorem hasFDerivAt_bestResponse_of_stationarity {f : U → V → ℝ} {yStar : U → V}
    {H : V ≃L[ℝ] V} {x : U}
    (hstat : ∀ᶠ x' in 𝓝 x, partialGradY f x' (yStar x') = 0)
    (hf : DifferentiableAt ℝ (Function.uncurry (partialGradY f)) (x, yStar x))
    (hy : DifferentiableAt ℝ yStar x)
    (hH : (H : V →L[ℝ] V) = hessYY f x (yStar x)) :
    HasFDerivAt yStar (-(H.symm : V →L[ℝ] V).comp (hessYX f x (yStar x))) x := by
  have hlin := hessYX_add_hessYY_comp_fderiv_eq_zero hstat hf hy
  rw [← hH] at hlin
  have hfd_eq : fderiv ℝ yStar x = -(H.symm : V →L[ℝ] V).comp (hessYX f x (yStar x)) := by
    ext u
    have hu : hessYX f x (yStar x) u + H (fderiv ℝ yStar x u) = 0 := by
      simpa using DFunLike.congr_fun hlin u
    have h1 : H (fderiv ℝ yStar x u) = -hessYX f x (yStar x) u :=
      add_eq_zero_iff_eq_neg'.mp hu
    simpa [map_neg] using congrArg H.symm h1
  rw [← hfd_eq]
  exact hy.hasFDerivAt

end StationarityJacobian

section ImplicitHypergradientIdentity

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Implicit indirect gradient identity: under local lower-level stationarity, joint
differentiability of `partialGradY f`, `C²` regularity of `y' ↦ f x y'` at `yStar x`, and
invertibility of `hessYY f x (yStar x)` via `H`, the indirect gradient equals
`-(hessYX f x (yStar x)).adjoint (H.symm (partialGradY F x (yStar x)))` without transposing
`H.symm`. -/
theorem indirectGrad_eq_implicitIndirectGrad (F : U → V → ℝ) {f : U → V → ℝ}
    {yStar : U → V} {H : V ≃L[ℝ] V} {x : U}
    (hstat : ∀ᶠ x' in 𝓝 x, partialGradY f x' (yStar x') = 0)
    (hf : DifferentiableAt ℝ (Function.uncurry (partialGradY f)) (x, yStar x))
    (hy : DifferentiableAt ℝ yStar x)
    (hf_symm : ContDiffAt ℝ 2 (fun y' ↦ f x y') (yStar x))
    (hH : (H : V →L[ℝ] V) = hessYY f x (yStar x)) :
    indirectGrad F yStar x = implicitIndirectGrad F f (H.symm : V →L[ℝ] V) x (yStar x) := by
  have hfd : fderiv ℝ yStar x = -(H.symm : V →L[ℝ] V).comp (hessYX f x (yStar x)) :=
    (hasFDerivAt_bestResponse_of_stationarity hstat hf hy hH).fderiv
  have hadj_H : (H.symm : V →L[ℝ] V).adjoint = (H.symm : V →L[ℝ] V) :=
    adjoint_symm_of_eq_hessYY hf_symm hH
  rw [indirectGrad_def, hfd, map_neg, ContinuousLinearMap.adjoint_comp, hadj_H,
    neg_apply, ContinuousLinearMap.comp_apply, implicitIndirectGrad_def]

/-- Under local lower-level stationarity and invertible lower-level Hessian `H`, the total
hypergradient coincides with `implicitTotalHypergrad F f (H.symm : V →L[ℝ] V) x (yStar x)`. -/
theorem totalHypergrad_eq_implicitTotalHypergrad (F : U → V → ℝ) {f : U → V → ℝ}
    {yStar : U → V} {H : V ≃L[ℝ] V} {x : U}
    (hstat : ∀ᶠ x' in 𝓝 x, partialGradY f x' (yStar x') = 0)
    (hf : DifferentiableAt ℝ (Function.uncurry (partialGradY f)) (x, yStar x))
    (hy : DifferentiableAt ℝ yStar x)
    (hf_symm : ContDiffAt ℝ 2 (fun y' ↦ f x y') (yStar x))
    (hH : (H : V →L[ℝ] V) = hessYY f x (yStar x)) :
    totalHypergrad F yStar x = implicitTotalHypergrad F f (H.symm : V →L[ℝ] V) x (yStar x) := by
  rw [totalHypergrad_def, directGradX_def, implicitTotalHypergrad_def,
    indirectGrad_eq_implicitIndirectGrad F hstat hf hy hf_symm hH]

/-- Implicit hypergradient theorem for the composite best-response objective `brValueFn F yStar`:
under joint differentiability of `F` at `(x, yStar x)` and the implicit differentiation
hypotheses on `f` and `yStar`, `brValueFn F yStar` has gradient
`implicitTotalHypergrad F f (H.symm : V →L[ℝ] V) x (yStar x)` at `x`. -/
theorem hasGradientAt_brValueFn_implicit {F f : U → V → ℝ} {yStar : U → V}
    {H : V ≃L[ℝ] V} {x : U}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, yStar x))
    (hstat : ∀ᶠ x' in 𝓝 x, partialGradY f x' (yStar x') = 0)
    (hf : DifferentiableAt ℝ (Function.uncurry (partialGradY f)) (x, yStar x))
    (hy : DifferentiableAt ℝ yStar x)
    (hf_symm : ContDiffAt ℝ 2 (fun y' ↦ f x y') (yStar x))
    (hH : (H : V →L[ℝ] V) = hessYY f x (yStar x)) :
    HasGradientAt (brValueFn F yStar)
      (implicitTotalHypergrad F f (H.symm : V →L[ℝ] V) x (yStar x)) x := by
  rw [← totalHypergrad_eq_implicitTotalHypergrad F hstat hf hy hf_symm hH]
  exact hasGradientAt_brValueFn hF hy

/-- Gradient identity `gradient (brValueFn F yStar) x = implicitTotalHypergrad ...` under local
lower-level stationarity and invertible lower-level Hessian. -/
theorem gradient_brValueFn_eq_implicitTotalHypergrad {F f : U → V → ℝ} {yStar : U → V}
    {H : V ≃L[ℝ] V} {x : U}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, yStar x))
    (hstat : ∀ᶠ x' in 𝓝 x, partialGradY f x' (yStar x') = 0)
    (hf : DifferentiableAt ℝ (Function.uncurry (partialGradY f)) (x, yStar x))
    (hy : DifferentiableAt ℝ yStar x)
    (hf_symm : ContDiffAt ℝ 2 (fun y' ↦ f x y') (yStar x))
    (hH : (H : V →L[ℝ] V) = hessYY f x (yStar x)) :
    gradient (brValueFn F yStar) x =
      implicitTotalHypergrad F f (H.symm : V →L[ℝ] V) x (yStar x) :=
  (hasGradientAt_brValueFn_implicit hF hstat hf hy hf_symm hH).gradient

end ImplicitHypergradientIdentity

/-! ### 3. Implicit Function Theorem Existence of Smooth Local Best-Response -/

section LocalBestResponseIFT

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Implicit Function Theorem existence of a smooth local best-response mapping: if `partialGradY`
vanishes at `(x₀, y₀)`, has partial Fréchet derivatives `hessYX f` and `hessYY f` in a
neighborhood of `(x₀, y₀)` that are continuous at `(x₀, y₀)`, and `hessYY f x₀ y₀` is invertible
via `H : V ≃L[ℝ] V`, then there exists `yStar : U → V` with `yStar x₀ = y₀`,
`partialGradY f x (yStar x) = 0` near `x₀`, and strict Fréchet derivative
`-(H.symm : V →L[ℝ] V).comp (hessYX f x₀ y₀)` at `x₀`. -/
theorem exists_local_bestResponse_of_invertible_hessYY {f : U → V → ℝ} {x₀ : U} {y₀ : V}
    {H : V ≃L[ℝ] V}
    (hstat₀ : partialGradY f x₀ y₀ = 0)
    (df₁ : ∀ᶠ p in 𝓝 (x₀, y₀), HasFDerivAt (fun x ↦ partialGradY f x p.2) (hessYX f p.1 p.2) p.1)
    (df₂ : ∀ᶠ p in 𝓝 (x₀, y₀), HasFDerivAt (fun y ↦ partialGradY f p.1 y) (hessYY f p.1 p.2) p.2)
    (cf₁ : ContinuousAt (Function.uncurry (hessYX f)) (x₀, y₀))
    (cf₂ : ContinuousAt (Function.uncurry (hessYY f)) (x₀, y₀))
    (hH : (H : V →L[ℝ] V) = hessYY f x₀ y₀) :
    ∃ yStar : U → V,
      yStar x₀ = y₀ ∧
      (∀ᶠ x in 𝓝 x₀, partialGradY f x (yStar x) = 0) ∧
      HasStrictFDerivAt yStar (-(H.symm : V →L[ℝ] V).comp (hessYX f x₀ y₀)) x₀ := by
  have hinv : (hessYY f x₀ y₀).IsInvertible := ⟨H, hH⟩
  let yStar : U → V := implicitFunctionOfBivariate (u := (x₀, y₀)) df₁ df₂ cf₁ cf₂ hinv
  refine ⟨yStar, ?_, ?_, ?_⟩
  · exact (eventually_apply_eq_iff_implicitFunctionOfBivariate
      (u := (x₀, y₀)) df₁ df₂ cf₁ cf₂ hinv).self_of_nhds.mp rfl
  · exact (eventually_apply_implicitFunctionOfBivariate
      (u := (x₀, y₀)) df₁ df₂ cf₁ cf₂ hinv).mono fun _ hx ↦ by simpa [hstat₀] using hx
  · have hstrict :=
      hasStrictFDerivAt_implicitFunctionOfBivariate (u := (x₀, y₀)) df₁ df₂ cf₁ cf₂ hinv
    have hinv_eq : (hessYY f x₀ y₀).inverse = (H.symm : V →L[ℝ] V) := by
      rw [← hH, ContinuousLinearMap.inverse_equiv]
    simpa [yStar, hinv_eq, ContinuousLinearMap.neg_comp] using hstrict

end LocalBestResponseIFT

/-! ### 4. Implicit Gradient via Solving a Linear System and Perturbation Stability -/

section LinearSystemImplicitGrad

private theorem norm_linSysSol_sub_le {U V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {F f : U → V → ℝ} {H : V ≃L[ℝ] V} {s : Set V} {x : U} {yStar yEps q : V}
    {ε₁ ε₂ : ℝ} {L_Fy L_Hyy : ℝ≥0}
    (hH : (H : V →L[ℝ] V) = hessYY f x yStar)
    (hyStar_mem : yStar ∈ s) (hyEps_mem : yEps ∈ s)
    (hy : ‖yStar - yEps‖ ≤ ε₁)
    (hq : ‖hessYY f x yEps q - partialGradY F x yEps‖ ≤ ε₂)
    (hFy : LipschitzOnWith L_Fy (partialGradY F x) s)
    (hHyy : LipschitzOnWith L_Hyy (hessYY f x) s) :
    ‖q - H.symm (partialGradY F x yStar)‖ ≤
      ‖(H.symm : V →L[ℝ] V)‖ * ((L_Hyy : ℝ) * ε₁ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁) := by
  have hy' : ‖yEps - yStar‖ ≤ ε₁ := by rwa [norm_sub_rev]
  have hFy_le : ‖partialGradY F x yEps - partialGradY F x yStar‖ ≤
      (L_Fy : ℝ) * ‖yEps - yStar‖ := by
    simpa only [dist_eq_norm] using hFy.dist_le_mul yEps hyEps_mem yStar hyStar_mem
  have hHyy_le : ‖hessYY f x yEps - hessYY f x yStar‖ ≤
      (L_Hyy : ℝ) * ‖yEps - yStar‖ := by
    simpa only [dist_eq_norm] using hHyy.dist_le_mul yEps hyEps_mem yStar hyStar_mem
  have hdecomp :
      H (q - H.symm (partialGradY F x yStar)) =
        (hessYY f x yStar - hessYY f x yEps) q +
          (hessYY f x yEps q - partialGradY F x yEps) +
          (partialGradY F x yEps - partialGradY F x yStar) := by
    rw [map_sub, H.apply_symm_apply, ← ContinuousLinearEquiv.coe_coe, hH, sub_apply]
    abel
  have hres : ‖H (q - H.symm (partialGradY F x yStar))‖ ≤
      (L_Hyy : ℝ) * ε₁ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁ := by
    rw [hdecomp]
    calc
      ‖(hessYY f x yStar - hessYY f x yEps) q +
          (hessYY f x yEps q - partialGradY F x yEps) +
          (partialGradY F x yEps - partialGradY F x yStar)‖
        ≤ (‖(hessYY f x yStar - hessYY f x yEps) q‖ +
            ‖hessYY f x yEps q - partialGradY F x yEps‖) +
            ‖partialGradY F x yEps - partialGradY F x yStar‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ‖hessYY f x yEps - hessYY f x yStar‖ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ‖yEps - yStar‖ := by
          gcongr
          rw [norm_sub_rev]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((L_Hyy : ℝ) * ‖yEps - yStar‖) * ‖q‖ + ε₂ + (L_Fy : ℝ) * ‖yEps - yStar‖ := by gcongr
      _ ≤ ((L_Hyy : ℝ) * ε₁) * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁ := by gcongr
      _ = (L_Hyy : ℝ) * ε₁ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁ := by ring
  calc
    ‖q - H.symm (partialGradY F x yStar)‖
      = ‖(H.symm : V →L[ℝ] V) (H (q - H.symm (partialGradY F x yStar)))‖ := by
        rw [ContinuousLinearEquiv.coe_coe, H.symm_apply_apply]
    _ ≤ ‖(H.symm : V →L[ℝ] V)‖ * ‖H (q - H.symm (partialGradY F x yStar))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(H.symm : V →L[ℝ] V)‖ * ((L_Hyy : ℝ) * ε₁ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁) := by gcongr

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Approximate implicit hypergradient `∂F(x, y_ε)/∂x - (∂²f(x, y_ε)/(∂y ∂x'))* q` computed from
an approximate lower-level minimizer `yEps` and an approximate solution `q` to the linear system
`(hessYY f x yEps) q = partialGradY F x yEps`. -/
noncomputable def linSysHypergrad (F f : U → V → ℝ) (x : U) (yEps q : V) : U :=
  partialGradX F x yEps - (hessYX f x yEps).adjoint q

lemma linSysHypergrad_def (F f : U → V → ℝ) (x : U) (yEps q : V) :
    linSysHypergrad F f x yEps q = partialGradX F x yEps - (hessYX f x yEps).adjoint q := by rfl

@[simp]
lemma linSysHypergrad_apply (F f : U → V → ℝ) (x : U) (yEps q : V) :
    linSysHypergrad F f x yEps q = partialGradX F x yEps - (hessYX f x yEps).adjoint q := by rfl

/-- Exactness of the linear-system hypergradient: when `yEps = y` and `q` exactly solves
`H q = partialGradY F x y`, `linSysHypergrad` equals `implicitTotalHypergrad`. -/
theorem linSysHypergrad_eq_implicitTotalHypergrad (F f : U → V → ℝ) {H : V ≃L[ℝ] V}
    {x : U} {y yEps q : V}
    (hy : yEps = y) (hq : H q = partialGradY F x y) :
    linSysHypergrad F f x yEps q = implicitTotalHypergrad F f (H.symm : V →L[ℝ] V) x y := by
  have hq_eq : q = H.symm (partialGradY F x y) := by rw [← hq, H.symm_apply_apply]
  rw [linSysHypergrad_def, hy, hq_eq, implicitTotalHypergrad_apply]
  rfl

/-- Quantitative perturbation error bound for the linear-system hypergradient estimator relative
to the exact implicit total hypergradient on a region `s` where the partial gradients and second
derivatives are Lipschitz continuous, vanishing when `(ε₁, ε₂) = (0, 0)`. -/
theorem norm_linSysHypergrad_sub_le {F f : U → V → ℝ} {H : V ≃L[ℝ] V} {s : Set V} {x : U}
    {yStar yEps q : V} {ε₁ ε₂ : ℝ} {L_Fx L_Fy L_Hyy L_Hyx : ℝ≥0}
    (hH : (H : V →L[ℝ] V) = hessYY f x yStar)
    (hyStar_mem : yStar ∈ s) (hyEps_mem : yEps ∈ s)
    (hy : ‖yStar - yEps‖ ≤ ε₁)
    (hq : ‖hessYY f x yEps q - partialGradY F x yEps‖ ≤ ε₂)
    (hFx : LipschitzOnWith L_Fx (partialGradX F x) s)
    (hFy : LipschitzOnWith L_Fy (partialGradY F x) s)
    (hHyy : LipschitzOnWith L_Hyy (hessYY f x) s)
    (hHyx : LipschitzOnWith L_Hyx (hessYX f x) s) :
    ‖linSysHypergrad F f x yEps q -
        implicitTotalHypergrad F f (H.symm : V →L[ℝ] V) x yStar‖ ≤
      (L_Fx : ℝ) * ε₁ + (L_Hyx : ℝ) * ε₁ * ‖q‖ +
        ‖hessYX f x yStar‖ * ‖(H.symm : V →L[ℝ] V)‖ *
          ((L_Hyy : ℝ) * ε₁ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁) := by
  have hy' : ‖yEps - yStar‖ ≤ ε₁ := by rwa [norm_sub_rev]
  have hFx_le : ‖partialGradX F x yEps - partialGradX F x yStar‖ ≤
      (L_Fx : ℝ) * ‖yEps - yStar‖ := by
    simpa only [dist_eq_norm] using hFx.dist_le_mul yEps hyEps_mem yStar hyStar_mem
  have hHyx_le : ‖hessYX f x yEps - hessYX f x yStar‖ ≤
      (L_Hyx : ℝ) * ‖yEps - yStar‖ := by
    simpa only [dist_eq_norm] using hHyx.dist_le_mul yEps hyEps_mem yStar hyStar_mem
  let qStar : V := H.symm (partialGradY F x yStar)
  have hq_err : ‖q - qStar‖ ≤
      ‖(H.symm : V →L[ℝ] V)‖ * ((L_Hyy : ℝ) * ε₁ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁) :=
    norm_linSysSol_sub_le hH hyStar_mem hyEps_mem hy hq hFy hHyy
  have hsplit :
      linSysHypergrad F f x yEps q -
          implicitTotalHypergrad F f (H.symm : V →L[ℝ] V) x yStar =
        (partialGradX F x yEps - partialGradX F x yStar) -
          (((hessYX f x yEps - hessYX f x yStar).adjoint q) +
            (hessYX f x yStar).adjoint (q - qStar)) := by
    rw [linSysHypergrad_def, implicitTotalHypergrad_apply]
    simp only [qStar, ContinuousLinearEquiv.coe_coe, map_sub, sub_apply]
    abel
  rw [hsplit]
  calc
    ‖(partialGradX F x yEps - partialGradX F x yStar) -
        (((hessYX f x yEps - hessYX f x yStar).adjoint q) +
          (hessYX f x yStar).adjoint (q - qStar))‖
      ≤ ‖partialGradX F x yEps - partialGradX F x yStar‖ +
          (‖(hessYX f x yEps - hessYX f x yStar).adjoint q‖ +
            ‖(hessYX f x yStar).adjoint (q - qStar)‖) :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (L_Fx : ℝ) * ‖yEps - yStar‖ +
          (‖(hessYX f x yEps - hessYX f x yStar).adjoint‖ * ‖q‖ +
            ‖(hessYX f x yStar).adjoint‖ * ‖q - qStar‖) := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ = (L_Fx : ℝ) * ‖yEps - yStar‖ +
          (‖hessYX f x yEps - hessYX f x yStar‖ * ‖q‖ +
            ‖hessYX f x yStar‖ * ‖q - qStar‖) := by
        simp only [LinearIsometryEquiv.norm_map]
    _ ≤ (L_Fx : ℝ) * ε₁ +
          (((L_Hyx : ℝ) * ‖yEps - yStar‖) * ‖q‖ +
            ‖hessYX f x yStar‖ *
              (‖(H.symm : V →L[ℝ] V)‖ * ((L_Hyy : ℝ) * ε₁ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁))) := by
        gcongr
    _ ≤ (L_Fx : ℝ) * ε₁ +
          (((L_Hyx : ℝ) * ε₁) * ‖q‖ +
            ‖hessYX f x yStar‖ *
              (‖(H.symm : V →L[ℝ] V)‖ * ((L_Hyy : ℝ) * ε₁ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁))) := by
        gcongr
    _ = (L_Fx : ℝ) * ε₁ + (L_Hyx : ℝ) * ε₁ * ‖q‖ +
          ‖hessYX f x yStar‖ * ‖(H.symm : V →L[ℝ] V)‖ *
            ((L_Hyy : ℝ) * ε₁ * ‖q‖ + ε₂ + (L_Fy : ℝ) * ε₁) := by ring

/-- Asymptotic convergence of the inexact linear-system implicit hypergradient estimator: as the
lower-level optimization and linear-system residual tolerances `ε k` tend to `0`, the sequence of
approximate gradients `linSysHypergrad F f x (yEps k) (q k)` converges to the exact implicit
total hypergradient without requiring an a priori boundedness assumption on `q k`. -/
theorem tendsto_linSysHypergrad {F f : U → V → ℝ} {H : V ≃L[ℝ] V} {x : U} {yStar : V}
    {yEps q : ℕ → V} {ε : ℕ → ℝ}
    (hH : (H : V →L[ℝ] V) = hessYY f x yStar)
    (hFx : ContinuousAt (partialGradX F x) yStar)
    (hFy : ContinuousAt (partialGradY F x) yStar)
    (hHyy : ContinuousAt (hessYY f x) yStar)
    (hHyx : ContinuousAt (hessYX f x) yStar)
    (hε : Tendsto ε atTop (𝓝 0))
    (hy : ∀ k, ‖yStar - yEps k‖ ≤ ε k)
    (hq : ∀ k, ‖hessYY f x (yEps k) (q k) - partialGradY F x (yEps k)‖ ≤ ε k) :
    Tendsto (fun k ↦ linSysHypergrad F f x (yEps k) (q k)) atTop
      (𝓝 (implicitTotalHypergrad F f (H.symm : V →L[ℝ] V) x yStar)) := by
  have hy_tendsto : Tendsto yEps atTop (𝓝 yStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by rw [norm_sub_rev]; exact hy k) hε
  let qStar : V := H.symm (partialGradY F x yStar)
  let Δ : ℕ → V →L[ℝ] V := fun k ↦ hessYY f x yStar - hessYY f x (yEps k)
  let r : ℕ → V := fun k ↦ hessYY f x (yEps k) (q k) - partialGradY F x (yEps k)
  let δg : ℕ → V := fun k ↦ partialGradY F x (yEps k) - partialGradY F x yStar
  have hΔ_zero : Tendsto (fun k ↦ ‖Δ k‖) atTop (𝓝 0) := by
    have hcont := hHyy.tendsto.comp hy_tendsto
    simpa [Δ, norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hcont
  have hr_zero : Tendsto (fun k ↦ ‖r k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hq hε
  have hδg_zero : Tendsto (fun k ↦ ‖δg k‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hFy.tendsto.comp hy_tendsto)
  have hsmall : ∀ᶠ k in atTop, ‖(H.symm : V →L[ℝ] V)‖ * ‖Δ k‖ ≤ (1 : ℝ) / 2 := by
    have ht : Tendsto (fun k ↦ ‖(H.symm : V →L[ℝ] V)‖ * ‖Δ k‖) atTop (𝓝 0) := by
      simpa using hΔ_zero.const_mul ‖(H.symm : V →L[ℝ] V)‖
    exact (tendsto_order.mp ht).2 ((1 : ℝ) / 2) (by norm_num) |>.mono fun _ hk ↦ hk.le
  have hq_sub_zero : Tendsto (fun k ↦ ‖q k - qStar‖) atTop (𝓝 0) := by
    let B : ℕ → ℝ := fun k ↦
      2 * ‖(H.symm : V →L[ℝ] V)‖ * (‖Δ k‖ * ‖qStar‖ + ‖r k‖ + ‖δg k‖)
    have hB : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖Δ k‖ * ‖qStar‖ + ‖r k‖ + ‖δg k‖) atTop (𝓝 0) := by
        simpa using ((hΔ_zero.mul_const ‖qStar‖).add hr_zero).add hδg_zero
      simpa [B] using h1.const_mul (2 * ‖(H.symm : V →L[ℝ] V)‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hsmall.mono fun k hk ↦ ?_) hB
    have hident : H (q k - qStar) = Δ k (q k - qStar) + Δ k qStar + r k + δg k := by
      rw [map_sub, show H qStar = partialGradY F x yStar from H.apply_symm_apply _,
        ← ContinuousLinearEquiv.coe_coe, hH]
      simp only [Δ, r, δg, map_sub, sub_apply]
      abel
    have hnorm_H : ‖H (q k - qStar)‖ ≤
        ‖Δ k‖ * ‖q k - qStar‖ + ‖Δ k‖ * ‖qStar‖ + ‖r k‖ + ‖δg k‖ := by
      rw [hident]
      calc
        ‖Δ k (q k - qStar) + Δ k qStar + r k + δg k‖
          ≤ ((‖Δ k (q k - qStar)‖ + ‖Δ k qStar‖) + ‖r k‖) + ‖δg k‖ :=
            (norm_add_le _ _).trans <| add_le_add_left
              ((norm_add_le _ _).trans <| add_le_add_left (norm_add_le _ _) _) _
        _ ≤ ‖Δ k‖ * ‖q k - qStar‖ + ‖Δ k‖ * ‖qStar‖ + ‖r k‖ + ‖δg k‖ := by
            gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    have hstep : ‖q k - qStar‖ ≤
        ‖(H.symm : V →L[ℝ] V)‖ *
          (‖Δ k‖ * ‖q k - qStar‖ + ‖Δ k‖ * ‖qStar‖ + ‖r k‖ + ‖δg k‖) := by
      calc
        ‖q k - qStar‖ = ‖(H.symm : V →L[ℝ] V) (H (q k - qStar))‖ := by
          rw [ContinuousLinearEquiv.coe_coe, H.symm_apply_apply]
        _ ≤ ‖(H.symm : V →L[ℝ] V)‖ * ‖H (q k - qStar)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by gcongr
    have hhalf : (‖(H.symm : V →L[ℝ] V)‖ * ‖Δ k‖) * ‖q k - qStar‖ ≤
        ((1 : ℝ) / 2) * ‖q k - qStar‖ :=
      mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    linarith [B]
  have hprod_tendsto : Tendsto (fun k ↦ (hessYX f x (yEps k)).adjoint (q k)) atTop
      (𝓝 ((hessYX f x yStar).adjoint qStar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hA_zero : Tendsto (fun k ↦ ‖hessYX f x (yEps k) - hessYX f x yStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hHyx.tendsto.comp hy_tendsto)
    let C : ℕ → ℝ := fun k ↦
      ‖hessYX f x (yEps k) - hessYX f x yStar‖ * ‖q k - qStar‖ +
        ‖hessYX f x (yEps k) - hessYX f x yStar‖ * ‖qStar‖ +
        ‖hessYX f x yStar‖ * ‖q k - qStar‖
    have hC : Tendsto C atTop (𝓝 0) := by
      simpa [C] using ((hA_zero.mul hq_sub_zero).add (hA_zero.mul_const ‖qStar‖)).add
        (hq_sub_zero.const_mul ‖hessYX f x yStar‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hC
    have hsplit_adj :
        (hessYX f x (yEps k)).adjoint (q k) - (hessYX f x yStar).adjoint qStar =
          (hessYX f x (yEps k) - hessYX f x yStar).adjoint (q k - qStar) +
            (hessYX f x (yEps k) - hessYX f x yStar).adjoint qStar +
            (hessYX f x yStar).adjoint (q k - qStar) := by
      simp only [map_sub, sub_apply]; abel
    rw [hsplit_adj]
    calc
      ‖(hessYX f x (yEps k) - hessYX f x yStar).adjoint (q k - qStar) +
          (hessYX f x (yEps k) - hessYX f x yStar).adjoint qStar +
          (hessYX f x yStar).adjoint (q k - qStar)‖
        ≤ (‖(hessYX f x (yEps k) - hessYX f x yStar).adjoint (q k - qStar)‖ +
            ‖(hessYX f x (yEps k) - hessYX f x yStar).adjoint qStar‖) +
            ‖(hessYX f x yStar).adjoint (q k - qStar)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ‖(hessYX f x (yEps k) - hessYX f x yStar).adjoint‖ * ‖q k - qStar‖ +
            ‖(hessYX f x (yEps k) - hessYX f x yStar).adjoint‖ * ‖qStar‖ +
            ‖(hessYX f x yStar).adjoint‖ * ‖q k - qStar‖ := by
          gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ = C k := by simp only [C, LinearIsometryEquiv.norm_map]
  have hFx_tendsto : Tendsto (fun k ↦ partialGradX F x (yEps k)) atTop
      (𝓝 (partialGradX F x yStar)) :=
    hFx.tendsto.comp hy_tendsto
  rw [implicitTotalHypergrad_apply]
  exact (hFx_tendsto.sub hprod_tendsto).congr fun k ↦
    (linSysHypergrad_def F f x (yEps k) (q k)).symm

end LinearSystemImplicitGrad

end Papers.arxiv_2101_11517
