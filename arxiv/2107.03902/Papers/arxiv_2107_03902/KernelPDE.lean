module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.Defs
public import Papers.arxiv_2107_03902.MovingPlanes
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fundamental Solution PDE Identity and Gradient Bounds for $K_\beta$

This module defines the classical anisotropic elliptic PDE solution predicate
`IsAnisotropicPDESolution` and establishes the analytical properties of the Neumann Green's
function `greenKernelK` from Yating Niu, *Liouville type theorem of integral equation with
anisotropic structure* (`arXiv:2107.03902v2`), under standard Lean axioms:

- `IsAnisotropicPDESolution`: $C^2(\overline{\mathbb{R}^d_+})$ solution predicate for
  $\Delta u + \frac{\beta}{y_d} \partial_{y_d} u + F = 0$ in $\mathbb{R}^d_+$ with Neumann
  boundary condition $\partial_{y_d} u = 0$ on $\partial \mathbb{R}^d_+$.
- First and second Fréchet differentiability of $y \mapsto K_\beta(x, y)$ on
  $\mathbb{R}^d_+ \setminus \{x\}$ and continuity of $K_\beta$ and $D_y K_\beta$ up to
  $\partial \mathbb{R}^d_+ \setminus \{x\}$.
- Exact fundamental solution identity `laplacian_add_anisotropic_greenKernelK`:
  $\Delta_y K_\beta(x, y) + \frac{\beta}{y_d} \partial_{y_d} K_\beta(x, y) = 0$ for
  $x, y \in \mathbb{R}^d_+$ with $x \ne y$, proved via an exact 1D $\tau$-total derivative.
- Global weighted gradient estimate `norm_greenKernelDeriv_mul_rpow_le`:
  $y_d^\beta \|D_y K_\beta(x, y)\| \le C_{d,\beta} \|x - y\|^{1 - d}$.
- Exact local singularity rescaling `tendsto_rpow_mul_fderiv_greenKernelK_rescaled`:
  $\varepsilon^{d-1} D_y K_\beta(x, x + \varepsilon z) \to
  -(d \, \mathrm{vol}(B_1(0)))^{-1} x_d^{-\beta} \|z\|^{-d} \langle z, \cdot \rangle$.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped Laplacian InnerProductSpace

variable {d : ℕ}

/-! ### Section 1: Anisotropic Elliptic PDE Predicate and Domain Geometry -/

/-- Classical $C^2(\overline{\mathbb{R}^d_+})$ solution predicate for the anisotropic elliptic PDE
$\Delta u + \frac{\beta}{y_d} \partial_{y_d} u + F = 0$ in $\mathbb{R}^d_+$ with homogeneous
Neumann boundary condition $\partial_{y_d} u = 0$ on $\partial \mathbb{R}^d_+$. -/
def IsAnisotropicPDESolution [NeZero d] (β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (closedUpperHalfSpace d) ∧
    (∀ y ∈ upperHalfSpace d,
      Laplacian.laplacian u y +
        β / y (lastIdx d) * fderiv ℝ u y (EuclideanSpace.single (lastIdx d) 1) + F y = 0) ∧
    (∀ y ∈ boundaryUpperHalfSpace d,
      fderivWithin ℝ u (closedUpperHalfSpace d) y (EuclideanSpace.single (lastIdx d) 1) = 0)

theorem isAnisotropicPDESolution_def [NeZero d] (β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAnisotropicPDESolution β F u =
      (ContDiffOn ℝ 2 u (closedUpperHalfSpace d) ∧
        (∀ y ∈ upperHalfSpace d,
          Laplacian.laplacian u y +
            β / y (lastIdx d) * fderiv ℝ u y (EuclideanSpace.single (lastIdx d) 1) + F y = 0) ∧
        (∀ y ∈ boundaryUpperHalfSpace d,
          fderivWithin ℝ u (closedUpperHalfSpace d) y
            (EuclideanSpace.single (lastIdx d) 1) = 0)) := by
  rfl

@[simp]
theorem isAnisotropicPDESolution_iff [NeZero d] (β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAnisotropicPDESolution β F u ↔
      ContDiffOn ℝ 2 u (closedUpperHalfSpace d) ∧
        (∀ y ∈ upperHalfSpace d,
          Laplacian.laplacian u y +
            β / y (lastIdx d) * fderiv ℝ u y (EuclideanSpace.single (lastIdx d) 1) + F y = 0) ∧
        (∀ y ∈ boundaryUpperHalfSpace d,
          fderivWithin ℝ u (closedUpperHalfSpace d) y
            (EuclideanSpace.single (lastIdx d) 1) = 0) := by
  exact Iff.rfl

theorem norm_euclideanSingle_one (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hj; simp [EuclideanSpace.single, hj]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

theorem uniqueDiffOn_closedUpperHalfSpace [NeZero d] :
    UniqueDiffOn ℝ (closedUpperHalfSpace d) := by
  refine uniqueDiffOn_convex (fun x hx y hy a b ha hb _ ↦ ?_)
    ⟨EuclideanSpace.single (lastIdx d) 1, ?_⟩
  · rw [mem_closedUpperHalfSpace_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  · apply interior_maximal upperHalfSpace_subset_closedUpperHalfSpace isOpen_upperHalfSpace
    rw [mem_upperHalfSpace_iff]
    change (EuclideanSpace.single (lastIdx d) (1 : ℝ)) (lastIdx d) > 0
    simp [EuclideanSpace.single]

/-! ### Section 2: First and Second Derivatives of `greenKernelK` -/

private noncomputable def greenQuad [NeZero d] (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  ‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ

private theorem greenQuad_eq [NeZero d] (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    greenQuad x y τ = ‖x - y‖ ^ 2 + 4 * x (lastIdx d) * y (lastIdx d) * τ := by
  unfold greenQuad
  have h := norm_sub_vertReflect_sq_sub_norm_sub_sq x y
  rw [show ‖x - vertReflect y‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * x (lastIdx d) * y (lastIdx d) by linarith]
  ring

private theorem greenQuad_ge_norm_sub_sq [NeZero d] {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedUpperHalfSpace d) (hy : y ∈ closedUpperHalfSpace d)
    {τ : ℝ} (hτ0 : 0 ≤ τ) : ‖x - y‖ ^ 2 ≤ greenQuad x y τ := by
  rw [greenQuad_eq]
  have hx' := mem_closedUpperHalfSpace_iff.mp hx; have hy' := mem_closedUpperHalfSpace_iff.mp hy
  have : 0 ≤ 4 * x (lastIdx d) * y (lastIdx d) * τ := by positivity
  linarith

private theorem greenQuad_pos [NeZero d] {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedUpperHalfSpace d) (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y)
    {τ : ℝ} (hτ0 : 0 ≤ τ) : 0 < greenQuad x y τ :=
  lt_of_lt_of_le (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)) (greenQuad_ge_norm_sub_sq hx hy hτ0)

private noncomputable def greenQuadGrad [NeZero d] (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ) • (y - x) + (4 * x (lastIdx d) * τ) • EuclideanSpace.single (lastIdx d) 1

private theorem inner_single_lastIdx [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single (lastIdx d) (1 : ℝ), v⟫_ℝ = v (lastIdx d) := by
  rw [EuclideanSpace.inner_single_left]; simp

private theorem hasFDerivAt_greenQuad [NeZero d] (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    HasFDerivAt (fun y' ↦ greenQuad x y' τ) (innerSL ℝ (greenQuadGrad x y τ)) y := by
  have h1' : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ ‖x - y'‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - x)) y :=
    ((TauCeti.hasFDerivAt_norm_sq_sub x y).congr_fderiv
      (by ext v; simp [two_smul])).congr_of_eventuallyEq
      (Eventually.of_forall fun y' ↦ by dsimp only; rw [norm_sub_rev])
  have h2 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ 4 * x (lastIdx d) * y' (lastIdx d) * τ)
      ((4 * x (lastIdx d) * τ) • innerSL ℝ (EuclideanSpace.single (lastIdx d) 1)) y := by
    have hproj : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ y' (lastIdx d))
        (innerSL ℝ (EuclideanSpace.single (lastIdx d) (1 : ℝ))) y :=
      (innerSL ℝ (EuclideanSpace.single (lastIdx d) (1 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun y' ↦ by simp [inner_single_lastIdx])
    exact (hproj.const_mul (4 * x (lastIdx d) * τ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  refine ((h1'.add h2).congr_fderiv (by ext v; simp [greenQuadGrad])).congr_of_eventuallyEq
    (Eventually.of_forall fun y' ↦ greenQuad_eq x y' τ)

private theorem norm_greenQuadGrad_sq [NeZero d] (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ‖greenQuadGrad x y τ‖ ^ 2 =
      4 * greenQuad x y τ - 16 * (x (lastIdx d)) ^ 2 * τ * (1 - τ) := by
  unfold greenQuadGrad
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_euclideanSingle_one, mul_one, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, inner_single_lastIdx, PiLp.sub_apply, norm_sub_rev y x, greenQuad_eq,
    Real.norm_eq_abs, sq_abs]
  ring

private theorem hasFDerivAt_greenQuad_rpow [NeZero d] {α : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUpperHalfSpace d)
    (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    HasFDerivAt (fun y' ↦ (greenQuad x y' τ) ^ (-α))
      ((-α * (greenQuad x y τ) ^ (-α - 1)) • innerSL ℝ (greenQuadGrad x y τ)) y := by
  have hW : 0 < greenQuad x y τ := greenQuad_pos hx hy hxy hτ0
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * (greenQuad x y τ) ^ (-α - 1))
      (greenQuad x y τ) := by
    simpa using Real.hasDerivAt_rpow_const (p := -α) (x := greenQuad x y τ) (Or.inl hW.ne')
  exact hrpow.comp_hasFDerivAt y (hasFDerivAt_greenQuad x y τ)

private theorem hasFDerivAt_greenQuadGrad [NeZero d] (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    HasFDerivAt (fun y' ↦ greenQuadGrad x y' τ) ((2 : ℝ) • ContinuousLinearMap.id ℝ _) y := by
  unfold greenQuadGrad
  simpa using (((hasFDerivAt_id y).sub_const x).const_smul (2 : ℝ)).add_const
    ((4 * x (lastIdx d) * τ) • EuclideanSpace.single (lastIdx d) (1 : ℝ))

private noncomputable def greenKernDerivIntegrand [NeZero d] (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  let α : ℝ := ((d : ℝ) + β - 2) / 2
  ((-α * (greenQuad x y τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1)) •
    innerSL ℝ (greenQuadGrad x y τ))

private noncomputable def greenKernHessIntegrand [NeZero d] (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  let α : ℝ := ((d : ℝ) + β - 2) / 2
  let w : ℝ := (τ * (1 - τ)) ^ (β / 2 - 1)
  let I : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
  (α * (α + 1) * (greenQuad x y τ) ^ (-α - 2) * w) •
      (innerSL ℝ (greenQuadGrad x y τ)).smulRight (innerSL ℝ (greenQuadGrad x y τ)) +
    (-2 * α * (greenQuad x y τ) ^ (-α - 1) * w) • I

private theorem hasFDerivAt_greenKernDerivIntegrand [NeZero d] {β : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUpperHalfSpace d)
    (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    HasFDerivAt (fun y' ↦ greenKernDerivIntegrand β x y' τ)
      (greenKernHessIntegrand β x y τ) y := by
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  set w : ℝ := (τ * (1 - τ)) ^ (β / 2 - 1)
  have hW : 0 < greenQuad x y τ := greenQuad_pos hx hy hxy hτ0
  have h1 : HasFDerivAt (fun y' ↦ -α * (greenQuad x y' τ) ^ (-α - 1) * w)
      ((α * (α + 1) * (greenQuad x y τ) ^ (-α - 2) * w) •
        innerSL ℝ (greenQuadGrad x y τ)) y := by
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-α - 1))
        ((-α - 1) * (greenQuad x y τ) ^ (-α - 1 - 1)) (greenQuad x y τ) :=
      Real.hasDerivAt_rpow_const (p := -α - 1) (x := greenQuad x y τ) (Or.inl hW.ne')
    have hmul := ((hrpow.comp_hasFDerivAt y (hasFDerivAt_greenQuad x y τ)).const_mul
      (-α)).mul_const w
    refine hmul.congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [show (-α - 1 - 1 : ℝ) = -α - 2 by ring]; ring
  have h2 : HasFDerivAt (fun y' ↦ innerSL ℝ (greenQuadGrad x y' τ))
      ((2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) y := by
    let I : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
    refine (I.hasFDerivAt.comp y (hasFDerivAt_greenQuadGrad x y τ)).congr_fderiv ?_
    ext v u; simp [I]
  refine (h1.smul h2).congr_fderiv ?_
  ext v u
  simp only [greenKernHessIntegrand, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, innerSL_apply_apply]; ring

private theorem betaWeight_integrable {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun τ : ℝ ↦ (τ * (1 - τ)) ^ (β / 2 - 1)) (Ioo (0 : ℝ) 1) volume :=
  ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := β / 2) (b := β / 2)).mpr
    ⟨by linarith, by linarith⟩).congr_fun
    (fun τ hτ ↦ by rw [Real.mul_rpow hτ.1.le (sub_nonneg.mpr hτ.2.le)]) measurableSet_Ioo

/-- The Fréchet derivative $D_y K_\beta(x, y)$ of the Green's kernel as a parametric integral over
$\tau \in (0, 1)$, defined continuously on $\overline{\mathbb{R}^d_+} \setminus \{x\}$. -/
noncomputable def greenKernelDeriv [NeZero d] (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  greenConstD d β • ∫ τ in Ioo (0 : ℝ) 1,
    ((-(((d : ℝ) + β - 2) / 2) *
      (‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ) ^ (-(((d : ℝ) + β - 2) / 2) - 1) *
      (τ * (1 - τ)) ^ (β / 2 - 1)) •
      innerSL ℝ ((2 : ℝ) • (y - x) +
        (4 * x (lastIdx d) * τ) • EuclideanSpace.single (lastIdx d) 1))

private theorem greenKernelDeriv_eq_integral [NeZero d] (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    greenKernelDeriv β x y =
      greenConstD d β • ∫ τ in Ioo (0 : ℝ) 1, greenKernDerivIntegrand β x y τ :=
  rfl

private theorem norm_smulRight_innerSL_le (v : EuclideanSpace ℝ (Fin d)) :
    ‖(innerSL ℝ v).smulRight (innerSL ℝ v)‖ ≤ ‖v‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun w ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, innerSL_apply_apply, innerSL_apply_norm,
    Real.norm_eq_abs]
  have hle := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v w) (norm_nonneg v)
  linarith

private theorem rpow_bound_between {a b t p : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    t ^ p ≤ max (a ^ p) (b ^ p) := by
  rcases le_or_gt p 0 with hp | hp
  · exact (Real.rpow_le_rpow_of_nonpos ha hat hp).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow (lt_of_lt_of_le ha hat).le htb hp.le).trans (le_max_right _ _)

private theorem greenQuad_bounds_on_ball [NeZero d] {x y y' : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hx : x ∈ closedUpperHalfSpace d) (hy' : y' ∈ closedUpperHalfSpace d)
    (hdist : ‖y' - y‖ ≤ r) (hr1 : r ≤ ‖x - y‖ / 2) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    r ^ 2 ≤ greenQuad x y' τ ∧
      greenQuad x y' τ ≤ (‖x - y‖ + r) ^ 2 + 4 * ‖x‖ * (‖y‖ + r) ∧
      ‖greenQuadGrad x y' τ‖ ≤ 2 * (‖x - y‖ + r) + 4 * |x (lastIdx d)| := by
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) hdist
  have hnorm_ge : r ≤ ‖x - y'‖ := by
    have : ‖x - y‖ ≤ ‖x - y'‖ + ‖y' - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y') (y' - y)
    linarith
  have hnorm_le : ‖y' - x‖ ≤ ‖x - y‖ + r := by
    have : ‖y' - x‖ ≤ ‖y' - y‖ + ‖y - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y' - y) (y - x)
    rw [norm_sub_rev y x] at this; linarith
  have hy'_norm : ‖y'‖ ≤ ‖y‖ + r := by
    have : ‖y'‖ ≤ ‖y' - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (y' - y) y
    linarith
  refine ⟨by have := greenQuad_ge_norm_sub_sq hx hy' hτ.1.le; nlinarith, ?_, ?_⟩
  · rw [greenQuad_eq]
    have hx_le : x (lastIdx d) ≤ ‖x‖ :=
      (le_abs_self _).trans (by simpa using PiLp.norm_apply_le x (lastIdx d))
    have hy'_le : y' (lastIdx d) ≤ ‖y'‖ :=
      (le_abs_self _).trans (by simpa using PiLp.norm_apply_le y' (lastIdx d))
    have hsq : ‖x - y'‖ ^ 2 ≤ (‖x - y‖ + r) ^ 2 := by
      rw [norm_sub_rev]; nlinarith [norm_nonneg (y' - x)]
    have hxd := mem_closedUpperHalfSpace_iff.mp hx; have hyd := mem_closedUpperHalfSpace_iff.mp hy'
    have hxy_prod := mul_le_mul hx_le (hy'_le.trans hy'_norm) hyd (norm_nonneg x)
    nlinarith [hτ.2, hxy_prod, mul_nonneg hxd hyd]
  · unfold greenQuadGrad
    have h4τ : |4 * x (lastIdx d) * τ| ≤ 4 * |x (lastIdx d)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4), abs_of_nonneg hτ.1.le]
      nlinarith [hτ.2, abs_nonneg (x (lastIdx d))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      norm_euclideanSingle_one, mul_one]; linarith

private theorem norm_greenKernDerivIntegrand_le [NeZero d] {β : ℝ}
    {x y' : EuclideanSpace ℝ (Fin d)} {r B G τ : ℝ} (hr : 0 < r)
    (hW_ge : r ^ 2 ≤ greenQuad x y' τ) (hW_le : greenQuad x y' τ ≤ B)
    (hgrad_le : ‖greenQuadGrad x y' τ‖ ≤ G) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    let α : ℝ := ((d : ℝ) + β - 2) / 2
    ‖greenKernDerivIntegrand β x y' τ‖ ≤
      (|α| * max ((r ^ 2) ^ (-α - 1)) (B ^ (-α - 1)) * G) * (τ * (1 - τ)) ^ (β / 2 - 1) := by
  intro α
  have hW_pos := lt_of_lt_of_le (sq_pos_of_pos hr) hW_ge
  have hw_nn : 0 ≤ (τ * (1 - τ)) ^ (β / 2 - 1) :=
    Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _
  unfold greenKernDerivIntegrand
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (Real.rpow_nonneg hW_pos.le _), abs_of_nonneg hw_nn, innerSL_apply_norm]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_bound_between (p := -α - 1) (sq_pos_of_pos hr) hW_ge hW_le) (abs_nonneg α))
      hgrad_le (norm_nonneg _) (by positivity)) hw_nn
  linarith

private theorem norm_greenKernHessIntegrand_le [NeZero d] {β : ℝ}
    {x y' : EuclideanSpace ℝ (Fin d)} {r B G τ : ℝ} (hr : 0 < r)
    (hW_ge : r ^ 2 ≤ greenQuad x y' τ) (hW_le : greenQuad x y' τ ≤ B)
    (hgrad_le : ‖greenQuadGrad x y' τ‖ ≤ G) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    let α : ℝ := ((d : ℝ) + β - 2) / 2
    let I : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
    ‖greenKernHessIntegrand β x y' τ‖ ≤
      (|α * (α + 1)| * max ((r ^ 2) ^ (-α - 2)) (B ^ (-α - 2)) * G ^ 2 +
        |-2 * α| * max ((r ^ 2) ^ (-α - 1)) (B ^ (-α - 1)) * ‖I‖) *
        (τ * (1 - τ)) ^ (β / 2 - 1) := by
  intro α I
  have hW_pos := lt_of_lt_of_le (sq_pos_of_pos hr) hW_ge
  have hw_nn : 0 ≤ (τ * (1 - τ)) ^ (β / 2 - 1) :=
    Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _
  have hsr : ‖(innerSL ℝ (greenQuadGrad x y' τ)).smulRight (innerSL ℝ (greenQuadGrad x y' τ))‖ ≤
      G ^ 2 :=
    (norm_smulRight_innerSL_le _).trans
      (sq_le_sq' (by linarith [norm_nonneg (greenQuadGrad x y' τ)]) hgrad_le)
  have h1_le : ‖(α * (α + 1) * (greenQuad x y' τ) ^ (-α - 2) * (τ * (1 - τ)) ^ (β / 2 - 1)) •
      (innerSL ℝ (greenQuadGrad x y' τ)).smulRight (innerSL ℝ (greenQuadGrad x y' τ))‖ ≤
      (|α * (α + 1)| * max ((r ^ 2) ^ (-α - 2)) (B ^ (-α - 2)) * G ^ 2) *
        (τ * (1 - τ)) ^ (β / 2 - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hW_pos.le _), abs_of_nonneg hw_nn]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_bound_between (p := -α - 2) (sq_pos_of_pos hr) hW_ge hW_le) (abs_nonneg (α * (α + 1))))
      hsr (norm_nonneg _) (by positivity)) hw_nn
    linarith
  have h2_le : ‖(-2 * α * (greenQuad x y' τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1)) • I‖ ≤
      (|-2 * α| * max ((r ^ 2) ^ (-α - 1)) (B ^ (-α - 1)) * ‖I‖) *
        (τ * (1 - τ)) ^ (β / 2 - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hW_pos.le _), abs_of_nonneg hw_nn]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (rpow_bound_between (p := -α - 1) (sq_pos_of_pos hr) hW_ge hW_le)
        (abs_nonneg (-2 * α))) (norm_nonneg I)) hw_nn
    linarith
  unfold greenKernHessIntegrand
  exact (norm_add_le _ _).trans (by linarith)

private theorem continuousOn_greenQuad_τ [NeZero d] (x y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun τ ↦ greenQuad x y τ) (Ioo (0 : ℝ) 1) :=
  (((continuous_const.sub continuous_id).const_mul _).add
    (continuous_id.const_mul _)).continuousOn

private theorem continuousOn_betaWeight (β : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ (τ * (1 - τ)) ^ (β / 2 - 1)) (Ioo (0 : ℝ) 1) := fun _ hτ ↦
  ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
    (Or.inl (mul_pos hτ.1 (sub_pos.mpr hτ.2)).ne')).continuousWithinAt

private theorem continuousOn_innerSL_greenQuadGrad [NeZero d] (x y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun τ ↦ innerSL ℝ (greenQuadGrad x y τ)) (Ioo (0 : ℝ) 1) := by
  have hI : Continuous (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))) :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous
  refine hI.comp_continuousOn ?_
  unfold greenQuadGrad
  exact continuousOn_const.add
    ((continuousOn_const.mul continuousOn_id).smul continuousOn_const)

private theorem aestronglyMeasurable_greenQuad_rpow_weight [NeZero d] {α β : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUpperHalfSpace d)
    (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y) :
    AEStronglyMeasurable (fun τ ↦ (greenQuad x y τ) ^ (-α) * (τ * (1 - τ)) ^ (β / 2 - 1))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ContinuousOn.aestronglyMeasurable
    (fun τ hτ ↦ ((continuousOn_greenQuad_τ x y τ hτ).rpow_const
      (Or.inl (greenQuad_pos hx hy hxy hτ.1.le).ne')).mul (continuousOn_betaWeight β τ hτ))
    measurableSet_Ioo

private theorem integrableOn_greenQuad_rpow_weight [NeZero d] {p β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUpperHalfSpace d)
    (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y) :
    IntegrableOn (fun τ ↦ (greenQuad x y τ) ^ p * (τ * (1 - τ)) ^ (β / 2 - 1))
      (Ioo (0 : ℝ) 1) volume := by
  have hW_low : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  let C := max ((‖x - y‖ ^ 2) ^ p) ((‖x - vertReflect y‖ ^ 2) ^ p)
  have hmeas : AEStronglyMeasurable
      (fun τ ↦ (greenQuad x y τ) ^ p * (τ * (1 - τ)) ^ (β / 2 - 1))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (aestronglyMeasurable_greenQuad_rpow_weight (α := -p) (β := β) hx hy hxy).congr
      (Eventually.of_forall fun _ ↦ by rw [neg_neg])
  refine ((betaWeight_integrable hβ).const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hW_ge := greenQuad_ge_norm_sub_sq hx hy hτ.1.le
  have hW_le : greenQuad x y τ ≤ ‖x - vertReflect y‖ ^ 2 := by
    unfold greenQuad
    have hle : ‖x - y‖ ^ 2 ≤ ‖x - vertReflect y‖ ^ 2 := by
      have := norm_sub_le_norm_sub_vertReflect hx hy
      nlinarith [norm_nonneg (x - y), norm_nonneg (x - vertReflect y)]
    nlinarith [hτ.1, hτ.2]
  have hw_nn : 0 ≤ (τ * (1 - τ)) ^ (β / 2 - 1) :=
    Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hW_low hW_ge).le _) hw_nn)]
  exact mul_le_mul_of_nonneg_right (rpow_bound_between (p := p) hW_low hW_ge hW_le) hw_nn

private theorem aestronglyMeasurable_greenKernDerivIntegrand [NeZero d] {β : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUpperHalfSpace d)
    (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y) :
    AEStronglyMeasurable (greenKernDerivIntegrand β x y) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ContinuousOn.aestronglyMeasurable (fun τ hτ ↦
    ((continuousWithinAt_const.mul ((continuousOn_greenQuad_τ x y τ hτ).rpow_const
      (Or.inl (greenQuad_pos hx hy hxy hτ.1.le).ne'))).mul (continuousOn_betaWeight β τ hτ)).smul
      (continuousOn_innerSL_greenQuadGrad x y τ hτ)) measurableSet_Ioo

private theorem aestronglyMeasurable_greenKernHessIntegrand [NeZero d] {β : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUpperHalfSpace d)
    (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y) :
    AEStronglyMeasurable (greenKernHessIntegrand β x y) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ContinuousOn.aestronglyMeasurable (fun τ hτ ↦ ?_) measurableSet_Ioo
  have hW := (greenQuad_pos hx hy hxy hτ.1.le).ne'
  have hWc := continuousOn_greenQuad_τ x y τ hτ
  have hwc := continuousOn_betaWeight β τ hτ
  have hgrad := continuousOn_innerSL_greenQuadGrad x y τ hτ
  let S := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hsr := (S.continuous.continuousAt.comp_continuousWithinAt hgrad).clm_apply hgrad
  exact (((continuousWithinAt_const.mul (hWc.rpow_const (Or.inl hW))).mul hwc).smul hsr).add
    (((continuousWithinAt_const.mul (hWc.rpow_const (Or.inl hW))).mul hwc).smul
      continuousWithinAt_const)

private theorem ball_subset_closedUpperHalfSpace_ne [NeZero d] {x y y' : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ upperHalfSpace d) (hxy : x ≠ y)
    (hy' : y' ∈ ball y (min (‖x - y‖ / 2) (y (lastIdx d) / 2))) :
    y' ∈ closedUpperHalfSpace d ∧ x ≠ y' := by
  set r : ℝ := min (‖x - y‖ / 2) (y (lastIdx d) / 2)
  have hdist : ‖y' - y‖ < r := by simpa [dist_eq_norm] using hy'
  have hy'_d : 0 ≤ y' (lastIdx d) := by
    have hcoord : |y' (lastIdx d) - y (lastIdx d)| ≤ ‖y' - y‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y' - y) (lastIdx d)
    have hmin : r ≤ y (lastIdx d) / 2 := min_le_right _ _
    linarith [(abs_le.mp hcoord).1, mem_upperHalfSpace_iff.mp hy]
  refine ⟨mem_closedUpperHalfSpace_iff.mpr hy'_d, fun h ↦ ?_⟩
  rw [← h] at hdist
  linarith [norm_sub_pos_iff.mpr hxy, min_le_left (‖x - y‖ / 2) (y (lastIdx d) / 2)]

private theorem integrableOn_greenKernDerivIntegrand [NeZero d] {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUpperHalfSpace d)
    (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y) :
    IntegrableOn (greenKernDerivIntegrand β x y) (Ioo (0 : ℝ) 1) volume := by
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  set r : ℝ := ‖x - y‖ / 2
  have hr_pos : 0 < r := half_pos (norm_sub_pos_iff.mpr hxy)
  let B := (‖x - y‖ + r) ^ 2 + 4 * ‖x‖ * (‖y‖ + r)
  let G := 2 * (‖x - y‖ + r) + 4 * |x (lastIdx d)|
  let M : ℝ := |α| * max ((r ^ 2) ^ (-α - 1)) (B ^ (-α - 1)) * G
  refine ((betaWeight_integrable hβ).const_mul M).mono'
    (aestronglyMeasurable_greenKernDerivIntegrand hx hy hxy) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  obtain ⟨hW_ge, hW_le, hgrad_le⟩ := greenQuad_bounds_on_ball hx hy
    (by rw [sub_self, norm_zero]; exact hr_pos.le) le_rfl hτ
  exact norm_greenKernDerivIntegrand_le hr_pos hW_ge hW_le hgrad_le hτ

private theorem integrableOn_greenKernHessIntegrand [NeZero d] {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUpperHalfSpace d)
    (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y) :
    IntegrableOn (greenKernHessIntegrand β x y) (Ioo (0 : ℝ) 1) volume := by
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  set r : ℝ := ‖x - y‖ / 2
  have hr_pos : 0 < r := half_pos (norm_sub_pos_iff.mpr hxy)
  let B := (‖x - y‖ + r) ^ 2 + 4 * ‖x‖ * (‖y‖ + r)
  let G := 2 * (‖x - y‖ + r) + 4 * |x (lastIdx d)|
  let I : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
  let M : ℝ := |α * (α + 1)| * max ((r ^ 2) ^ (-α - 2)) (B ^ (-α - 2)) * G ^ 2 +
      |-2 * α| * max ((r ^ 2) ^ (-α - 1)) (B ^ (-α - 1)) * ‖I‖
  refine ((betaWeight_integrable hβ).const_mul M).mono'
    (aestronglyMeasurable_greenKernHessIntegrand hx hy hxy) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  obtain ⟨hW_ge, hW_le, hgrad_le⟩ := greenQuad_bounds_on_ball hx hy
    (by rw [sub_self, norm_zero]; exact hr_pos.le) le_rfl hτ
  exact norm_greenKernHessIntegrand_le hr_pos hW_ge hW_le hgrad_le hτ

theorem hasFDerivAt_greenKernelK [NeZero d] {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d)
    (hy : y ∈ upperHalfSpace d) (hxy : x ≠ y) :
    HasFDerivAt (fun y' ↦ greenKernelK β x y') (greenKernelDeriv β x y) y := by
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  set r : ℝ := min (‖x - y‖ / 2) (y (lastIdx d) / 2)
  have hr_pos : 0 < r := lt_min (half_pos (norm_sub_pos_iff.mpr hxy))
    (half_pos (mem_upperHalfSpace_iff.mp hy))
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  have hy_cl := upperHalfSpace_subset_closedUpperHalfSpace hy
  let B := (‖x - y‖ + r) ^ 2 + 4 * ‖x‖ * (‖y‖ + r)
  let M : ℝ := |α| * max ((r ^ 2) ^ (-α - 1)) (B ^ (-α - 1)) *
      (2 * (‖x - y‖ + r) + 4 * |x (lastIdx d)|)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y' τ ↦ (greenQuad x y' τ) ^ (-α) * (τ * (1 - τ)) ^ (β / 2 - 1))
    (ball_mem_nhds y hr_pos)
    (by filter_upwards [ball_mem_nhds y hr_pos] with y' hy'
        obtain ⟨hy'_cl, hne⟩ := ball_subset_closedUpperHalfSpace_ne hy hxy hy'
        exact aestronglyMeasurable_greenQuad_rpow_weight (α := α) (β := β) hx_cl hy'_cl hne)
    (integrableOn_greenQuad_rpow_weight (p := -α) hβ hx_cl hy_cl hxy)
    (aestronglyMeasurable_greenKernDerivIntegrand (β := β) hx_cl hy_cl hxy)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ y' hy'
        obtain ⟨hy'_cl, _⟩ := ball_subset_closedUpperHalfSpace_ne hy hxy hy'
        have hdist : ‖y' - y‖ ≤ r := (by simpa [dist_eq_norm] using hy' : ‖y' - y‖ < r).le
        obtain ⟨hW_ge, hW_le, hgrad_le⟩ :=
          greenQuad_bounds_on_ball hx_cl hy'_cl hdist (min_le_left _ _) hτ
        exact norm_greenKernDerivIntegrand_le hr_pos hW_ge hW_le hgrad_le hτ)
    ((betaWeight_integrable hβ).const_mul M)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ y' hy'
        obtain ⟨hy'_cl, hne⟩ := ball_subset_closedUpperHalfSpace_ne hy hxy hy'
        refine ((hasFDerivAt_greenQuad_rpow (α := α) hx_cl hy'_cl hne hτ.1.le).mul_const
          ((τ * (1 - τ)) ^ (β / 2 - 1))).congr_fderiv ?_
        ext v; simp [greenKernDerivIntegrand]; ring)
  rw [greenKernelDeriv_eq_integral]
  exact (hmain.const_smul (greenConstD d β)).congr_of_eventuallyEq
    (Eventually.of_forall fun y' ↦ by simp [greenKernelK_def, greenQuad, α])

private theorem hasFDerivAt_greenKernelDeriv_aux [NeZero d] {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d)
    (hy : y ∈ upperHalfSpace d) (hxy : x ≠ y) :
    HasFDerivAt (fun y' ↦ greenKernelDeriv β x y')
      (greenConstD d β • ∫ τ in Ioo (0 : ℝ) 1, greenKernHessIntegrand β x y τ) y := by
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  set r : ℝ := min (‖x - y‖ / 2) (y (lastIdx d) / 2)
  have hr_pos : 0 < r := lt_min (half_pos (norm_sub_pos_iff.mpr hxy))
    (half_pos (mem_upperHalfSpace_iff.mp hy))
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  have hy_cl := upperHalfSpace_subset_closedUpperHalfSpace hy
  let B := (‖x - y‖ + r) ^ 2 + 4 * ‖x‖ * (‖y‖ + r)
  let G := 2 * (‖x - y‖ + r) + 4 * |x (lastIdx d)|
  let I : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
  let M : ℝ := |α * (α + 1)| * max ((r ^ 2) ^ (-α - 2)) (B ^ (-α - 2)) * G ^ 2 +
      |-2 * α| * max ((r ^ 2) ^ (-α - 1)) (B ^ (-α - 1)) * ‖I‖
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y hr_pos)
    (by filter_upwards [ball_mem_nhds y hr_pos] with y' hy'
        obtain ⟨hy'_cl, hne⟩ := ball_subset_closedUpperHalfSpace_ne hy hxy hy'
        exact aestronglyMeasurable_greenKernDerivIntegrand (β := β) hx_cl hy'_cl hne)
    (integrableOn_greenKernDerivIntegrand hβ hx_cl hy_cl hxy)
    (aestronglyMeasurable_greenKernHessIntegrand (β := β) hx_cl hy_cl hxy)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ y' hy'
        obtain ⟨hy'_cl, _⟩ := ball_subset_closedUpperHalfSpace_ne hy hxy hy'
        have hdist : ‖y' - y‖ ≤ r := (by simpa [dist_eq_norm] using hy' : ‖y' - y‖ < r).le
        obtain ⟨hW_ge, hW_le, hgrad_le⟩ :=
          greenQuad_bounds_on_ball hx_cl hy'_cl hdist (min_le_left _ _) hτ
        exact norm_greenKernHessIntegrand_le hr_pos hW_ge hW_le hgrad_le hτ)
    ((betaWeight_integrable hβ).const_mul M)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ y' hy'
        obtain ⟨hy'_cl, hne⟩ := ball_subset_closedUpperHalfSpace_ne hy hxy hy'
        exact hasFDerivAt_greenKernDerivIntegrand hx_cl hy'_cl hne hτ.1.le)
  exact (hmain.const_smul (greenConstD d β)).congr_of_eventuallyEq
    (Eventually.of_forall fun y' ↦ (greenKernelDeriv_eq_integral β x y').symm)

theorem differentiableAt_fderiv_greenKernelK [NeZero d] {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d)
    (hy : y ∈ upperHalfSpace d) (hxy : x ≠ y) :
    DifferentiableAt ℝ (fderiv ℝ (fun y' ↦ greenKernelK β x y')) y := by
  have hEq : fderiv ℝ (fun y' ↦ greenKernelK β x y') =ᶠ[𝓝 y]
      (fun y' ↦ greenKernelDeriv β x y') := by
    filter_upwards [(isOpen_upperHalfSpace.sdiff isClosed_singleton).mem_nhds ⟨hy, hxy.symm⟩]
      with y' hy'
    exact (hasFDerivAt_greenKernelK hβ hx hy'.1 (Ne.symm hy'.2)).fderiv
  exact ((hasFDerivAt_greenKernelDeriv_aux hβ hx hy hxy).congr_of_eventuallyEq hEq).differentiableAt

theorem continuousOn_greenKernelK [NeZero d] {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d) :
    ContinuousOn (fun y ↦ greenKernelK β x y) (closedUpperHalfSpace d \ {x}) := by
  intro y ⟨hy_cl, hy_ne⟩
  have hxy : x ≠ y := Ne.symm hy_ne
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  set r : ℝ := ‖x - y‖ / 2
  have hr_pos : 0 < r := half_pos (norm_sub_pos_iff.mpr hxy)
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  let B := (‖x - y‖ + r) ^ 2 + 4 * ‖x‖ * (‖y‖ + r)
  let M : ℝ := max ((r ^ 2) ^ (-α)) (B ^ (-α))
  have hnhds := inter_mem_nhdsWithin (closedUpperHalfSpace d \ {x}) (ball_mem_nhds y hr_pos)
  have hint_c := continuousWithinAt_of_dominated
    (F := fun y' τ ↦ (greenQuad x y' τ) ^ (-α) * (τ * (1 - τ)) ^ (β / 2 - 1))
    (by filter_upwards [hnhds] with y' hy'
        exact aestronglyMeasurable_greenQuad_rpow_weight (α := α) (β := β) hx_cl hy'.1.1
          (Ne.symm hy'.1.2))
    (by filter_upwards [hnhds] with y' hy'
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hdist : ‖y' - y‖ ≤ r := (by simpa [dist_eq_norm] using hy'.2 : ‖y' - y‖ < r).le
        obtain ⟨hW_ge, hW_le, _⟩ := greenQuad_bounds_on_ball hx_cl hy'.1.1 hdist le_rfl hτ
        have hw_nn : 0 ≤ (τ * (1 - τ)) ^ (β / 2 - 1) :=
          Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _
        rw [Real.norm_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (lt_of_lt_of_le (sq_pos_of_pos hr_pos) hW_ge).le _) hw_nn)]
        exact mul_le_mul_of_nonneg_right
          (rpow_bound_between (p := -α) (sq_pos_of_pos hr_pos) hW_ge hW_le) hw_nn)
    ((betaWeight_integrable hβ).const_mul M)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact (((hasFDerivAt_greenQuad x y τ).continuousAt.rpow_const
          (Or.inl (greenQuad_pos hx_cl hy_cl hxy hτ.1.le).ne')).mul
          continuousAt_const).continuousWithinAt)
  exact ((continuousWithinAt_const (b := greenConstD d β)).mul hint_c).congr
    (fun _ _ ↦ by simp [greenKernelK_def, greenQuad, α]) (by simp [greenKernelK_def, greenQuad, α])

theorem continuousOn_greenKernelDeriv [NeZero d] {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d) :
    ContinuousOn (fun y ↦ greenKernelDeriv β x y) (closedUpperHalfSpace d \ {x}) := by
  intro y ⟨hy_cl, hy_ne⟩
  have hxy : x ≠ y := Ne.symm hy_ne
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  set r : ℝ := ‖x - y‖ / 2
  have hr_pos : 0 < r := half_pos (norm_sub_pos_iff.mpr hxy)
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  let B := (‖x - y‖ + r) ^ 2 + 4 * ‖x‖ * (‖y‖ + r)
  let G := 2 * (‖x - y‖ + r) + 4 * |x (lastIdx d)|
  let M : ℝ := |α| * max ((r ^ 2) ^ (-α - 1)) (B ^ (-α - 1)) * G
  have hnhds := inter_mem_nhdsWithin (closedUpperHalfSpace d \ {x}) (ball_mem_nhds y hr_pos)
  have hint_c := continuousWithinAt_of_dominated
    (F := fun y' τ ↦ greenKernDerivIntegrand β x y' τ)
    (by filter_upwards [hnhds] with y' hy'
        exact aestronglyMeasurable_greenKernDerivIntegrand (β := β) hx_cl hy'.1.1
          (Ne.symm hy'.1.2))
    (by filter_upwards [hnhds] with y' hy'
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hdist : ‖y' - y‖ ≤ r := (by simpa [dist_eq_norm] using hy'.2 : ‖y' - y‖ < r).le
        obtain ⟨hW_ge, hW_le, hgrad_le⟩ := greenQuad_bounds_on_ball hx_cl hy'.1.1 hdist le_rfl hτ
        exact norm_greenKernDerivIntegrand_le hr_pos hW_ge hW_le hgrad_le hτ)
    ((betaWeight_integrable hβ).const_mul M)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact (hasFDerivAt_greenKernDerivIntegrand hx_cl hy_cl hxy
          hτ.1.le).continuousAt.continuousWithinAt)
  exact ((continuousWithinAt_const (b := greenConstD d β)).smul hint_c).congr
    (fun y' _ ↦ (greenKernelDeriv_eq_integral β x y').symm)
    (greenKernelDeriv_eq_integral β x y).symm

/-! ### Section 3: Exact Fundamental Solution PDE Identity -/

private theorem traceL_greenKernHessIntegrand [NeZero d] {β : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    TauCeti.traceL (greenKernHessIntegrand β x y τ) =
      let α : ℝ := ((d : ℝ) + β - 2) / 2
      (α * (α + 1) * (greenQuad x y τ) ^ (-α - 2) * ‖greenQuadGrad x y τ‖ ^ 2 -
        2 * α * (d : ℝ) * (greenQuad x y τ) ^ (-α - 1)) * (τ * (1 - τ)) ^ (β / 2 - 1) := by
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  set w : ℝ := (τ * (1 - τ)) ^ (β / 2 - 1)
  set g := greenQuadGrad x y τ
  rw [TauCeti.traceL_apply]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have h1 : ∀ i, greenKernHessIntegrand β x y τ (b i) (b i) =
      (α * (α + 1) * (greenQuad x y τ) ^ (-α - 2) * w) * (⟪g, b i⟫_ℝ * ⟪g, b i⟫_ℝ) +
      (-2 * α * (greenQuad x y τ) ^ (-α - 1) * w) * ⟪b i, b i⟫_ℝ := fun i ↦ by
    simp only [greenKernHessIntegrand, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_eq_mul, α, w, g]
    rw [innerSL_apply_apply]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum1 : ∑ i, ⟪g, b i⟫_ℝ * ⟪g, b i⟫_ℝ = ‖g‖ ^ 2 := by
    simpa only [sq, real_inner_comm] using b.sum_sq_inner_right g
  have hsum2 : ∑ i, ⟪b i, b i⟫_ℝ = (d : ℝ) := by
    have horth : ∀ i, ⟪b i, b i⟫_ℝ = (1 : ℝ) := fun i ↦ by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    simp only [horth, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast finrank_euclideanSpace_fin
  rw [hsum1, hsum2]; dsimp only [w]; ring

/-- **Fundamental solution PDE identity** for the anisotropic Neumann Green's function $K_\beta$:
for $\beta > 0$ and $x, y \in \mathbb{R}^d_+$ with $x \ne y$,
$$\Delta_y K_\beta(x, y) + \frac{\beta}{y_d} \partial_{y_d} K_\beta(x, y) = 0.$$
Proved via the exact 1D total derivative in the Feynman parameter $\tau \in (0, 1)$. -/
theorem laplacian_add_anisotropic_greenKernelK [NeZero d] {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d)
    (hy : y ∈ upperHalfSpace d) (hxy : x ≠ y) :
    Laplacian.laplacian (fun y' ↦ greenKernelK β x y') y +
      β / y (lastIdx d) *
        fderiv ℝ (fun y' ↦ greenKernelK β x y') y (EuclideanSpace.single (lastIdx d) 1) = 0 := by
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  have hy_cl := upperHalfSpace_subset_closedUpperHalfSpace hy
  have hyd : 0 < y (lastIdx d) := mem_upperHalfSpace_iff.mp hy
  have hHess_int := integrableOn_greenKernHessIntegrand hβ hx_cl hy_cl hxy
  have hDeriv_int := integrableOn_greenKernDerivIntegrand hβ hx_cl hy_cl hxy
  have hfderiv_eq : fderiv ℝ (fun y' ↦ greenKernelK β x y') =ᶠ[𝓝 y]
      (fun y' ↦ greenKernelDeriv β x y') := by
    filter_upwards [(isOpen_upperHalfSpace.sdiff isClosed_singleton).mem_nhds ⟨hy, hxy.symm⟩]
      with y' hy'
    exact (hasFDerivAt_greenKernelK hβ hx hy'.1 (Ne.symm hy'.2)).fderiv
  have hHess_deriv :=
    (hasFDerivAt_greenKernelDeriv_aux hβ hx hy hxy).congr_of_eventuallyEq hfderiv_eq
  have hLap : Laplacian.laplacian (fun y' ↦ greenKernelK β x y') y =
      greenConstD d β * ∫ τ in Ioo (0 : ℝ) 1, TauCeti.traceL (greenKernHessIntegrand β x y τ) := by
    rw [TauCeti.laplacian_eq_traceL, hHess_deriv.fderiv, map_smul,
      ContinuousLinearMap.integral_comp_comm _ hHess_int, smul_eq_mul]
  let eval_d : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (lastIdx d) 1)
  have hPartial : fderiv ℝ (fun y' ↦ greenKernelK β x y') y (EuclideanSpace.single (lastIdx d) 1) =
      greenConstD d β * ∫ τ in Ioo (0 : ℝ) 1,
        greenKernDerivIntegrand β x y τ (EuclideanSpace.single (lastIdx d) 1) := by
    rw [(hasFDerivAt_greenKernelK hβ hx hy hxy).fderiv, greenKernelDeriv_eq_integral,
      smul_apply, smul_eq_mul]
    exact congrArg (greenConstD d β * ·) (eval_d.integral_comp_comm hDeriv_int).symm
  let H : ℝ → ℝ := fun τ ↦ 4 * α * x (lastIdx d) / y (lastIdx d) *
    (greenQuad x y τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2)
  let H' : ℝ → ℝ := fun τ ↦ TauCeti.traceL (greenKernHessIntegrand β x y τ) +
    β / y (lastIdx d) * greenKernDerivIntegrand β x y τ (EuclideanSpace.single (lastIdx d) 1)
  have hH_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt H (H' τ) τ := by
    intro τ hτ
    have hW := greenQuad_pos hx_cl hy_cl hxy hτ.1.le
    have hτp : 0 < τ * (1 - τ) := mul_pos hτ.1 (sub_pos.mpr hτ.2)
    have hdW : HasDerivAt (fun t ↦ greenQuad x y t) (4 * x (lastIdx d) * y (lastIdx d)) τ := by
      have h1 : HasDerivAt (fun t ↦ ‖x - y‖ ^ 2 + 4 * x (lastIdx d) * y (lastIdx d) * t)
          (4 * x (lastIdx d) * y (lastIdx d)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (4 * x (lastIdx d) * y (lastIdx d))).const_add
          (‖x - y‖ ^ 2)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ greenQuad_eq x y t)
    have hdWrpow : HasDerivAt (fun t ↦ (greenQuad x y t) ^ (-α - 1))
        ((-α - 1) * (greenQuad x y τ) ^ (-α - 1 - 1) * (4 * x (lastIdx d) * y (lastIdx d))) τ := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := -α - 1) (x := greenQuad x y τ) (Or.inl hW.ne')).comp τ hdW
    have hdτ : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * τ) τ := by
      refine ((hasDerivAt_id τ).mul ((hasDerivAt_const τ (1 : ℝ)).sub
        (hasDerivAt_id τ))).congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]; ring
    have hdτrpow : HasDerivAt (fun t : ℝ ↦ (t * (1 - t)) ^ (β / 2))
        ((β / 2) * (τ * (1 - τ)) ^ (β / 2 - 1) * (1 - 2 * τ)) τ := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := β / 2) (x := τ * (1 - τ)) (Or.inl hτp.ne')).comp τ hdτ
    refine ((hdWrpow.const_mul (4 * α * x (lastIdx d) / y (lastIdx d))).mul hdτrpow).congr_deriv ?_
    dsimp only [H']; rw [traceL_greenKernHessIntegrand, norm_greenQuadGrad_sq]; dsimp only []
    have hgrad_d : greenKernDerivIntegrand β x y τ (EuclideanSpace.single (lastIdx d) 1) =
        -α * (greenQuad x y τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
          (2 * (y (lastIdx d) - x (lastIdx d)) + 4 * x (lastIdx d) * τ) := by
      unfold greenKernDerivIntegrand greenQuadGrad
      rw [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm, inner_single_lastIdx]
      simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single, α]
    rw [hgrad_d]
    have hW_rel :
        (greenQuad x y τ) ^ (-α - 2) * greenQuad x y τ = (greenQuad x y τ) ^ (-α - 1) := by
      have h := (Real.rpow_add hW (-α - 2) 1).symm
      rw [Real.rpow_one] at h; rw [h]; congr 1; ring
    have hτ_rel : (τ * (1 - τ)) ^ (β / 2) = (τ * (1 - τ)) ^ (β / 2 - 1) * (τ * (1 - τ)) := by
      have h := Real.rpow_add hτp (β / 2 - 1) 1
      rw [Real.rpow_one] at h; rw [← h]; congr 1; ring
    rw [show (-α - 1 - 1 : ℝ) = -α - 2 by ring, hτ_rel]
    have hW_split : α * (α + 1) * (greenQuad x y τ) ^ (-α - 2) *
        (4 * greenQuad x y τ - 16 * x (lastIdx d) ^ 2 * τ * (1 - τ)) =
        4 * α * (α + 1) * (greenQuad x y τ) ^ (-α - 1) -
        16 * α * (α + 1) * x (lastIdx d) ^ 2 * τ * (1 - τ) * (greenQuad x y τ) ^ (-α - 2) := by
      rw [← hW_rel]; ring
    change _ = (α * (α + 1) * (greenQuad x y τ) ^ (-α - 2) *
        (4 * greenQuad x y τ - 16 * x (lastIdx d) ^ 2 * τ * (1 - τ)) -
        2 * α * (d : ℝ) * (greenQuad x y τ) ^ (-α - 1)) * (τ * (1 - τ)) ^ (β / 2 - 1) + _
    rw [hW_split]; field_simp [hyd.ne']; dsimp only [α]; ring
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1) := fun τ hτ ↦ by
    have hW := greenQuad_pos hx_cl hy_cl hxy hτ.1
    have hWc : ContinuousAt (fun t ↦ greenQuad x y t) τ :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).congr
        (Eventually.of_forall fun t ↦ (greenQuad_eq x y t).symm)
    have hτc : ContinuousAt (fun t : ℝ ↦ (t * (1 - t)) ^ (β / 2)) τ :=
      (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
        (Or.inr (by linarith))
    exact ((continuousAt_const.mul (hWc.rpow_const (Or.inl hW.ne'))).mul hτc).continuousWithinAt
  have h1 : IntegrableOn (fun τ ↦ TauCeti.traceL (greenKernHessIntegrand β x y τ))
      (Ioo (0 : ℝ) 1) volume :=
    (TauCeti.traceL (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)).integrable_comp hHess_int
  have h2 : IntegrableOn
      (fun τ ↦ greenKernDerivIntegrand β x y τ (EuclideanSpace.single (lastIdx d) 1))
      (Ioo (0 : ℝ) 1) volume := eval_d.integrable_comp hDeriv_int
  have hH'_int : IntervalIntegrable H' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact h1.add (h2.const_mul (β / y (lastIdx d)))
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le H H'
    (a := 0) (b := 1) zero_le_one countable_empty hH_cont (fun τ hτ ↦ hH_deriv τ hτ.1) hH'_int
  have hH0 : H 0 = 0 := by simp [H, Real.zero_rpow (by linarith : β / 2 ≠ 0)]
  have hH1 : H 1 = 0 := by simp [H, Real.zero_rpow (by linarith : β / 2 ≠ 0)]
  rw [hH0, hH1, sub_self, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  rw [hLap, hPartial]
  have hcomb : (greenConstD d β * ∫ τ in Ioo (0 : ℝ) 1,
        TauCeti.traceL (greenKernHessIntegrand β x y τ)) +
      β / y (lastIdx d) * (greenConstD d β * ∫ τ in Ioo (0 : ℝ) 1,
        greenKernDerivIntegrand β x y τ (EuclideanSpace.single (lastIdx d) 1)) =
      greenConstD d β * ∫ τ in Ioo (0 : ℝ) 1, H' τ := by
    dsimp only [H']
    rw [integral_add h1 (h2.const_mul (β / y (lastIdx d))), MeasureTheory.integral_const_mul]; ring
  rw [hcomb, hftc, mul_zero]

/-! ### Section 4: Global Weighted Gradient Bound for `greenKernelDeriv` -/

private noncomputable def liftToSucc (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm
    (fun i ↦ if h : i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩)

private theorem liftToSucc_lastIdx [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    liftToSucc x (lastIdx (d + 1)) = x (lastIdx d) := by
  have hd : 0 < d := NeZero.pos d
  have hne : (lastIdx (d + 1)).val ≠ 0 := by rw [val_lastIdx]; omega
  change (if h : (lastIdx (d + 1)).val = 0 then 0
    else x ⟨(lastIdx (d + 1)).val - 1, by omega⟩) = x (lastIdx d)
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  have hidx : (⟨(lastIdx (d + 1)).val - 1, by omega⟩ : Fin d) = lastIdx d := by
    ext; simp [val_lastIdx]
  rw [hidx]

private theorem liftToSucc_vertReflect [NeZero d] (y : EuclideanSpace ℝ (Fin d)) :
    vertReflect (liftToSucc y) = liftToSucc (vertReflect y) := by
  have hd : 0 < d := NeZero.pos d
  ext i
  by_cases hi0 : i.val = 0
  · have hne : i ≠ lastIdx (d + 1) := by intro h; rw [h, val_lastIdx] at hi0; omega
    have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq; simp [vertReflect_apply, hne, liftToSucc]
  · by_cases hil : i = lastIdx (d + 1)
    · subst hil; simp [liftToSucc_lastIdx]
    · have hne' : (⟨i.val - 1, by omega⟩ : Fin d) ≠ lastIdx d := fun h ↦ hil <| by
        ext; have := congrArg Fin.val h; simp [val_lastIdx] at this ⊢; omega
      simp [vertReflect_apply, hil, liftToSucc, hne']

private theorem norm_liftToSucc_sub (x y : EuclideanSpace ℝ (Fin d)) :
    ‖liftToSucc x - liftToSucc y‖ = ‖x - y‖ := by
  simp only [EuclideanSpace.norm_eq]; congr 1; rw [Fin.sum_univ_succ]
  rw [show ‖(liftToSucc x - liftToSucc y) 0‖ ^ 2 = 0 by simp [PiLp.sub_apply, liftToSucc], zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.sub_apply, liftToSucc]

/-- Explicit constant for the weighted gradient bound on `greenKernelDeriv`. -/
noncomputable def greenGradBoundConst (d : ℕ) (β : ℝ) : ℝ :=
  greenConstD d β * |((d : ℝ) + β - 2) / 2| * 2 *
    (greenUpperBoundConst (d + 1) β / greenConstD (d + 1) β)

theorem greenGradBoundConst_pos {d : ℕ} {β : ℝ} (hd : 3 ≤ d) (hβ : 0 < β) :
    0 < greenGradBoundConst d β := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hα : 0 < |((d : ℝ) + β - 2) / 2| := abs_pos.mpr (by linarith)
  have hD1 := greenConstD_pos hd hβ
  have hD2 := greenConstD_pos (n := d + 1) (by omega) hβ
  have hU := greenUpperBoundConst_pos (n := d + 1) (by omega) hβ
  rw [greenGradBoundConst]; positivity

/-- **Weighted Gradient Bound for $K_\beta$**:
for $d \ge 3$, $\beta > 0$, and $x, y \in \overline{\mathbb{R}^d_+}$ with $x \ne y$,
$$y_d^\beta \|D_y K_\beta(x, y)\| \le C_{d,\beta} \|x - y\|^{1 - d}.$$ -/
theorem norm_greenKernelDeriv_mul_rpow_le [NeZero d] (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUpperHalfSpace d)
    (hy : y ∈ closedUpperHalfSpace d) (hxy : x ≠ y) :
    y (lastIdx d) ^ β * ‖greenKernelDeriv β x y‖ ≤
      greenGradBoundConst d β * ‖x - y‖ ^ (1 - (d : ℝ)) := by
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  have hd' : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hD_pos := greenConstD_pos hd hβ
  have hD1_pos := greenConstD_pos (n := d + 1) (by omega) hβ
  have hx' : liftToSucc x ∈ closedUpperHalfSpace (d + 1) := by
    rw [mem_closedUpperHalfSpace_iff, liftToSucc_lastIdx]; exact mem_closedUpperHalfSpace_iff.mp hx
  have hy' : liftToSucc y ∈ closedUpperHalfSpace (d + 1) := by
    rw [mem_closedUpperHalfSpace_iff, liftToSucc_lastIdx]; exact mem_closedUpperHalfSpace_iff.mp hy
  have hxy' : liftToSucc x ≠ liftToSucc y := fun h ↦ by
    have hn := norm_liftToSucc_sub x y; rw [h, sub_self, norm_zero] at hn
    exact hxy (sub_eq_zero.mp (norm_eq_zero.mp hn.symm))
  have hbound_succ := greenKernelK_mul_lastIdx_rpow_le (n := d + 1) (by omega) hβ hx' hy' hxy'
  rw [liftToSucc_lastIdx, norm_liftToSucc_sub, greenKernelK_def] at hbound_succ
  have hquad_eq : ∀ τ : ℝ, ‖liftToSucc x - liftToSucc y‖ ^ 2 * (1 - τ) +
      ‖liftToSucc x - vertReflect (liftToSucc y)‖ ^ 2 * τ = greenQuad x y τ := fun τ ↦ by
    rw [norm_liftToSucc_sub, liftToSucc_vertReflect, norm_liftToSucc_sub]; rfl
  have hexp_succ : -((((d + 1 : ℕ) : ℝ) + β - 2) / 2) = -α - 1 / 2 := by
    push_cast; dsimp only [α]; ring
  have hdom_int := integrableOn_greenQuad_rpow_weight (p := -α - 1 / 2) hβ hx hy hxy
  have hpt : ∀ τ ∈ Ioo (0 : ℝ) 1, ‖greenKernDerivIntegrand β x y τ‖ ≤
      (|α| * 2) * ((greenQuad x y τ) ^ (-α - 1 / 2) * (τ * (1 - τ)) ^ (β / 2 - 1)) := by
    intro τ hτ
    have hW_pos := greenQuad_pos hx hy hxy hτ.1.le
    have hw_nn : 0 ≤ (τ * (1 - τ)) ^ (β / 2 - 1) :=
      Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _
    have hgrad_le : ‖greenQuadGrad x y τ‖ ≤ 2 * (greenQuad x y τ) ^ (1 / 2 : ℝ) := by
      have hsq : ‖greenQuadGrad x y τ‖ ^ 2 ≤ 4 * greenQuad x y τ := by
        rw [norm_greenQuadGrad_sq]
        have : 0 ≤ 16 * x (lastIdx d) ^ 2 * τ * (1 - τ) := by
          have := hτ.1.le; have := sub_nonneg.mpr hτ.2.le; positivity
        linarith
      have hrhs_sq : (2 * (greenQuad x y τ) ^ (1 / 2 : ℝ)) ^ 2 = 4 * greenQuad x y τ := by
        rw [mul_pow, ← Real.rpow_natCast ((greenQuad x y τ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hW_pos.le]; norm_num
      nlinarith [norm_nonneg (greenQuadGrad x y τ), Real.rpow_nonneg hW_pos.le (1 / 2 : ℝ)]
    have hW_mul : (greenQuad x y τ) ^ (-α - 1) * (greenQuad x y τ) ^ (1 / 2 : ℝ) =
        (greenQuad x y τ) ^ (-α - 1 / 2) := by rw [← Real.rpow_add hW_pos]; congr 1; ring
    unfold greenKernDerivIntegrand
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg hW_pos.le _), abs_of_nonneg hw_nn, innerSL_apply_norm]
    have hle := mul_le_mul_of_nonneg_left hgrad_le
      (by positivity : 0 ≤ |α| * (greenQuad x y τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1))
    rw [← hW_mul]; linarith
  have hint_le : ‖∫ τ in Ioo (0 : ℝ) 1, greenKernDerivIntegrand β x y τ‖ ≤
      (|α| * 2) * ∫ τ in Ioo (0 : ℝ) 1,
        (greenQuad x y τ) ^ (-α - 1 / 2) * (τ * (1 - τ)) ^ (β / 2 - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (integrableOn_greenKernDerivIntegrand hβ hx hy hxy).norm
      (hdom_int.const_mul (|α| * 2)) measurableSet_Ioo hpt)
  rw [setIntegral_congr_fun measurableSet_Ioo (fun τ _ ↦ by rw [hquad_eq, hexp_succ]),
    show (2 - ((d + 1 : ℕ) : ℝ)) = 1 - (d : ℝ) by push_cast; ring] at hbound_succ
  have hInt_bound : (∫ τ in Ioo (0 : ℝ) 1,
        (greenQuad x y τ) ^ (-α - 1 / 2) * (τ * (1 - τ)) ^ (β / 2 - 1)) * y (lastIdx d) ^ β ≤
      (greenUpperBoundConst (d + 1) β / greenConstD (d + 1) β) * ‖x - y‖ ^ (1 - (d : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD1_pos]; linarith
  have hyd_nn := Real.rpow_nonneg (mem_closedUpperHalfSpace_iff.mp hy) β
  rw [greenKernelDeriv_eq_integral, norm_smul, Real.norm_of_nonneg hD_pos.le, greenGradBoundConst]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le hD_pos.le) hyd_nn
  have h2 := mul_le_mul_of_nonneg_left hInt_bound
    (by positivity : 0 ≤ greenConstD d β * |α| * 2)
  linarith

/-! ### Section 5: Local Singularity Rescaling Limit of $D_y K_\beta(x, x + \varepsilon z)$ -/

private theorem greenConst_beta_eq_inv_surfaceArea [NeZero d] {β : ℝ} (hd : 3 ≤ d) (hβ : 0 < β) :
    greenConstD d β * (((d : ℝ) + β - 2) / 2) * 2 * (2 : ℝ) ^ (-β) *
      ProbabilityTheory.beta (β / 2) ((d : ℝ) / 2) =
      ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hα_pos : 0 < ((d : ℝ) + β - 2) / 2 := by linarith
  have hd2_pos : 0 < (d : ℝ) / 2 := by linarith
  have hβ2_pos : 0 < β / 2 := by linarith
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul Real.pi_pos.le,
      show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]
  have hGam_sum : Real.Gamma (β / 2 + (d : ℝ) / 2) =
      (((d : ℝ) + β - 2) / 2) * Real.Gamma (((d : ℝ) + β - 2) / 2) := by
    rw [show β / 2 + (d : ℝ) / 2 = ((d : ℝ) + β - 2) / 2 + 1 by ring, Real.Gamma_add_one hα_pos.ne']
  have h2pow : (2 : ℝ) ^ (β - 2) * 2 * (2 : ℝ) ^ (-β) = 1 / 2 := by
    conv_lhs => arg 1; arg 2; rw [(Real.rpow_one 2).symm]
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show β - 2 + 1 + -β = -1 by ring, Real.rpow_neg_one, one_div]
  have hpi_inv : Real.pi ^ (-(d : ℝ) / 2) = (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg Real.pi_pos.le]
  rw [greenConstD_def, ProbabilityTheory.beta, hGam_sum, hvol,
    Real.Gamma_add_one hd2_pos.ne', hpi_inv]
  have hGβ : Real.Gamma (β / 2) ≠ 0 := (Real.Gamma_pos_of_pos hβ2_pos).ne'
  have hGα : Real.Gamma (((d : ℝ) + β - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
  have hGd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd2_pos).ne'
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hα_ne : (d : ℝ) + β - 2 ≠ 0 := by linarith
  calc _ = ((2 : ℝ) ^ (β - 2) * 2 * (2 : ℝ) ^ (-β)) *
          ((Real.pi ^ ((d : ℝ) / 2))⁻¹ * Real.Gamma ((d : ℝ) / 2)) := by
        field_simp [hGβ, hGα, hα_ne]
    _ = _ := by rw [h2pow]; field_simp [hGd, hpi, hd_ne]

private theorem rpow_scale_add_mul_power {A B τ p q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hτ : 0 < τ) :
    (A + B * τ) ^ (-p) * τ ^ (q - 1) =
      A ^ (q - p) * B ^ (-q) * (B / A) *
        (((B / A) * τ) ^ (q - 1) * (1 + (B / A) * τ) ^ (-p)) := by
  have h1 : A + B * τ = A * (1 + (B / A) * τ) := by field_simp [hA.ne']
  have h2 : ((B / A) * τ) ^ (q - 1) = B ^ (q - 1) * A ^ (-(q - 1)) * τ ^ (q - 1) := by
    rw [Real.mul_rpow (by positivity) hτ.le, div_eq_mul_inv,
      Real.mul_rpow hB.le (inv_nonneg.mpr hA.le), Real.inv_rpow hA.le, ← Real.rpow_neg hA.le]
  have hA_eq : A ^ (q - p) * A⁻¹ * A ^ (-(q - 1)) = A ^ (-p) := by
    rw [← Real.rpow_neg_one A, ← Real.rpow_add hA, ← Real.rpow_add hA]; congr 1; ring
  have hB_eq : B ^ (-q) * B * B ^ (q - 1) = 1 := by
    conv_lhs => arg 1; arg 2; rw [(Real.rpow_one B).symm]
    rw [← Real.rpow_add hB, ← Real.rpow_add hB, show -q + 1 + (q - 1) = 0 by ring, Real.rpow_zero]
  rw [h1, Real.mul_rpow hA.le (by positivity), h2, div_eq_mul_inv]
  calc A ^ (-p) * (1 + B * A⁻¹ * τ) ^ (-p) * τ ^ (q - 1)
      = (A ^ (q - p) * A⁻¹ * A ^ (-(q - 1))) * (B ^ (-q) * B * B ^ (q - 1)) *
          (1 + B * A⁻¹ * τ) ^ (-p) * τ ^ (q - 1) := by rw [hA_eq, hB_eq, mul_one]
    _ = _ := by ring

private theorem one_sub_rpow_le_max {β τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2)) :
    (1 - τ) ^ (β / 2 - 1) ≤ max 1 ((2 : ℝ) ^ (1 - β / 2)) := by
  have h1τ : 1 / 2 ≤ 1 - τ := by linarith [hτ.2]
  have h1τ1 : 1 - τ ≤ 1 := by linarith [hτ.1]
  rcases le_or_gt (β / 2 - 1) 0 with hp | hp
  · refine (Real.rpow_le_rpow_of_nonpos (by norm_num) h1τ hp).trans ?_
    rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le,
      show -(β / 2 - 1) = 1 - β / 2 by ring]; exact le_max_right _ _
  · exact (Real.rpow_le_rpow (by linarith) h1τ1 hp.le).trans
      (by rw [Real.one_rpow]; exact le_max_left _ _)

private theorem integral_Ioo_split_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) :
    (∫ τ in Ioo (0 : ℝ) 1, f τ) =
      (∫ τ in Ioo (0 : ℝ) (1 / 2), f τ) + ∫ τ in Ioo (1 / 2 : ℝ) 1, f τ := by
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hae : (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun t ht ↦ ?_) measure_empty,
      measure_mono_null (t := {(1 / 2 : ℝ)}) (fun t ht ↦ ?_) (measure_singleton _)⟩
    · exfalso; apply ht.2
      rcases ht.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
    · by_contra hne; apply ht.2
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨ht.1.1, h⟩) (fun h ↦ Or.inr ⟨h, ht.1.2⟩)
  rw [← setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioo
    (hf.mono_set (Ioo_subset_Ioo le_rfl (by norm_num : (1 / 2 : ℝ) ≤ 1)))
    (hf.mono_set (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl))]

private theorem rpow_mul_sq_eq {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ 2 * b ^ 2) ^ p = a ^ (2 * p) * b ^ (2 * p) := by
  rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast a 2,
    ← Real.rpow_natCast b 2, ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]; norm_cast

/-- **Local Rescaling Limit of $D_y K_\beta$**:
for $d \ge 3$, $\beta > 0$, $x \in \mathbb{R}^d_+$, and $z \ne 0$, as $\varepsilon \to 0^+$,
$$\varepsilon^{d - 1} D_y K_\beta(x, x + \varepsilon z) \longrightarrow
  -\frac{x_d^{-\beta}}{d \, \mathrm{vol}(B_1(0))} \|z\|^{-d} \langle z, \cdot \rangle.$$ -/
theorem tendsto_rpow_mul_fderiv_greenKernelK_rescaled [NeZero d] (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d) (hz : z ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦ ε ^ ((d : ℝ) - 1) • fderiv ℝ (fun y' ↦ greenKernelK β x y') (x + ε • z))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((-((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        x (lastIdx d) ^ (-β) * ‖z‖ ^ (-(d : ℝ))) • innerSL ℝ z)) := by
  set α : ℝ := ((d : ℝ) + β - 2) / 2
  have hd' : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hxd : 0 < x (lastIdx d) := mem_upperHalfSpace_iff.mp hx
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  have hD_pos := greenConstD_pos hd hβ
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hIoo_sub1 : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl (by norm_num)
  have hIoo_sub2 : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
  set ε₀ : ℝ := min (x (lastIdx d) / (2 * ‖z‖)) (x (lastIdx d) / (2 * (|z (lastIdx d)| + 1)))
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hIoo_mem : Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
  have hε_props : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      x + ε • z ∈ upperHalfSpace d ∧ x ≠ x + ε • z ∧
      x (lastIdx d) / 2 ≤ (x + ε • z) (lastIdx d) := by
    intro ε hε
    have hzd : |ε * z (lastIdx d)| ≤ x (lastIdx d) / 2 := by
      rw [abs_mul, abs_of_pos hε.1]
      have := (lt_div_iff₀ (by positivity : 0 < 2 * (|z (lastIdx d)| + 1))).mp
        (lt_of_lt_of_le hε.2 (min_le_right _ _))
      nlinarith [hε.1, abs_nonneg (z (lastIdx d))]
    have hlo : x (lastIdx d) / 2 ≤ (x + ε • z) (lastIdx d) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [(abs_le.mp hzd).1]
    refine ⟨by rw [mem_upperHalfSpace_iff]; linarith, fun h ↦ ?_, hlo⟩
    exact (smul_eq_zero.mp (by simpa using congrArg (fun v ↦ v - x) h.symm : ε • z = 0)).elim
      hε.1.ne' hz
  let e_d : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (lastIdx d) 1
  let B_fn : ℝ → ℝ := fun ε ↦ 4 * x (lastIdx d) * (x + ε • z) (lastIdx d)
  let M_fn : ℝ → ℝ := fun ε ↦ B_fn ε / (ε ^ 2 * ‖z‖ ^ 2)
  have hW_eq : ∀ {ε : ℝ}, 0 < ε → ∀ τ : ℝ,
      greenQuad x (x + ε • z) τ = ε ^ 2 * ‖z‖ ^ 2 + B_fn ε * τ := fun hε τ ↦ by
    rw [greenQuad_eq, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.le, mul_pow]
  let gMain : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun ε ↦
    greenConstD d β • (ε ^ ((d : ℝ) - 1) • ∫ τ in Ioo (0 : ℝ) (1 / 2),
      (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
        (2 * ε)) • innerSL ℝ z)
  let gVert : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun ε ↦
    greenConstD d β • (ε ^ ((d : ℝ) - 1) • ∫ τ in Ioo (0 : ℝ) (1 / 2),
      (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
        (4 * x (lastIdx d) * τ)) • innerSL ℝ e_d)
  let gTail : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun ε ↦
    greenConstD d β • (ε ^ ((d : ℝ) - 1) •
      ∫ τ in Ioo (1 / 2 : ℝ) 1, greenKernDerivIntegrand β x (x + ε • z) τ)
  have hsplit : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ^ ((d : ℝ) - 1) • fderiv ℝ (fun y' ↦ greenKernelK β x y') (x + ε • z) =
        gMain ε + gVert ε + gTail ε := by
    filter_upwards [hIoo_mem] with ε hε
    obtain ⟨hy_uhs, hne, _⟩ := hε_props ε hε
    have hy_cl := upperHalfSpace_subset_closedUpperHalfSpace hy_uhs
    rw [(hasFDerivAt_greenKernelK hβ hx hy_uhs hne).fderiv, greenKernelDeriv_eq_integral, smul_comm]
    have hint := integrableOn_greenKernDerivIntegrand hβ hx_cl hy_cl hne
    have hgrad_decomp : ∀ τ,
        greenKernDerivIntegrand β x (x + ε • z) τ =
        (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
          (2 * ε)) • innerSL ℝ z +
        (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
          (4 * x (lastIdx d) * τ)) • innerSL ℝ e_d := fun τ ↦ by
      ext v
      simp only [greenKernDerivIntegrand, greenQuadGrad, add_sub_cancel_left, add_apply,
        smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left, real_inner_smul_left, e_d]
      ring
    have hint_m : IntegrableOn
        (fun τ ↦ (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
          (2 * ε)) • innerSL ℝ z) (Ioo (0 : ℝ) (1 / 2)) volume :=
      IntegrableOn.congr_fun ((((integrableOn_greenQuad_rpow_weight (p := -α - 1) hβ hx_cl hy_cl
        hne).mono_set hIoo_sub1).const_mul (-α * (2 * ε))).smul_const (innerSL ℝ z))
        (fun _ _ ↦ by congr 1; ring) measurableSet_Ioo
    have hint_v : IntegrableOn
        (fun τ ↦ (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
          (4 * x (lastIdx d) * τ)) • innerSL ℝ e_d) (Ioo (0 : ℝ) (1 / 2)) volume :=
      IntegrableOn.congr_fun ((hint.mono_set hIoo_sub1).sub hint_m)
        (fun τ _ ↦ by dsimp only [Pi.sub_apply]; rw [hgrad_decomp τ, add_sub_cancel_left])
        measurableSet_Ioo
    have hInt1_eq : (∫ τ in Ioo (0 : ℝ) (1 / 2), greenKernDerivIntegrand β x (x + ε • z) τ) =
        (∫ τ in Ioo (0 : ℝ) (1 / 2), (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) *
          (τ * (1 - τ)) ^ (β / 2 - 1) * (2 * ε)) • innerSL ℝ z) +
        (∫ τ in Ioo (0 : ℝ) (1 / 2), (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) *
          (τ * (1 - τ)) ^ (β / 2 - 1) * (4 * x (lastIdx d) * τ)) • innerSL ℝ e_d) := by
      rw [← integral_add hint_m hint_v]
      exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ hgrad_decomp τ
    rw [integral_Ioo_split_half hint, hInt1_eq, smul_add, smul_add, smul_add, smul_add]
  have hTail : Tendsto gTail (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let K_t : ℝ := α * (x (lastIdx d) ^ 2) ^ (-α - 1) * (2 * (ε₀ * ‖z‖) + 4 * x (lastIdx d))
    let C_tail : ℝ := greenConstD d β * K_t * ∫ τ in Ioo (1 / 2 : ℝ) 1, (τ * (1 - τ)) ^ (β / 2 - 1)
    have hnorm_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖gTail ε‖ ≤ C_tail * ε ^ ((d : ℝ) - 1) := by
      filter_upwards [hIoo_mem] with ε hε
      obtain ⟨hy_uhs, hne, hlo⟩ := hε_props ε hε
      have hy_cl := upperHalfSpace_subset_closedUpperHalfSpace hy_uhs
      dsimp only [gTail]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hD_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]
      have hint_bound : ‖∫ τ in Ioo (1 / 2 : ℝ) 1, greenKernDerivIntegrand β x (x + ε • z) τ‖ ≤
          K_t * ∫ τ in Ioo (1 / 2 : ℝ) 1, (τ * (1 - τ)) ^ (β / 2 - 1) := by
        rw [← MeasureTheory.integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          ((integrableOn_greenKernDerivIntegrand hβ hx_cl hy_cl hne).mono_set hIoo_sub2).norm
          (((betaWeight_integrable hβ).mono_set hIoo_sub2).const_mul K_t)
          measurableSet_Ioo fun τ hτ ↦ ?_)
        have hW_ge : x (lastIdx d) ^ 2 ≤ greenQuad x (x + ε • z) τ := by
          rw [greenQuad_eq]
          have hprod : 2 * x (lastIdx d) ^ 2 ≤ 4 * x (lastIdx d) * (x + ε • z) (lastIdx d) := by
            nlinarith [hlo, hxd]
          nlinarith [sq_nonneg ‖x - (x + ε • z)‖, hτ.1, hprod, sq_nonneg (x (lastIdx d))]
        have hW_pos := lt_of_lt_of_le (sq_pos_of_pos hxd) hW_ge
        have hrp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxd) hW_ge (by linarith : -α - 1 ≤ 0)
        have hgrad_le : ‖greenQuadGrad x (x + ε • z) τ‖ ≤ 2 * (ε₀ * ‖z‖) + 4 * x (lastIdx d) := by
          unfold greenQuadGrad; rw [add_sub_cancel_left]
          have hτ_pos : 0 < τ := by linarith [hτ.1]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg hε.1.le,
            Real.norm_of_nonneg (by positivity : 0 ≤ 4 * x (lastIdx d) * τ),
            norm_euclideanSingle_one, mul_one]
          nlinarith [hε.2, hτ.2, hxd, hz_pos]
        have hw_nn : 0 ≤ (τ * (1 - τ)) ^ (β / 2 - 1) :=
          Real.rpow_nonneg (mul_nonneg (by linarith [hτ.1]) (sub_nonneg.mpr hτ.2.le)) _
        unfold greenKernDerivIntegrand
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hα_pos,
          abs_of_nonneg (Real.rpow_nonneg hW_pos.le _), abs_of_nonneg hw_nn, innerSL_apply_norm]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hrp
          hα_pos.le) hgrad_le (norm_nonneg _) (by positivity)) hw_nn
        dsimp only [K_t]; linarith
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_bound
        (Real.rpow_nonneg hε.1.le ((d : ℝ) - 1))) hD_pos.le
      dsimp only [C_tail]; linarith
    have h0 := (Real.continuous_rpow_const (q := (d : ℝ) - 1) (by linarith)).continuousAt
      (x := (0 : ℝ)) |>.tendsto
    rw [Real.zero_rpow (by linarith : (d : ℝ) - 1 ≠ 0)] at h0
    exact squeeze_zero_norm' hnorm_le (by
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul C_tail)
  have hVert : Tendsto gVert (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let C₁ : ℝ := max 1 ((2 : ℝ) ^ (1 - β / 2))
    let Φ_v : ℝ → ℝ := fun t ↦ t ^ (β / 2) * (1 + t) ^ (-α - 1)
    have hΦ_v_int : IntegrableOn Φ_v (Ioi 0) volume :=
      (TauCeti.integrableOn_rpow_mul_one_add_rpow (a := β / 2 + 1) (b := ((d : ℝ) - 2) / 2)
        (by linarith) (by linarith)).congr_fun (fun t _ ↦ by
          dsimp only [Φ_v]
          rw [show β / 2 + 1 - 1 = β / 2 by ring,
            show -(β / 2 + 1 + ((d : ℝ) - 2) / 2) = -α - 1 by dsimp only [α]; ring])
        measurableSet_Ioi
    let J_v : ℝ := ∫ t in Ioi (0 : ℝ), Φ_v t
    have hJ_v_nn : 0 ≤ J_v := setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      dsimp only [Φ_v]; positivity
    let C_vert : ℝ := greenConstD d β * α * (4 * x (lastIdx d)) * C₁ *
        ‖z‖ ^ (2 - (d : ℝ)) * (2 * x (lastIdx d) ^ 2) ^ (-(β / 2 + 1)) * J_v
    have hnorm_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖gVert ε‖ ≤ C_vert * ε := by
      filter_upwards [hIoo_mem] with ε hε
      obtain ⟨hy_uhs, hne, hlo⟩ := hε_props ε hε
      have hε_pos : 0 < ε := hε.1
      let A : ℝ := ε ^ 2 * ‖z‖ ^ 2
      have hA_pos : 0 < A := by positivity
      have hB_ge : 2 * x (lastIdx d) ^ 2 ≤ B_fn ε := by dsimp only [B_fn]; nlinarith [hlo, hxd]
      have hB_pos : 0 < B_fn ε := lt_of_lt_of_le (by positivity) hB_ge
      have hsc_v : ∀ τ : ℝ, 0 < τ → (A + B_fn ε * τ) ^ (-α - 1) * τ ^ (β / 2) =
          (A ^ ((β / 2 + 1) - (α + 1)) * (B_fn ε) ^ (-(β / 2 + 1)) * (B_fn ε / A)) *
            Φ_v ((B_fn ε / A) * τ) := fun τ hτ ↦ by
        have h := rpow_scale_add_mul_power (p := α + 1) (q := β / 2 + 1) hA_pos hB_pos hτ
        rw [show -(α + 1) = -α - 1 by ring, show β / 2 + 1 - 1 = β / 2 by ring] at h; exact h
      have hscale_int : IntegrableOn (fun τ : ℝ ↦ (A + B_fn ε * τ) ^ (-α - 1) * τ ^ (β / 2))
          (Ioi 0) volume := by
        have hc : IntegrableOn (fun τ : ℝ ↦ Φ_v ((B_fn ε / A) * τ)) (Ioi 0) volume := by
          rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff Φ_v 0 (div_pos hB_pos hA_pos),
            mul_zero]
          exact hΦ_v_int
        exact IntegrableOn.congr_fun (hc.const_mul _)
          (fun τ (hτ : 0 < τ) ↦ (hsc_v τ hτ).symm) measurableSet_Ioi
      have hscale_eval : (∫ τ in Ioi (0 : ℝ), (A + B_fn ε * τ) ^ (-α - 1) * τ ^ (β / 2)) =
          A ^ ((β / 2 + 1) - (α + 1)) * (B_fn ε) ^ (-(β / 2 + 1)) * J_v := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ hsc_v τ hτ,
          MeasureTheory.integral_const_mul,
          MeasureTheory.integral_comp_mul_left_Ioi Φ_v 0 (div_pos hB_pos hA_pos), mul_zero,
          smul_eq_mul]
        dsimp only [J_v]; field_simp [(div_pos hB_pos hA_pos).ne']
      have hpt_v : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2),
          ‖(-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
            (4 * x (lastIdx d) * τ)) • innerSL ℝ e_d‖ ≤
          (α * (4 * x (lastIdx d)) * C₁) * ((A + B_fn ε * τ) ^ (-α - 1) * τ ^ (β / 2)) := by
        intro τ hτ
        have hτ0 : 0 < τ := hτ.1
        have h1τ0 : 0 < 1 - τ := by linarith [hτ.2]
        have hW_pos : 0 < A + B_fn ε * τ := by positivity
        rw [hW_eq hε_pos τ, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos hα_pos, abs_of_nonneg (Real.rpow_nonneg hW_pos.le _),
          abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hτ0.le h1τ0.le) _),
          abs_of_nonneg (by positivity : 0 ≤ 4 * x (lastIdx d) * τ),
          innerSL_apply_norm, norm_euclideanSingle_one, mul_one, Real.mul_rpow hτ0.le h1τ0.le]
        have hτ_comb : τ ^ (β / 2 - 1) * τ = τ ^ (β / 2) := by
          have h := (Real.rpow_add hτ0 (β / 2 - 1) 1).symm
          rw [Real.rpow_one] at h; simpa [sub_add_cancel] using h
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_sub_rpow_le_max (β := β) hτ)
            (by positivity : 0 ≤ α * (4 * x (lastIdx d))))
          (by positivity : 0 ≤ (A + B_fn ε * τ) ^ (-α - 1) * τ ^ (β / 2))
        rw [← hτ_comb] at hmul ⊢; dsimp only [C₁]; linarith
      have hmeas_v : IntegrableOn
          (fun τ ↦ (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
            (4 * x (lastIdx d) * τ)) • innerSL ℝ e_d) (Ioo (0 : ℝ) (1 / 2)) volume := by
        refine ((hscale_int.mono_set Ioo_subset_Ioi_self).const_mul _).mono' ?_
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ; exact hpt_v τ hτ)
        have h0 := (aestronglyMeasurable_greenQuad_rpow_weight (α := α + 1) (β := β)
          hx_cl (upperHalfSpace_subset_closedUpperHalfSpace hy_uhs) hne).mono_set hIoo_sub1
        refine (((h0.const_mul (-α * (4 * x (lastIdx d)))).mul
          continuous_id.aestronglyMeasurable).smul_const (innerSL ℝ e_d)).congr
          (Eventually.of_forall fun τ ↦ ?_)
        simp only [Pi.mul_apply, id_eq]; congr 1
        rw [show -(α + 1) = -α - 1 by ring]; ring
      have h_int_le : ‖∫ τ in Ioo (0 : ℝ) (1 / 2),
          (-α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) * (τ * (1 - τ)) ^ (β / 2 - 1) *
            (4 * x (lastIdx d) * τ)) • innerSL ℝ e_d‖ ≤
          (α * (4 * x (lastIdx d)) * C₁) *
            (A ^ ((β / 2 + 1) - (α + 1)) * (B_fn ε) ^ (-(β / 2 + 1)) * J_v) := by
        rw [← hscale_eval]
        refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on hmeas_v.norm
          ((hscale_int.mono_set Ioo_subset_Ioi_self).const_mul _) measurableSet_Ioo hpt_v).trans ?_
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hscale_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by positivity)
          (Eventually.of_forall Ioo_subset_Ioi_self)) (by positivity)
      have hA_pow : A ^ ((β / 2 + 1) - (α + 1)) = ε ^ (2 - (d : ℝ)) * ‖z‖ ^ (2 - (d : ℝ)) := by
        dsimp only [A]; rw [rpow_mul_sq_eq hε_pos hz_pos,
          show 2 * ((β / 2 + 1) - (α + 1)) = 2 - (d : ℝ) by dsimp only [α]; ring]
      have hB_pow := Real.rpow_le_rpow_of_nonpos (by positivity) hB_ge
        (by linarith : -(β / 2 + 1) ≤ 0)
      have hε_pow : ε ^ ((d : ℝ) - 1) * ε ^ (2 - (d : ℝ)) = ε := by
        rw [← Real.rpow_add hε_pos, show (d : ℝ) - 1 + (2 - (d : ℝ)) = 1 by ring, Real.rpow_one]
      dsimp only [gVert]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hD_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h_int_le (Real.rpow_nonneg hε_pos.le ((d : ℝ) - 1))) hD_pos.le
      rw [hA_pow] at h1
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_pow
        (by positivity : 0 ≤ greenConstD d β * α * (4 * x (lastIdx d)) * C₁ *
          ‖z‖ ^ (2 - (d : ℝ)) * J_v)) hε_pos.le
      have h3 : greenConstD d β * (ε ^ ((d : ℝ) - 1) * (α * (4 * x (lastIdx d)) * C₁ *
          (ε ^ (2 - (d : ℝ)) * ‖z‖ ^ (2 - (d : ℝ)) * (B_fn ε) ^ (-(β / 2 + 1)) * J_v))) =
          greenConstD d β * α * (4 * x (lastIdx d)) * C₁ * ‖z‖ ^ (2 - (d : ℝ)) * J_v *
            (B_fn ε) ^ (-(β / 2 + 1)) * (ε ^ ((d : ℝ) - 1) * ε ^ (2 - (d : ℝ))) := by ring
      rw [h3, hε_pow] at h1; dsimp only [C_vert]; linarith
    exact squeeze_zero_norm' hnorm_le (by
      simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul C_vert)
  have hMain : Tendsto gMain (𝓝[>] (0 : ℝ))
      (𝓝 ((-((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        x (lastIdx d) ^ (-β) * ‖z‖ ^ (-(d : ℝ))) • innerSL ℝ z)) := by
    let Φ : ℝ → ℝ := fun t ↦ t ^ (β / 2 - 1) * (1 + t) ^ (-α - 1)
    have he_Φ : -(β / 2 + (d : ℝ) / 2) = -α - 1 := by dsimp only [α]; ring
    have hΦ_int : IntegrableOn Φ (Ioi 0) volume :=
      (TauCeti.integrableOn_rpow_mul_one_add_rpow (a := β / 2) (b := (d : ℝ) / 2)
        (by linarith) (by linarith)).congr_fun (fun t _ ↦ by dsimp only [Φ]; rw [he_Φ])
        measurableSet_Ioi
    have hΦ_eval : (∫ t in Ioi (0 : ℝ), Φ t) = ProbabilityTheory.beta (β / 2) ((d : ℝ) / 2) := by
      rw [← TauCeti.integral_rpow_mul_one_add_rpow (a := β / 2) (b := (d : ℝ) / 2)
        (by linarith) (by linarith)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [Φ]; rw [he_Φ]
    let scalarMain : ℝ → ℝ := fun ε ↦
      -(greenConstD d β * α * 2 * ‖z‖ ^ (-(d : ℝ))) * (B_fn ε) ^ (-(β / 2)) *
        ∫ t in Ioi (0 : ℝ), Set.indicator (Ioo (0 : ℝ) (M_fn ε / 2))
          (fun t ↦ Φ t * (1 - t / M_fn ε) ^ (β / 2 - 1)) t
    have hMain_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), gMain ε = scalarMain ε • innerSL ℝ z := by
      filter_upwards [hIoo_mem] with ε hε
      obtain ⟨_, _, hlo⟩ := hε_props ε hε
      have hε_pos : 0 < ε := hε.1
      let A : ℝ := ε ^ 2 * ‖z‖ ^ 2
      have hA_pos : 0 < A := by positivity
      have hB_pos : 0 < B_fn ε := by dsimp only [B_fn]; nlinarith [hlo, hxd]
      have hM_pos : 0 < M_fn ε := div_pos hB_pos hA_pos
      dsimp only [gMain]; rw [integral_smul_const, smul_smul, smul_smul]; congr 1
      have hstep1 : (∫ τ in Ioo (0 : ℝ) (1 / 2), -α * (greenQuad x (x + ε • z) τ) ^ (-α - 1) *
            (τ * (1 - τ)) ^ (β / 2 - 1) * (2 * ε)) =
          -(α * (2 * ε) * A ^ (β / 2 - (α + 1)) * (B_fn ε) ^ (-(β / 2)) * M_fn ε) *
            ∫ τ in Ioo (0 : ℝ) (1 / 2), Φ (M_fn ε * τ) * (1 - τ) ^ (β / 2 - 1) := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        rw [hW_eq hε_pos τ, Real.mul_rpow hτ.1.le (by linarith [hτ.2])]
        have hsc := rpow_scale_add_mul_power (p := α + 1) (q := β / 2) hA_pos hB_pos hτ.1
        rw [show -(α + 1) = -α - 1 by ring] at hsc
        change _ = -(α * (2 * ε) * A ^ (β / 2 - (α + 1)) * (B_fn ε) ^ (-(β / 2)) * (B_fn ε / A)) *
          (Φ (B_fn ε / A * τ) * (1 - τ) ^ (β / 2 - 1))
        calc -α * (A + B_fn ε * τ) ^ (-α - 1) * (τ ^ (β / 2 - 1) * (1 - τ) ^ (β / 2 - 1)) * (2 * ε)
            = -(α * (2 * ε)) * ((A + B_fn ε * τ) ^ (-α - 1) * τ ^ (β / 2 - 1)) *
                (1 - τ) ^ (β / 2 - 1) := by ring
          _ = _ := by rw [hsc]; dsimp only [Φ]; ring
      have hIoo_ind : (∫ τ in Ioo (0 : ℝ) (1 / 2), Φ (M_fn ε * τ) * (1 - τ) ^ (β / 2 - 1)) =
          ∫ τ in Ioi (0 : ℝ), Set.indicator (Ioo (0 : ℝ) (M_fn ε / 2))
            (fun t ↦ Φ t * (1 - t / M_fn ε) ^ (β / 2 - 1)) (M_fn ε * τ) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
          ← MeasureTheory.integral_indicator measurableSet_Ioi]
        congr 1; funext τ
        by_cases h1 : τ ∈ Ioo (0 : ℝ) (1 / 2)
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1.1,
            Set.indicator_of_mem (s := Ioo (0 : ℝ) (M_fn ε / 2))
              ⟨mul_pos hM_pos h1.1, by nlinarith [h1.2, hM_pos]⟩,
            mul_div_cancel_left₀ _ hM_pos.ne']
        · rw [Set.indicator_of_notMem h1]
          by_cases h1' : τ ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem h1', Set.indicator_of_notMem (fun hm ↦
              h1 ⟨h1', (mul_lt_mul_iff_right₀ hM_pos).mp (by linarith [hm.2])⟩)]
          · rw [Set.indicator_of_notMem h1']
      have hA_pow : A ^ (β / 2 - (α + 1)) = ε ^ (-(d : ℝ)) * ‖z‖ ^ (-(d : ℝ)) := by
        dsimp only [A]; rw [rpow_mul_sq_eq hε_pos hz_pos,
          show 2 * (β / 2 - (α + 1)) = -(d : ℝ) by dsimp only [α]; ring]
      have hε_cancel : ε ^ ((d : ℝ) - 1) * ε * ε ^ (-(d : ℝ)) = 1 := by
        have h1 := (Real.rpow_add hε_pos ((d : ℝ) - 1) 1).symm
        rw [Real.rpow_one] at h1
        rw [h1, ← Real.rpow_add hε_pos, show (d : ℝ) - 1 + 1 + -(d : ℝ) = 0 by ring, Real.rpow_zero]
      rw [hstep1, hIoo_ind, MeasureTheory.integral_comp_mul_left_Ioi
        (Set.indicator (Ioo (0 : ℝ) (M_fn ε / 2))
          (fun t ↦ Φ t * (1 - t / M_fn ε) ^ (β / 2 - 1))) 0 hM_pos, mul_zero, smul_eq_mul, hA_pow]
      dsimp only [scalarMain]
      have hring : greenConstD d β * ε ^ ((d : ℝ) - 1) *
          (-(α * (2 * ε) * (ε ^ (-(d : ℝ)) * ‖z‖ ^ (-(d : ℝ))) * (B_fn ε) ^ (-(β / 2)) * M_fn ε) *
            ((M_fn ε)⁻¹ * ∫ t in Ioi (0 : ℝ), Set.indicator (Ioo (0 : ℝ) (M_fn ε / 2))
              (fun t ↦ Φ t * (1 - t / M_fn ε) ^ (β / 2 - 1)) t)) =
          -(greenConstD d β * α * 2 * ‖z‖ ^ (-(d : ℝ))) * (B_fn ε) ^ (-(β / 2)) *
            (ε ^ ((d : ℝ) - 1) * ε * ε ^ (-(d : ℝ))) * (M_fn ε * (M_fn ε)⁻¹) *
            ∫ t in Ioi (0 : ℝ), Set.indicator (Ioo (0 : ℝ) (M_fn ε / 2))
              (fun t ↦ Φ t * (1 - t / M_fn ε) ^ (β / 2 - 1)) t := by ring
      rw [hring, hε_cancel, mul_inv_cancel₀ hM_pos.ne', mul_one, mul_one]
    have hB_lim : Tendsto B_fn (𝓝[>] (0 : ℝ)) (𝓝 (4 * x (lastIdx d) ^ 2)) := by
      have hc : Continuous (fun ε : ℝ ↦ 4 * x (lastIdx d) * (x (lastIdx d) + ε * z (lastIdx d))) :=
        continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
      have h0 := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [show 4 * x (lastIdx d) * (x (lastIdx d) + 0 * z (lastIdx d)) =
        4 * x (lastIdx d) ^ 2 by ring] at h0
      exact h0.congr fun ε ↦ by simp [B_fn, PiLp.add_apply, PiLp.smul_apply]
    have hB_rpow_lim : Tendsto (fun ε ↦ (B_fn ε) ^ (-(β / 2))) (𝓝[>] (0 : ℝ))
        (𝓝 ((2 : ℝ) ^ (-β) * x (lastIdx d) ^ (-β))) := by
      have h1 := hB_lim.rpow_const (p := -(β / 2))
        (Or.inl (by positivity : 4 * x (lastIdx d) ^ 2 ≠ 0))
      have hval : (4 * x (lastIdx d) ^ 2) ^ (-(β / 2)) = (2 : ℝ) ^ (-β) * x (lastIdx d) ^ (-β) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, rpow_mul_sq_eq two_pos hxd]
        congr 1 <;> ring_nf
      rwa [hval] at h1
    have hM_atTop : Tendsto M_fn (𝓝[>] (0 : ℝ)) atTop := by
      have hA_zero : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ‖z‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
          mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hz_pos)⟩
        simpa using (((continuous_pow 2).mul_const (‖z‖ ^ 2)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact (Filter.Tendsto.pos_mul_atTop (by positivity : 0 < 4 * x (lastIdx d) ^ 2) hB_lim
        (tendsto_inv_nhdsGT_zero.comp hA_zero)).congr fun ε ↦ by simp [M_fn, div_eq_mul_inv]
    have hInt_lim : Tendsto
        (fun ε ↦ ∫ t in Ioi (0 : ℝ), Set.indicator (Ioo (0 : ℝ) (M_fn ε / 2))
          (fun t ↦ Φ t * (1 - t / M_fn ε) ^ (β / 2 - 1)) t)
        (𝓝[>] (0 : ℝ)) (𝓝 (ProbabilityTheory.beta (β / 2) ((d : ℝ) / 2))) := by
      rw [← hΦ_eval]
      let C₁ : ℝ := max 1 ((2 : ℝ) ^ (1 - β / 2))
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ C₁ * Φ t) ?_ ?_
        (hΦ_int.const_mul C₁) ?_
      · filter_upwards [hIoo_mem] with ε hε
        obtain ⟨_, _, hlo⟩ := hε_props ε hε
        have hε_pos : 0 < ε := hε.1
        have hM_pos : 0 < M_fn ε := div_pos (by dsimp only [B_fn]; nlinarith [hlo, hxd])
          (by positivity)
        refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr <|
          ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo).restrict
        have h1t : 0 < 1 - t / M_fn ε := by
          have := (div_lt_iff₀ hM_pos).mpr (by linarith [ht.2] : t < (1 / 2) * M_fn ε); linarith
        exact (((continuousAt_id.rpow_const (Or.inl ht.1.ne')).mul
          ((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [ht.1])))).mul
          ((continuousAt_const.sub (continuousAt_id.div_const _)).rpow_const
            (Or.inl h1t.ne'))).continuousWithinAt
      · filter_upwards [hIoo_mem] with ε hε
        obtain ⟨_, _, hlo⟩ := hε_props ε hε
        have hε_pos : 0 < ε := hε.1
        have hM_pos : 0 < M_fn ε := div_pos (by dsimp only [B_fn]; nlinarith [hlo, hxd])
          (by positivity)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hΦ_nn : 0 ≤ Φ t := by dsimp only [Φ]; positivity
        by_cases hmem : t ∈ Ioo (0 : ℝ) (M_fn ε / 2)
        · rw [Set.indicator_of_mem hmem]
          have hτ_mem : t / M_fn ε ∈ Ioo (0 : ℝ) (1 / 2) :=
            ⟨div_pos hmem.1 hM_pos, (div_lt_iff₀ hM_pos).mpr (by linarith [hmem.2])⟩
          rw [Real.norm_of_nonneg (mul_nonneg hΦ_nn (Real.rpow_nonneg (by linarith [hτ_mem.2]) _)),
            mul_comm C₁]
          exact mul_le_mul_of_nonneg_left (one_sub_rpow_le_max hτ_mem) hΦ_nn
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hΦ_nn
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t < M_fn ε / 2 :=
          (hM_atTop.atTop_div_const two_pos).eventually (eventually_gt_atTop t)
        have hpow : Tendsto (fun ε ↦ (1 - t / M_fn ε) ^ (β / 2 - 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hsub : Tendsto (fun ε ↦ 1 - t / M_fn ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
            simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hM_atTop)
          simpa [Real.one_rpow] using hsub.rpow_const (p := β / 2 - 1) (Or.inl one_ne_zero)
        refine (by simpa using hpow.const_mul (Φ t) : Tendsto
          (fun ε ↦ Φ t * (1 - t / M_fn ε) ^ (β / 2 - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (Φ t))).congr' ?_
        filter_upwards [hev] with ε hε
        exact (Set.indicator_of_mem (show t ∈ Ioo (0 : ℝ) (M_fn ε / 2) from ⟨ht, hε⟩)
          (fun t ↦ Φ t * (1 - t / M_fn ε) ^ (β / 2 - 1))).symm
    have hscalar_lim : Tendsto scalarMain (𝓝[>] (0 : ℝ))
        (𝓝 (-((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          x (lastIdx d) ^ (-β) * ‖z‖ ^ (-(d : ℝ)))) := by
      have hprod := (hB_rpow_lim.const_mul
        (-(greenConstD d β * α * 2 * ‖z‖ ^ (-(d : ℝ))))).mul hInt_lim
      have hconst_eq : -(greenConstD d β * α * 2 * ‖z‖ ^ (-(d : ℝ))) *
          ((2 : ℝ) ^ (-β) * x (lastIdx d) ^ (-β)) *
          ProbabilityTheory.beta (β / 2) ((d : ℝ) / 2) =
          -((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
            x (lastIdx d) ^ (-β) * ‖z‖ ^ (-(d : ℝ)) := by
        rw [← greenConst_beta_eq_inv_surfaceArea (d := d) hd hβ]; dsimp only [α]; ring
      rwa [hconst_eq] at hprod
    exact (hscalar_lim.smul_const (innerSL ℝ z)).congr' (hMain_eq.mono fun _ h ↦ h.symm)
  have hsum := (hMain.add hVert).add hTail
  simp only [add_zero] at hsum
  exact hsum.congr' (hsplit.mono fun _ h ↦ h.symm)

end Papers.arxiv_2107_03902
