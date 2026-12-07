module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Zhang, Jiani Wang, Hui Zhang, "New
   insights in smoothness and strong convexity with improved convergence of gradient descent",
   arXiv:2110.15470, https://arxiv.org/abs/2110.15470. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Bregman-Distance Smoothness and Strong Convexity Definitions

This module formalizes Sections 1 and 2 of Lu Zhang, Jiani Wang, and Hui Zhang, *New insights in
smoothness and strong convexity with improved convergence of gradient descent* (`arXiv:2110.15470`,
2021-10-28), directly on `EuclideanSpace ℝ (Fin d)`.

Starting from the quadratic approximation subproblem of gradient descent, smoothness and strong
convexity are formulated via upper and lower bounds on the Bregman divergence `bregmanDivergence`
relative to the canonical half-squared-norm generator `quadPotential`
(`φ₀(x) = (1 / 2) * ‖x‖ ^ 2`) and shown to be equivalent to the global convexity of
`L * φ₀ - f` and `f - μ * φ₀`.

## Main declarations

- **Bregman divergence & canonical quadratic generator**:
  - `Papers.arxiv_2110_15470.bregmanDivergence_eq_inner_gradient`: inner-product gradient
    representation `D_f(x, y) = f x - f y - ⟪gradient f y, x - y⟫_ℝ`.
  - `Papers.arxiv_2110_15470.quadPotential`,
    `Papers.arxiv_2110_15470.quadPotential_def`,
    `Papers.arxiv_2110_15470.quadPotential_apply`,
    `Papers.arxiv_2110_15470.hasGradientAt_quadPotential`,
    `Papers.arxiv_2110_15470.differentiable_quadPotential`,
    `Papers.arxiv_2110_15470.gradient_quadPotential`,
    `Papers.arxiv_2110_15470.bregmanDivergence_quadPotential`,
    `Papers.arxiv_2110_15470.convexOn_quadPotential`,
    `Papers.arxiv_2110_15470.strictConvexOn_quadPotential`,
    `Papers.arxiv_2110_15470.quadPotential_affine_comb`,
    `Papers.arxiv_2110_15470.hasGradientAt_const_mul_quadPotential`,
    `Papers.arxiv_2110_15470.gradient_const_mul_quadPotential`,
    `Papers.arxiv_2110_15470.hasGradientAt_const_mul_quadPotential_sub`,
    `Papers.arxiv_2110_15470.gradient_const_mul_quadPotential_sub`,
    `Papers.arxiv_2110_15470.hasGradientAt_sub_const_mul_quadPotential`,
    `Papers.arxiv_2110_15470.gradient_sub_const_mul_quadPotential`,
    `Papers.arxiv_2110_15470.gradient_add_const_mul_quadPotential`.
- **Gradient descent motivation & relative Bregman bounds**:
  - `Papers.arxiv_2110_15470.gradDescentStep`,
    `Papers.arxiv_2110_15470.gradDescentIter`,
    `Papers.arxiv_2110_15470.quadApproxSubproblem`,
    `Papers.arxiv_2110_15470.isMinOn_quadApproxSubproblem_iff`,
    `Papers.arxiv_2110_15470.isMinOn_gradDescentStep`.
  - `Papers.arxiv_2110_15470.bregmanDivergence_scaled_quadPotential`,
    `Papers.arxiv_2110_15470.abs_bregmanDivergence_const_mul_sub`,
    `Papers.arxiv_2110_15470.relBregman_ratio_iff`.
- **Smoothness & strong convexity via Bregman divergence**:
  - `Papers.arxiv_2110_15470.IsSmooth`,
    `Papers.arxiv_2110_15470.IsStronglyConvex`,
    `Papers.arxiv_2110_15470.isSmooth_iff_quad_upper`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_quad_lower`,
    `Papers.arxiv_2110_15470.isSmooth_iff_convexOn_sub`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_convexOn_sub`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_strongConvexOn`,
    `Papers.arxiv_2110_15470.IsStronglyConvex.convexOn`,
    `Papers.arxiv_2110_15470.isSmooth_and_isStronglyConvex_quadPotential`,
    `Papers.arxiv_2110_15470.not_isSmooth_and_not_isStronglyConvex_quadPotential_of_lt`.

## Source correspondence

Read against `main.tex` (`arXiv:2110.15470`, lines 106–204):

- Section 1 Notation (`main.tex` lines 121–122): `bregmanDivergence_eq_inner_gradient`,
  `quadPotential`.
- Section 2.1 (Eq. (3)–(11), `main.tex:130–174`): `gradDescentStep`, `gradDescentIter`,
  `quadApproxSubproblem`, `isMinOn_quadApproxSubproblem_iff`, `isMinOn_gradDescentStep`,
  `bregmanDivergence_scaled_quadPotential`, `abs_bregmanDivergence_const_mul_sub`,
  `relBregman_ratio_iff`.
- Section 2.2 (Definition 2.1, Eq. (12)–(14b), Lemma 2.1, `main.tex:178–204`): `IsSmooth`,
  `IsStronglyConvex`, `isSmooth_iff_quad_upper`, `isStronglyConvex_iff_quad_lower`,
  `isSmooth_iff_convexOn_sub`, `isStronglyConvex_iff_convexOn_sub`,
  `isStronglyConvex_iff_strongConvexOn`, `IsStronglyConvex.convexOn`.

## Formalization Notes

None.
-/

public section

open PaperLib.Optimization.FirstOrder Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2110_15470

/-! ### 1. Notation, Bregman distance, and canonical squared-norm generator -/

section QuadPotential

variable {d : ℕ}

/-- Representation of `bregmanDivergence` on `EuclideanSpace ℝ (Fin d)` in terms of `gradient`:
`D_f(x, y) = f x - f y - ⟪gradient f y, x - y⟫_ℝ`. -/
theorem bregmanDivergence_eq_inner_gradient (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    bregmanDivergence f x y = f x - f y - ⟪gradient f y, x - y⟫_ℝ := by
  rw [bregmanDivergence_def, inner_gradient_left]

/-- The canonical half-squared-norm generator `φ₀(x) = (1 / 2) * ‖x‖ ^ 2` on `ℝ^d`. -/
@[expose] noncomputable def quadPotential (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `quadPotential`. -/
theorem quadPotential_def (x : EuclideanSpace ℝ (Fin d)) :
    quadPotential x = (1 / 2) * ‖x‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem quadPotential_apply (x : EuclideanSpace ℝ (Fin d)) :
    quadPotential x = (1 / 2) * ‖x‖ ^ 2 :=
  rfl

/-- `quadPotential` has gradient `x` at every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem hasGradientAt_quadPotential (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt quadPotential x x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_half_norm_sq x)

/-- `quadPotential` is Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem differentiable_quadPotential :
    Differentiable ℝ (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) :=
  fun x ↦ (hasGradientAt_quadPotential x).differentiableAt

/-- The gradient of `quadPotential` at `x` equals `x`. -/
@[simp, grind =]
theorem gradient_quadPotential (x : EuclideanSpace ℝ (Fin d)) :
    gradient quadPotential x = x :=
  (hasGradientAt_quadPotential x).gradient

/-- The Bregman divergence of `quadPotential` between `x` and `y` equals `(1 / 2) * ‖x - y‖ ^ 2`. -/
@[simp, grind =]
theorem bregmanDivergence_quadPotential (x y : EuclideanSpace ℝ (Fin d)) :
    bregmanDivergence quadPotential x y = (1 / 2) * ‖x - y‖ ^ 2 :=
  bregmanDivergence_half_norm_sq x y

/-- `quadPotential` is convex on `Set.univ`. -/
theorem convexOn_quadPotential :
    ConvexOn ℝ Set.univ (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [convexOn_univ_iff_bregmanDivergence_nonneg differentiable_quadPotential]
  intro x y
  rw [bregmanDivergence_quadPotential]
  positivity

/-- `quadPotential` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_quadPotential :
    StrictConvexOn ℝ Set.univ (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [strictConvexOn_univ_iff_bregmanDivergence_pos differentiable_quadPotential]
  intro x y hxy
  rw [bregmanDivergence_quadPotential]
  have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  positivity

/-- Exact affine-combination identity for `quadPotential` on `ℝ^d`:
`φ₀(λ • x + (1 - λ) • y) = λ * φ₀(x) + (1 - λ) * φ₀(y) - (1 / 2) * λ * (1 - λ) * ‖x - y‖ ^ 2`. -/
theorem quadPotential_affine_comb (x y : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    quadPotential (lam • x + (1 - lam) • y) =
      lam * quadPotential x + (1 - lam) * quadPotential y -
        (1 / 2) * lam * (1 - lam) * ‖x - y‖ ^ 2 := by
  have hsub := norm_sub_sq_real x y
  have hcomb : ‖lam • x + (1 - lam) • y‖ ^ 2 =
      lam * ‖x‖ ^ 2 + (1 - lam) * ‖y‖ ^ 2 - lam * (1 - lam) * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    linear_combination lam * (1 - lam) * hsub
  simp only [quadPotential_apply, hcomb]
  ring

/-- The scaled quadratic potential `z ↦ c * quadPotential z` has gradient `c • x` at `x`. -/
theorem hasGradientAt_const_mul_quadPotential (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ c * quadPotential z) (c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hfd := (hasFDerivAt_half_norm_sq x).const_mul c
  convert hfd using 1
  · ext z
    simp only [quadPotential_apply]
  · ext v
    simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]

/-- The gradient of `z ↦ c * quadPotential z` at `x` equals `c • x`. -/
theorem gradient_const_mul_quadPotential (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ c * quadPotential z) x = c • x :=
  (hasGradientAt_const_mul_quadPotential c x).gradient

/-- For differentiable `f`, `z ↦ c * quadPotential z - f z` has gradient `c • x - gradient f x`. -/
theorem hasGradientAt_const_mul_quadPotential_sub {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ c * quadPotential z - f z) (c • x - gradient f x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_const_mul_quadPotential c x)
  have h2 := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x).hasGradientAt
  convert h1.sub h2 using 1
  ext v
  simp only [sub_apply, innerSL_apply_apply, inner_sub_left]

/-- For differentiable `f`, the gradient of `z ↦ c * quadPotential z - f z` at `x` equals
`c • x - gradient f x`. -/
theorem gradient_const_mul_quadPotential_sub {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ c * quadPotential z - f z) x = c • x - gradient f x :=
  (hasGradientAt_const_mul_quadPotential_sub hf c x).gradient

/-- For differentiable `f`, `z ↦ f z - c * quadPotential z` has gradient `gradient f x - c • x`. -/
theorem hasGradientAt_sub_const_mul_quadPotential {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ f z - c * quadPotential z) (gradient f x - c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x).hasGradientAt
  have h2 := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_const_mul_quadPotential c x)
  convert h1.sub h2 using 1
  ext v
  simp only [sub_apply, innerSL_apply_apply, inner_sub_left]

/-- For differentiable `f`, the gradient of `z ↦ f z - c * quadPotential z` at `x` equals
`gradient f x - c • x`. -/
theorem gradient_sub_const_mul_quadPotential {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ f z - c * quadPotential z) x = gradient f x - c • x :=
  (hasGradientAt_sub_const_mul_quadPotential hf c x).gradient

/-- For differentiable `f`, the gradient of `z ↦ f z + c * quadPotential z` at `x` equals
`gradient f x + c • x`. -/
theorem gradient_add_const_mul_quadPotential {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ f z + c * quadPotential z) x = gradient f x + c • x := by
  have h := gradient_sub_const_mul_quadPotential hf (-c) x
  simpa only [neg_mul, sub_neg_eq_add, neg_smul] using h

end QuadPotential

/-! ### 2. Motivation from gradient descent and relative Bregman bounds -/

section GradientDescentMotivation

variable {d : ℕ}

/-- One gradient descent update `x - (1 / t) • gradient f x` on `ℝ^d` with reciprocal step
parameter `t : ℝ`. -/
@[expose] noncomputable def gradDescentStep (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - (1 / t) • gradient f x

/-- Definitional unfolding of `gradDescentStep`. -/
theorem gradDescentStep_def (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradDescentStep t f x = x - (1 / t) • gradient f x :=
  rfl

@[simp, grind =]
theorem gradDescentStep_apply (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradDescentStep t f x = x - (1 / t) • gradient f x :=
  rfl

/-- The `k`-th gradient descent iterate `(gradDescentStep t f)^[k] x₀` starting from `x₀`. -/
@[expose] noncomputable def gradDescentIter (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (gradDescentStep t f)^[k] x₀

/-- Definitional unfolding of `gradDescentIter`. -/
theorem gradDescentIter_def (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    gradDescentIter t f x₀ k = (gradDescentStep t f)^[k] x₀ :=
  rfl

@[simp, grind =]
theorem gradDescentIter_zero (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    gradDescentIter t f x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem gradDescentIter_succ (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    gradDescentIter t f x₀ (k + 1) = gradDescentStep t f (gradDescentIter t f x₀ k) :=
  Function.iterate_succ_apply' (gradDescentStep t f) k x₀

/-- The quadratic model objective `f xₖ + ⟪gradient f xₖ, x - xₖ⟫_ℝ + (t / 2) * ‖x - xₖ‖ ^ 2`
defining the gradient descent subproblem at `xₖ`. -/
@[expose] noncomputable def quadApproxSubproblem (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₖ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f xₖ + ⟪gradient f xₖ, x - xₖ⟫_ℝ + (t / 2) * ‖x - xₖ‖ ^ 2

/-- Definitional unfolding of `quadApproxSubproblem`. -/
theorem quadApproxSubproblem_def (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₖ x : EuclideanSpace ℝ (Fin d)) :
    quadApproxSubproblem t f xₖ x = f xₖ + ⟪gradient f xₖ, x - xₖ⟫_ℝ + (t / 2) * ‖x - xₖ‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem quadApproxSubproblem_apply (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₖ x : EuclideanSpace ℝ (Fin d)) :
    quadApproxSubproblem t f xₖ x = f xₖ + ⟪gradient f xₖ, x - xₖ⟫_ℝ + (t / 2) * ‖x - xₖ‖ ^ 2 :=
  rfl

private lemma quadApproxSubproblem_eq_completion {t : ℝ} (ht : t ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xₖ x : EuclideanSpace ℝ (Fin d)) :
    quadApproxSubproblem t f xₖ x =
      quadApproxSubproblem t f xₖ (gradDescentStep t f xₖ) +
        (t / 2) * ‖x - gradDescentStep t f xₖ‖ ^ 2 := by
  set g := gradient f xₖ
  set xPlus := gradDescentStep t f xₖ
  have hx_split : x - xₖ = (x - xPlus) - (1 / t) • g := by
    dsimp only [xPlus, gradDescentStep_apply]
    abel
  have hplus_diff : xPlus - xₖ = -((1 / t) • g) := by
    dsimp only [xPlus, gradDescentStep_apply]
    abel
  simp only [quadApproxSubproblem_apply]
  rw [hx_split, hplus_diff, norm_sub_sq_real, norm_neg, inner_sub_right, inner_neg_right,
    inner_smul_right, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_self_eq_norm_sq, real_inner_comm (x - xPlus) g]
  field_simp [ht]
  ring

/-- For `0 < t`, the unique global minimizer of `quadApproxSubproblem t f xₖ` on `ℝ^d` is
`gradDescentStep t f xₖ`. -/
theorem isMinOn_quadApproxSubproblem_iff {t : ℝ} (ht : 0 < t)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xₖ x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (quadApproxSubproblem t f xₖ) Set.univ x ↔ x = gradDescentStep t f xₖ := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin (gradDescentStep t f xₖ)
    rw [quadApproxSubproblem_eq_completion ht.ne' f xₖ x] at hle
    have hsq : ‖x - gradDescentStep t f xₖ‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · rintro rfl y
    rw [quadApproxSubproblem_eq_completion ht.ne' f xₖ y]
    have hnn : 0 ≤ (t / 2) * ‖y - gradDescentStep t f xₖ‖ ^ 2 := by positivity
    linarith

/-- For `0 < t`, `gradDescentStep t f xₖ` globally minimizes `quadApproxSubproblem t f xₖ`. -/
theorem isMinOn_gradDescentStep {t : ℝ} (ht : 0 < t) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₖ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (quadApproxSubproblem t f xₖ) Set.univ (gradDescentStep t f xₖ) :=
  (isMinOn_quadApproxSubproblem_iff ht f xₖ (gradDescentStep t f xₖ)).mpr rfl

/-- The Bregman divergence of the scaled quadratic generator `z ↦ (t / 2) * ‖z‖ ^ 2` equals
`(t / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDivergence_scaled_quadPotential (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    bregmanDivergence (fun z ↦ (t / 2) * ‖z‖ ^ 2) x y = (t / 2) * ‖x - y‖ ^ 2 := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (t / 2) * ‖z‖ ^ 2) =
      fun z ↦ t * quadPotential z := by
    ext z; simp only [quadPotential_apply]; ring
  rw [hfun, bregmanDivergence_const_mul, bregmanDivergence_quadPotential]
  ring

/-- Scale non-invariance of the Bregman divergence difference: for `0 ≤ γ`, multiplying both
potentials by `γ` scales `|D_φ(x, y) - D_f(x, y)|` by `γ`. -/
theorem abs_bregmanDivergence_const_mul_sub {γ : ℝ} (hγ : 0 ≤ γ)
    (φ f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    |bregmanDivergence (fun z ↦ γ * φ z) x y - bregmanDivergence (fun z ↦ γ * f z) x y| =
      γ * |bregmanDivergence φ x y - bregmanDivergence f x y| := by
  rw [bregmanDivergence_const_mul, bregmanDivergence_const_mul, ← mul_sub, abs_mul,
    abs_of_nonneg hγ]

/-- For a differentiable strictly convex reference potential `φ` on `ℝ^d`, the off-diagonal ratio
sandwich `μ ≤ D_f(x, y) / D_φ(x, y) ≤ L` (`x ≠ y`) is equivalent to the global product sandwich
`μ * D_φ(x, y) ≤ D_f(x, y) ≤ L * D_φ(x, y)` (relative strong convexity and relative smoothness). -/
theorem relBregman_ratio_iff {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ_strict : StrictConvexOn ℝ Set.univ φ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ L : ℝ) :
    (∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
        μ ≤ bregmanDivergence f x y / bregmanDivergence φ x y ∧
          bregmanDivergence f x y / bregmanDivergence φ x y ≤ L) ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        μ * bregmanDivergence φ x y ≤ bregmanDivergence f x y ∧
          bregmanDivergence f x y ≤ L * bregmanDivergence φ x y := by
  have hpos : ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y → 0 < bregmanDivergence φ x y :=
    (strictConvexOn_univ_iff_bregmanDivergence_pos hφ_diff).mp hφ_strict
  constructor
  · intro hrat x y
    by_cases hxy : x = y
    · subst hxy
      simp
    · obtain ⟨hlow, hupp⟩ := hrat x y hxy
      exact ⟨(le_div_iff₀ (hpos x y hxy)).mp hlow, (div_le_iff₀ (hpos x y hxy)).mp hupp⟩
  · intro hprod x y hxy
    obtain ⟨hlow, hupp⟩ := hprod x y
    exact ⟨(le_div_iff₀ (hpos x y hxy)).mpr hlow, (div_le_iff₀ (hpos x y hxy)).mpr hupp⟩

end GradientDescentMotivation

/-! ### 3. Smoothness and strong convexity via Bregman divergence -/

section SmoothAndStronglyConvex

variable {d : ℕ}

/-- Bregman-distance `L`-smoothness on `ℝ^d`: `D_f(x, y) ≤ L * D_{φ₀}(x, y)` for all `x, y`. -/
@[expose] def IsSmooth (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d),
    bregmanDivergence f x y ≤ L * bregmanDivergence quadPotential x y

/-- Definitional unfolding of `IsSmooth`. -/
theorem isSmooth_def (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmooth L f =
      ∀ x y : EuclideanSpace ℝ (Fin d),
        bregmanDivergence f x y ≤ L * bregmanDivergence quadPotential x y :=
  rfl

@[simp, grind =]
theorem isSmooth_iff {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmooth L f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        bregmanDivergence f x y ≤ L * bregmanDivergence quadPotential x y :=
  Iff.rfl

/-- Bregman-distance `μ`-strong convexity on `ℝ^d`: `μ * D_{φ₀}(x, y) ≤ D_f(x, y)` for all
`x, y`. -/
@[expose] def IsStronglyConvex (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d),
    μ * bregmanDivergence quadPotential x y ≤ bregmanDivergence f x y

/-- Definitional unfolding of `IsStronglyConvex`. -/
theorem isStronglyConvex_def (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyConvex μ f =
      ∀ x y : EuclideanSpace ℝ (Fin d),
        μ * bregmanDivergence quadPotential x y ≤ bregmanDivergence f x y :=
  rfl

@[simp, grind =]
theorem isStronglyConvex_iff {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyConvex μ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        μ * bregmanDivergence quadPotential x y ≤ bregmanDivergence f x y :=
  Iff.rfl

/-- Equivalence between Bregman `L`-smoothness and the textbook quadratic upper bound
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem isSmooth_iff_quad_upper {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmooth L f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  rw [isSmooth_iff]
  constructor
  · intro h x y
    have hxy := h y x
    rw [bregmanDivergence_quadPotential, bregmanDivergence_eq_inner_gradient] at hxy
    linarith
  · intro h x y
    have hyx := h y x
    rw [bregmanDivergence_quadPotential, bregmanDivergence_eq_inner_gradient]
    linarith

/-- Equivalence between Bregman `μ`-strong convexity and the textbook quadratic lower bound
`f x + ⟪gradient f x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem isStronglyConvex_iff_quad_lower {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyConvex μ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  rw [isStronglyConvex_iff]
  constructor
  · intro h x y
    have hxy := h y x
    rw [bregmanDivergence_quadPotential, bregmanDivergence_eq_inner_gradient] at hxy
    linarith
  · intro h x y
    have hyx := h y x
    rw [bregmanDivergence_quadPotential, bregmanDivergence_eq_inner_gradient]
    linarith

/-- For a differentiable function `f : ℝ^d → ℝ`, `f` is `L`-smooth if and only if
`x ↦ L * quadPotential x - f x` is convex on `ℝ^d`. -/
theorem isSmooth_iff_convexOn_sub {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) :
    IsSmooth L f ↔ ConvexOn ℝ Set.univ (fun x ↦ L * quadPotential x - f x) := by
  have hdiff : Differentiable ℝ (fun x ↦ L * quadPotential x - f x) :=
    (differentiable_quadPotential.const_mul L).sub hf
  rw [convexOn_univ_iff_bregmanDivergence_nonneg hdiff, isSmooth_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hlin : bregmanDivergence (fun z ↦ L * quadPotential z - f z) x y =
      L * bregmanDivergence quadPotential x y - bregmanDivergence f x y := by
    have heq : (fun z ↦ L * quadPotential z - f z) =
        fun z ↦ L * quadPotential z + (-1) * f z := by ext z; ring
    rw [heq, bregmanDivergence_linear_comb (differentiable_quadPotential y) (hf y)]
    ring
  rw [hlin, sub_nonneg]

/-- For a differentiable function `f : ℝ^d → ℝ`, `f` is `μ`-strongly convex if and only if
`x ↦ f x - μ * quadPotential x` is convex on `ℝ^d`. -/
theorem isStronglyConvex_iff_convexOn_sub {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) :
    IsStronglyConvex μ f ↔ ConvexOn ℝ Set.univ (fun x ↦ f x - μ * quadPotential x) := by
  have hdiff : Differentiable ℝ (fun x ↦ f x - μ * quadPotential x) :=
    hf.sub (differentiable_quadPotential.const_mul μ)
  rw [convexOn_univ_iff_bregmanDivergence_nonneg hdiff, isStronglyConvex_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hlin : bregmanDivergence (fun z ↦ f z - μ * quadPotential z) x y =
      bregmanDivergence f x y - μ * bregmanDivergence quadPotential x y := by
    have heq : (fun z ↦ f z - μ * quadPotential z) =
        fun z ↦ 1 * f z + (-μ) * quadPotential z := by ext z; ring
    rw [heq, bregmanDivergence_linear_comb (hf y) (differentiable_quadPotential y)]
    ring
  rw [hlin, sub_nonneg]

/-- For a differentiable function `f : ℝ^d → ℝ`, `IsStronglyConvex μ f` agrees with Mathlib's
`StrongConvexOn Set.univ μ f`. -/
theorem isStronglyConvex_iff_strongConvexOn {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) :
    IsStronglyConvex μ f ↔ StrongConvexOn Set.univ μ f := by
  rw [isStronglyConvex_iff_convexOn_sub hf, strongConvexOn_iff_convex]
  have hfun : (fun x ↦ f x - μ * quadPotential x) =
      fun x ↦ f x - μ / 2 * ‖x‖ ^ 2 := by
    ext x; simp only [quadPotential_apply]; ring
  rw [hfun]

/-- Every differentiable `μ`-strongly convex function with `0 ≤ μ` is convex on `ℝ^d`. -/
theorem IsStronglyConvex.convexOn {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 ≤ μ) (hsc : IsStronglyConvex μ f) :
    ConvexOn ℝ Set.univ f :=
  strongConvexOn_zero.mp (((isStronglyConvex_iff_strongConvexOn hf).mp hsc).mono hμ)

/-- `quadPotential` is `1`-smooth and `1`-strongly convex on `ℝ^d`. -/
theorem isSmooth_and_isStronglyConvex_quadPotential :
    IsSmooth 1 (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      IsStronglyConvex 1 (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> simp

/-- For `d > 0`, `quadPotential` on `ℝ^d` is not `L`-smooth for `L < 1` and not `μ`-strongly
convex for `1 < μ`. -/
theorem not_isSmooth_and_not_isStronglyConvex_quadPotential_of_lt {d : ℕ} (hd : 0 < d)
    {L μ : ℝ} (hL : L < 1) (hμ : 1 < μ) :
    ¬ IsSmooth L (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      ¬ IsStronglyConvex μ (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨fun hs ↦ ?_, fun hsc ↦ ?_⟩
  · have h := hs e 0
    simp only [bregmanDivergence_quadPotential, sub_zero, he, one_pow, mul_one] at h
    linarith
  · have h := hsc e 0
    simp only [bregmanDivergence_quadPotential, sub_zero, he, one_pow, mul_one] at h
    linarith

end SmoothAndStronglyConvex

end Papers.arxiv_2110_15470
