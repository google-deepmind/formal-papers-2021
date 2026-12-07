module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Zhang, Jiani Wang, Hui Zhang, "New
   insights in smoothness and strong convexity with improved convergence of gradient descent",
   arXiv:2110.15470, https://arxiv.org/abs/2110.15470. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15470.Defs

import Papers.arxiv_2110_15470.Duality
import Papers.arxiv_2110_15470.StrongConvexity

/-!
# Primal Gradient Bounds for Strong Convexity, Counterexamples, and Repaired Equivalences

This module formalizes Corollary 3.3 in Section 3.2 of Lu Zhang, Jiani Wang, and Hui Zhang,
*New insights in smoothness and strong convexity with improved convergence of gradient descent*
(`arXiv:2110.15470`, 2021-10-28, `main.tex:331–342`), directly on `EuclideanSpace ℝ (Fin d)`.

We establish:
1. Unconditional forward necessity of the three primal gradient inequalities (Eq. (22a)–(22c))
   for every differentiable `μ`-strongly convex function (`0 < μ`).
2. Explicit counterexamples showing that reverse sufficiency fails without convexity (concave
   quadratic `x ↦ -μ * quadPotential x`) and, for Eq. (22a) and Eq. (22b), even for
   convex differentiable functions whose gradient is not surjective (`f(x₁, x₂) = μ * x₁ ^ 2` on
   `ℝ²`).
3. Sharp repaired equivalences restoring bi-implication under `ConvexOn ℝ Set.univ f` for
   Eq. (22c) and under `ConvexOn ℝ Set.univ f ∧ Function.Surjective (gradient f)` for
   Eq. (22a) and Eq. (22b).

## Main declarations

- **Unconditional forward necessity**:
  - `Papers.arxiv_2110_15470.IsStronglyConvex.inner_grad_le_inv_norm_sq`,
    `Papers.arxiv_2110_15470.IsStronglyConvex.apply_le_add_inner_add_inv_norm_grad_sq`,
    `Papers.arxiv_2110_15470.IsStronglyConvex.mul_norm_le_norm_grad_sub`.
- **Counterexamples to unguarded sufficiency**:
  - `Papers.arxiv_2110_15470.counterexample_cor3_3_concave_quadratic`,
    `Papers.arxiv_2110_15470.counterexample_cor3_3_convex_deficient_rank`.
- **Sharp repaired equivalences**:
  - `Papers.arxiv_2110_15470.isStronglyConvex_iff_convexOn_and_norm_grad_ge`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_convexOn_surjective_and_psc1`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_convexOn_surjective_and_psc2`,
    `Papers.arxiv_2110_15470.isStronglyConvex_primal_grad_repaired_tfae`.

## Source correspondence

Read against `main.tex` (`arXiv:2110.15470`, Section 3.2, Corollary 3.3, Eq. (22a)–(22c),
`main.tex:331–342`).

## Formalization Notes

In Section 3.2's Corollary 3.3 (`main.tex:331–340`), necessity of Eq. (22a)–(22c) for `μ`-strong
convexity holds unconditionally for every differentiable `f : ℝ^d → ℝ` and `0 < μ`, whereas
sufficiency requires additional standing hypotheses omitted from the statement:
- Without convexity of `f`, the concave quadratic `f(x) = -(μ / 2) * ‖x‖ ^ 2` on `ℝ^d` (`d > 0`)
  satisfies all three inequalities Eq. (22a)–(22c) yet is not `μ`-strongly convex
  (`counterexample_cor3_3_concave_quadratic`); adding `ConvexOn ℝ Set.univ f` makes Eq. (22c)
  necessary and sufficient (`isStronglyConvex_iff_convexOn_and_norm_grad_ge`).
- Even when `f` is convex and differentiable, the rank-deficient quadratic `f(x₁, x₂) = μ * x₁ ^ 2`
  on `ℝ²` satisfies Eq. (22a) and Eq. (22b) without being `μ`-strongly convex because the
  substitution `∇f*(u) = x, ∇f*(v) = y` in the omitted proof requires `gradient f` to range over
  all of `ℝ^d` (`counterexample_cor3_3_convex_deficient_rank`); adding `ConvexOn ℝ Set.univ f` and
  `Function.Surjective (gradient f)` makes Eq. (22a) and Eq. (22b) necessary and sufficient
  (`isStronglyConvex_iff_convexOn_surjective_and_psc1`,
  `isStronglyConvex_iff_convexOn_surjective_and_psc2`).
-/

public section

open PaperLib.Optimization.FirstOrder Set
open scoped InnerProductSpace

namespace Papers.arxiv_2110_15470

section PrimalGradientCorollary

variable {d : ℕ}

/-! ### 1. Unconditional forward primal gradient bounds -/

/-- **Forward gradient-cocoercivity upper bound**: if `f : ℝ^d → ℝ` is differentiable and
`μ`-strongly convex with `0 < μ`, then
`⟪gradient f x - gradient f y, x - y⟫_ℝ ≤ (1 / μ) * ‖gradient f x - gradient f y‖ ^ 2` for all
`x, y ∈ ℝ^d`. -/
theorem IsStronglyConvex.inner_grad_le_inv_norm_sq {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ) (hsc : IsStronglyConvex μ f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤ (1 / μ) * ‖gradient f x - gradient f y‖ ^ 2 := by
  have hgamma : InGammaClass f := hsc.inGammaClass hf hμ
  have hmono := ((isStronglyConvex_iff_conj_grad_mono hf hμ).mp hsc).2.2
    (gradient f x) (gradient f y)
  rw [hgamma.gradient_conjReal_gradient x, hgamma.gradient_conjReal_gradient y,
    real_inner_comm] at hmono
  exact hmono

/-- **Forward primal gradient upper bound**: if `f : ℝ^d → ℝ` is differentiable and `μ`-strongly
convex with `0 < μ`, then
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * μ)) * ‖gradient f x - gradient f y‖ ^ 2` for all
`x, y ∈ ℝ^d`. -/
theorem IsStronglyConvex.apply_le_add_inner_add_inv_norm_grad_sq {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ) (hsc : IsStronglyConvex μ f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * μ)) * ‖gradient f x - gradient f y‖ ^ 2 := by
  have hgamma : InGammaClass f := hsc.inGammaClass hf hμ
  have hquad := ((isStronglyConvex_iff_conj_quad_upper hf hμ).mp hsc).2.2
    (gradient f x) (gradient f y)
  rw [hgamma.gradient_conjReal_gradient y,
    conjReal_gradient_eq hgamma.convexOn hgamma.differentiable x,
    conjReal_gradient_eq hgamma.convexOn hgamma.differentiable y] at hquad
  have hinner : ⟪x, gradient f x⟫_ℝ - (⟪y, gradient f y⟫_ℝ +
      ⟪y, gradient f x - gradient f y⟫_ℝ) = -⟪gradient f x, y - x⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, real_inner_comm x (gradient f x),
      real_inner_comm y (gradient f x)]
    ring
  linarith

/-- **Forward gradient expansion lower bound**: if `f : ℝ^d → ℝ` is differentiable and `μ`-strongly
convex with `0 < μ`, then `μ * ‖x - y‖ ≤ ‖gradient f x - gradient f y‖` for all `x, y ∈ ℝ^d`. -/
theorem IsStronglyConvex.mul_norm_le_norm_grad_sub {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ) (hsc : IsStronglyConvex μ f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    μ * ‖x - y‖ ≤ ‖gradient f x - gradient f y‖ := by
  have hsq : (μ * ‖x - y‖) ^ 2 ≤ ‖gradient f x - gradient f y‖ ^ 2 := by
    have hlow := (isStronglyConvex_iff_grad_mono_lower hf).mp hsc x y
    have hupp := hsc.inner_grad_le_inv_norm_sq hf hμ x y
    have hprod : μ * (μ * ‖x - y‖ ^ 2) ≤ μ * ((1 / μ) * ‖gradient f x - gradient f y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hlow.trans hupp) hμ.le
    have hcancel : μ * ((1 / μ) * ‖gradient f x - gradient f y‖ ^ 2) =
        ‖gradient f x - gradient f y‖ ^ 2 := by
      field_simp [hμ.ne']
    nlinarith
  exact (sq_le_sq₀ (mul_nonneg hμ.le (norm_nonneg _)) (norm_nonneg _)).mp hsq

/-! ### 2. Counterexamples to unguarded sufficiency -/

/-- **Concave quadratic counterexample to unguarded sufficiency of primal gradient bounds**: for
`d > 0` and `0 < μ`, `f(x) = -μ * quadPotential x` is differentiable and satisfies all three primal
gradient inequalities on `ℝ^d`, yet is not `μ`-strongly convex. -/
theorem counterexample_cor3_3_concave_quadratic {d : ℕ} [NeZero d] {μ : ℝ} (hμ : 0 < μ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -μ * quadPotential x
    Differentiable ℝ f ∧
      (∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤
          (1 / μ) * ‖gradient f x - gradient f y‖ ^ 2) ∧
      (∀ x y : EuclideanSpace ℝ (Fin d),
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
          (1 / (2 * μ)) * ‖gradient f x - gradient f y‖ ^ 2) ∧
      (∀ x y : EuclideanSpace ℝ (Fin d),
        μ * ‖x - y‖ ≤ ‖gradient f x - gradient f y‖) ∧
      ¬ IsStronglyConvex μ f := by
  intro f
  have hf_diff : Differentiable ℝ f := differentiable_quadPotential.const_mul (-μ)
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin d), gradient f x = (-μ) • x :=
    fun x ↦ gradient_const_mul_quadPotential (-μ) x
  refine ⟨hf_diff, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [hgrad_eq x, hgrad_eq y, ← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hμ]
    have hnn : 0 ≤ (1 / μ) * (μ * ‖x - y‖) ^ 2 := by positivity
    have hle : (-μ) * ‖x - y‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x - y‖]
    linarith
  · intro x y
    rw [hgrad_eq x, hgrad_eq y, ← smul_sub, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hμ]
    simp only [f, quadPotential_apply]
    have hnorm : (μ / 2) * (‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ) = (μ / 2) * ‖x - y‖ ^ 2 := by
      congr 1
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have h1 : (1 / (2 * μ)) * (μ * ‖x - y‖) ^ 2 = (μ / 2) * ‖x - y‖ ^ 2 := by
      field_simp [hμ.ne']
    rw [h1]
    have hnn : 0 ≤ (μ / 2) * ‖x - y‖ ^ 2 := by positivity
    linarith
  · intro x y
    rw [hgrad_eq x, hgrad_eq y, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hμ]
  · intro hsc
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hmono := (isStronglyConvex_iff_grad_mono_lower hf_diff).mp hsc e 0
    rw [hgrad_eq e, hgrad_eq 0, smul_zero, sub_zero, sub_zero, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he] at hmono
    linarith

/-- **Rank-deficient convex quadratic counterexample to unguarded sufficiency of primal gradient
cocoercivity and quadratic upper bounds**: for `0 < μ`, `f(x₁, x₂) = μ * x₁ ^ 2` on `ℝ²` is
differentiable, convex, and non-constant, and satisfies both gradient-squared upper inequalities
for all `x, y ∈ ℝ²`, yet is not `μ`-strongly convex because `gradient f` is not surjective. -/
theorem counterexample_cor3_3_convex_deficient_rank {μ : ℝ} (hμ : 0 < μ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ μ * (x 0) ^ 2
    Differentiable ℝ f ∧
      ConvexOn ℝ Set.univ f ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), f x ≠ f 0) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤
          (1 / μ) * ‖gradient f x - gradient f y‖ ^ 2) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
          (1 / (2 * μ)) * ‖gradient f x - gradient f y‖ ^ 2) ∧
      ¬ IsStronglyConvex μ f := by
  intro f
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hproj : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪e0, w⟫_ℝ = w 0 := fun w ↦ by
    simp [e0, EuclideanSpace.inner_single_left]
  have hf_eq : ∀ x : EuclideanSpace ℝ (Fin 2), f x = μ * ⟪e0, x⟫_ℝ ^ 2 := fun x ↦ by
    rw [hproj]
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt f ((2 * μ * x 0) • e0) x :=
    fun x ↦ by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      have hl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪e0, z⟫_ℝ)
          (innerSL ℝ e0) x := (innerSL ℝ e0).hasFDerivAt
      have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ μ * ⟪e0, z⟫_ℝ ^ 2)
          ((2 * μ * ⟪e0, x⟫_ℝ) • innerSL ℝ e0) x := by
        have hp := (hl.mul hl).const_mul μ
        convert hp using 1
        · ext z
          change μ * ⟪e0, z⟫_ℝ ^ 2 = μ * (⟪e0, z⟫_ℝ * ⟪e0, z⟫_ℝ)
          ring
        · ext w
          simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, hproj]
          ring
      rw [show f = fun z ↦ μ * ⟪e0, z⟫_ℝ ^ 2 from funext hf_eq]
      convert hsq using 1
      ext w
      simp [hproj]
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_grad x).differentiableAt
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 2), gradient f x = (2 * μ * x 0) • e0 :=
    fun x ↦ (hf_grad x).gradient
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [convexOn_univ_iff_grad_mono hf_diff]
    intro x y
    rw [hgrad_eq x, hgrad_eq y, ← sub_smul, real_inner_smul_left, hproj, PiLp.sub_apply]
    have hsq_eq : (2 * μ * x 0 - 2 * μ * y 0) * (x 0 - y 0) = 2 * μ * (x 0 - y 0) ^ 2 := by ring
    rw [hsq_eq]
    positivity
  refine ⟨hf_diff, hf_conv, ⟨e0, ?_⟩, ?_, ?_, ?_⟩
  · have hf0 : f 0 = 0 := by simp [f]
    have hfe0 : f e0 = μ := by simp [f, e0]
    rw [hfe0, hf0]
    exact hμ.ne'
  · intro x y
    rw [hgrad_eq x, hgrad_eq y, ← sub_smul, real_inner_smul_left, hproj, PiLp.sub_apply,
      norm_smul, Real.norm_eq_abs, he0_norm, mul_one, sq_abs]
    have h1 : (1 / μ) * (2 * μ * x 0 - 2 * μ * y 0) ^ 2 = 4 * μ * (x 0 - y 0) ^ 2 := by
      field_simp [hμ.ne']
      ring
    have h2 : (2 * μ * x 0 - 2 * μ * y 0) * (x 0 - y 0) = 2 * μ * (x 0 - y 0) ^ 2 := by ring
    rw [h1, h2]
    nlinarith [sq_nonneg (x 0 - y 0)]
  · intro x y
    rw [hgrad_eq x, hgrad_eq y, ← sub_smul, real_inner_smul_left, hproj, PiLp.sub_apply,
      norm_smul, Real.norm_eq_abs, he0_norm, mul_one, sq_abs]
    simp only [f]
    have h1 : (1 / (2 * μ)) * (2 * μ * x 0 - 2 * μ * y 0) ^ 2 = 2 * μ * (x 0 - y 0) ^ 2 := by
      field_simp [hμ.ne']
    rw [h1]
    nlinarith [sq_nonneg (x 0 - y 0)]
  · intro hsc
    have hmono := (isStronglyConvex_iff_grad_mono_lower hf_diff).mp hsc e1 0
    have he1_0 : e1 0 = 0 := by simp [e1]
    have he1_norm : ‖e1‖ = 1 := by simp [e1]
    rw [hgrad_eq e1, hgrad_eq 0, he1_0, PiLp.zero_apply, mul_zero, zero_smul, sub_zero,
      sub_zero, inner_zero_left, he1_norm, one_pow, mul_one] at hmono
    linarith

/-! ### 3. Sharp repaired equivalences -/

/-- **Sharp repaired equivalence for gradient expansion**: for a differentiable function
`f : ℝ^d → ℝ` and `0 < μ`, `f` is `μ`-strongly convex if and only if `f` is convex on `ℝ^d` and
`μ * ‖x - y‖ ≤ ‖gradient f x - gradient f y‖` for all `x, y ∈ ℝ^d`. -/
theorem isStronglyConvex_iff_convexOn_and_norm_grad_ge {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (hμ : 0 < μ) :
    IsStronglyConvex μ f ↔
      ConvexOn ℝ Set.univ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), μ * ‖x - y‖ ≤ ‖gradient f x - gradient f y‖ := by
  constructor
  · intro hsc
    exact ⟨hsc.convexOn hf hμ.le, hsc.mul_norm_le_norm_grad_sub hf hμ⟩
  · rintro ⟨hf_conv, hgrad_ge⟩
    rw [isStronglyConvex_iff_grad_mono_lower hf]
    intro x y
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (‖x - y‖ ^ 2 + 1)
    have hε_pos : 0 < ε := by positivity
    let fε : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f z + ε * quadPotential z
    have hfε_gamma : InGammaClass fε := inGammaClass_add_quadPotential hf_conv hf hε_pos
    have hfε_grad : ∀ z : EuclideanSpace ℝ (Fin d), gradient fε z = gradient f z + ε • z :=
      fun z ↦ gradient_add_const_mul_quadPotential hf ε z
    have hfε_exp : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
        μ * ‖z₁ - z₂‖ ≤ ‖gradient fε z₁ - gradient fε z₂‖ := by
      intro z₁ z₂
      have hmono_f : 0 ≤ ⟪gradient f z₁ - gradient f z₂, z₁ - z₂⟫_ℝ :=
        (convexOn_univ_iff_grad_mono hf).mp hf_conv z₁ z₂
      have hexp : ‖gradient fε z₁ - gradient fε z₂‖ ^ 2 =
          ‖gradient f z₁ - gradient f z₂‖ ^ 2 +
            2 * ε * ⟪gradient f z₁ - gradient f z₂, z₁ - z₂⟫_ℝ +
            ε ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
        rw [hfε_grad z₁, hfε_grad z₂,
          show (gradient f z₁ + ε • z₁) - (gradient f z₂ + ε • z₂) =
            (gradient f z₁ - gradient f z₂) + ε • (z₁ - z₂) by module,
          norm_add_sq_real, norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow,
          real_inner_smul_right]
        ring
      have hsq_ge : (μ * ‖z₁ - z₂‖) ^ 2 ≤ ‖gradient f z₁ - gradient f z₂‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hgrad_ge z₁ z₂) 2
      have hsq_tot : (μ * ‖z₁ - z₂‖) ^ 2 ≤ ‖gradient fε z₁ - gradient fε z₂‖ ^ 2 := by
        nlinarith [sq_nonneg (ε * ‖z₁ - z₂‖), mul_nonneg hε_pos.le hmono_f]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_tot
    have hconj_lip : ∀ u v : EuclideanSpace ℝ (Fin d),
        ‖gradient (conjReal fε) u - gradient (conjReal fε) v‖ ≤ (1 / μ) * ‖u - v‖ := by
      intro u v
      have h := hfε_exp (gradient (conjReal fε) u) (gradient (conjReal fε) v)
      rw [hfε_gamma.gradient_gradient_conjReal u, hfε_gamma.gradient_gradient_conjReal v] at h
      exact (le_div_iff₀ hμ).mpr (by linarith) |>.trans_eq (by ring)
    have hconj_mono : ∀ u v : EuclideanSpace ℝ (Fin d),
        ⟪gradient (conjReal fε) u - gradient (conjReal fε) v, u - v⟫_ℝ ≤
          (1 / μ) * ‖u - v‖ ^ 2 := by
      intro u v
      calc ⟪gradient (conjReal fε) u - gradient (conjReal fε) v, u - v⟫_ℝ
          ≤ ‖gradient (conjReal fε) u - gradient (conjReal fε) v‖ * ‖u - v‖ :=
            real_inner_le_norm _ _
        _ ≤ ((1 / μ) * ‖u - v‖) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (hconj_lip u v) (norm_nonneg _)
        _ = (1 / μ) * ‖u - v‖ ^ 2 := by ring
    have hfε_sc : IsStronglyConvex μ fε :=
      (isStronglyConvex_iff_conj_grad_mono hfε_gamma.differentiable hμ).mpr
        ⟨hfε_gamma.conj_ne_top, hfε_gamma.differentiable_conjReal, hconj_mono⟩
    have hineq := (isStronglyConvex_iff_grad_mono_lower hfε_gamma.differentiable).mp hfε_sc x y
    rw [hfε_grad x, hfε_grad y,
      show (gradient f x + ε • x) - (gradient f y + ε • y) =
        (gradient f x - gradient f y) + ε • (x - y) by module,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hineq
    have hε_bound : ε * ‖x - y‖ ^ 2 ≤ δ := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖x - y‖]
    linarith

private lemma conjReal_quad_sandwich_of_section {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hμ : 0 < μ)
    (hσ_sub : ∀ u u' : EuclideanSpace ℝ (Fin d),
      conjReal f u + ⟪u' - u, σ u⟫_ℝ ≤ conjReal f u')
    (hσ_mono : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪σ u - σ v, u - v⟫_ℝ ≤ (1 / μ) * ‖u - v‖ ^ 2)
    (u v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ conjReal f u - conjReal f v - ⟪σ v, u - v⟫_ℝ ∧
      conjReal f u - conjReal f v - ⟪σ v, u - v⟫_ℝ ≤ (1 / (2 * μ)) * ‖u - v‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hlow := hσ_sub v u
    rw [real_inner_comm] at hlow
    linarith
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 / (2 * μ)) * ‖u - v‖ ^ 2 / δ)
    let N : ℕ := M + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos M
    let pt : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ v + ((k : ℝ) / (N : ℝ)) • (u - v)
    have hpt_zero : pt 0 = v := by simp [pt]
    have hpt_N : pt N = u := by
      dsimp only [pt]
      rw [div_self hN_pos.ne', one_smul, add_sub_cancel]
    have hstep_diff : ∀ k : ℕ, pt (k + 1) - pt k = (1 / (N : ℝ)) • (u - v) := fun k ↦ by
      dsimp only [pt]
      push_cast
      have hscalar : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
      rw [add_sub_add_left_eq_sub, ← sub_smul, hscalar]
    have hstep_bound : ∀ k : ℕ,
        conjReal f (pt (k + 1)) - conjReal f (pt k) ≤
          (1 / (N : ℝ)) * ⟪σ v, u - v⟫_ℝ +
            (((k : ℝ) + 1) / ((N : ℝ) ^ 2 * μ)) * ‖u - v‖ ^ 2 := by
      intro k
      have hsub := hσ_sub (pt (k + 1)) (pt k)
      have hneg_diff : pt k - pt (k + 1) = -(1 / (N : ℝ)) • (u - v) := by
        rw [← neg_sub, hstep_diff, neg_smul]
      rw [hneg_diff, real_inner_smul_left] at hsub
      have h1 : conjReal f (pt (k + 1)) - conjReal f (pt k) ≤
          (1 / (N : ℝ)) * ⟪u - v, σ (pt (k + 1))⟫_ℝ := by linarith
      have hpt_sub : pt (k + 1) - v = (((k : ℝ) + 1) / (N : ℝ)) • (u - v) := by
        dsimp only [pt]
        push_cast
        exact add_sub_cancel_left _ _
      let t : ℝ := ((k : ℝ) + 1) / (N : ℝ)
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have hm := hσ_mono (pt (k + 1)) v
      rw [hpt_sub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        mul_pow] at hm
      have hm_div : ⟪σ (pt (k + 1)) - σ v, u - v⟫_ℝ ≤ (t / μ) * ‖u - v‖ ^ 2 := by
        have hmul_le : t * ⟪σ (pt (k + 1)) - σ v, u - v⟫_ℝ ≤
            t * ((t / μ) * ‖u - v‖ ^ 2) := by
          calc t * ⟪σ (pt (k + 1)) - σ v, u - v⟫_ℝ
              ≤ (1 / μ) * (t ^ 2 * ‖u - v‖ ^ 2) := hm
            _ = t * ((t / μ) * ‖u - v‖ ^ 2) := by ring
        exact le_of_mul_le_mul_left hmul_le ht_pos
      have hsplit : ⟪u - v, σ (pt (k + 1))⟫_ℝ =
          ⟪σ v, u - v⟫_ℝ + ⟪σ (pt (k + 1)) - σ v, u - v⟫_ℝ := by
        have hvec : σ (pt (k + 1)) = σ v + (σ (pt (k + 1)) - σ v) := by abel
        calc ⟪u - v, σ (pt (k + 1))⟫_ℝ
            = ⟪u - v, σ v + (σ (pt (k + 1)) - σ v)⟫_ℝ := by rw [← hvec]
          _ = ⟪u - v, σ v⟫_ℝ + ⟪u - v, σ (pt (k + 1)) - σ v⟫_ℝ := inner_add_right _ _ _
          _ = ⟪σ v, u - v⟫_ℝ + ⟪σ (pt (k + 1)) - σ v, u - v⟫_ℝ := by
              rw [real_inner_comm (σ v), real_inner_comm (σ (pt (k + 1)) - σ v)]
      have h2 : (1 / (N : ℝ)) * ⟪u - v, σ (pt (k + 1))⟫_ℝ ≤
          (1 / (N : ℝ)) * ⟪σ v, u - v⟫_ℝ +
            (1 / (N : ℝ)) * ((t / μ) * ‖u - v‖ ^ 2) := by
        rw [hsplit, mul_add]
        gcongr
      have hcoef : (1 / (N : ℝ)) * ((t / μ) * ‖u - v‖ ^ 2) =
          (((k : ℝ) + 1) / ((N : ℝ) ^ 2 * μ)) * ‖u - v‖ ^ 2 := by
        dsimp only [t]
        field_simp [hN_pos.ne', hμ.ne']
      linarith
    have htel : conjReal f (pt N) - conjReal f (pt 0) =
        ∑ k ∈ Finset.range N, (conjReal f (pt (k + 1)) - conjReal f (pt k)) :=
      (Finset.sum_range_sub (fun k ↦ conjReal f (pt k)) N).symm
    have hsum_le : ∑ k ∈ Finset.range N, (conjReal f (pt (k + 1)) - conjReal f (pt k)) ≤
        ∑ k ∈ Finset.range N,
          ((1 / (N : ℝ)) * ⟪σ v, u - v⟫_ℝ +
            (((k : ℝ) + 1) / ((N : ℝ) ^ 2 * μ)) * ‖u - v‖ ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ hstep_bound k
    have hsum_const : ∑ _k ∈ Finset.range N, ((1 / (N : ℝ)) * ⟪σ v, u - v⟫_ℝ) =
        ⟪σ v, u - v⟫_ℝ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    have hsum_arith : ∑ k ∈ Finset.range N, ((k : ℝ) + 1) =
        (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      have hnat : (∑ k ∈ Finset.range N, (k + 1) : ℕ) * 2 = N * (N + 1) := by
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, add_mul]
          linarith
      have hreal : (∑ k ∈ Finset.range N, ((k : ℝ) + 1)) * 2 = (N : ℝ) * ((N : ℝ) + 1) := by
        exact_mod_cast hnat
      linarith
    have hsum_quad : ∑ k ∈ Finset.range N,
        ((((k : ℝ) + 1) / ((N : ℝ) ^ 2 * μ)) * ‖u - v‖ ^ 2) =
          (1 / (2 * μ)) * ‖u - v‖ ^ 2 +
            ((1 / (2 * μ)) * ‖u - v‖ ^ 2) / (N : ℝ) := by
      have hfactor : ∑ k ∈ Finset.range N,
          ((((k : ℝ) + 1) / ((N : ℝ) ^ 2 * μ)) * ‖u - v‖ ^ 2) =
            (∑ k ∈ Finset.range N, ((k : ℝ) + 1)) *
              (‖u - v‖ ^ 2 / ((N : ℝ) ^ 2 * μ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hfactor, hsum_arith]
      field_simp [hN_pos.ne', hμ.ne']
    rw [Finset.sum_add_distrib, hsum_const, hsum_quad] at hsum_le
    rw [hpt_N, hpt_zero] at htel
    have herr_lt : ((1 / (2 * μ)) * ‖u - v‖ ^ 2) / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hN_pos]
      have hMN : (M : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
      have hM' : (1 / (2 * μ)) * ‖u - v‖ ^ 2 < δ * (M : ℝ) := by
        have := (div_lt_iff₀ hδ).mp hM
        linarith
      nlinarith
    linarith

/-- **Sharp repaired equivalence for primal gradient cocoercivity**: for a differentiable function
`f : ℝ^d → ℝ` and `0 < μ`, `f` is `μ`-strongly convex if and only if `f` is convex on `ℝ^d`,
`gradient f` is surjective onto `ℝ^d`, and
`⟪gradient f x - gradient f y, x - y⟫_ℝ ≤ (1 / μ) * ‖gradient f x - gradient f y‖ ^ 2` for all
`x, y ∈ ℝ^d`. -/
theorem isStronglyConvex_iff_convexOn_surjective_and_psc1 {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (hμ : 0 < μ) :
    IsStronglyConvex μ f ↔
      ConvexOn ℝ Set.univ f ∧
        Function.Surjective (gradient f) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤
            (1 / μ) * ‖gradient f x - gradient f y‖ ^ 2 := by
  constructor
  · intro hsc
    have hgamma := hsc.inGammaClass hf hμ
    exact ⟨hgamma.convexOn,
      fun u ↦ ⟨gradient (conjReal f) u, hgamma.gradient_gradient_conjReal u⟩,
      hsc.inner_grad_le_inv_norm_sq hf hμ⟩
  · rintro ⟨hf_conv, hsurj, hpsc1⟩
    classical
    choose σ hσ using hsurj
    have hfin : ∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤ := fun u ↦ by
      rw [← hσ u]
      exact conj_gradient_ne_top hf_conv hf (σ u)
    have hσ_sub : ∀ u u' : EuclideanSpace ℝ (Fin d),
        conjReal f u + ⟪u' - u, σ u⟫_ℝ ≤ conjReal f u' := by
      intro u u'
      have hmem_f : u ∈ subdiff f (σ u) := by
        rw [subdiff_eq_singleton_gradient hf_conv hf (σ u), hσ u]
        exact mem_singleton u
      have hmem_conj := (mem_subdiff_iff_mem_subdiffEReal_conj hf_conv).mp hmem_f
      have hineq := (mem_subdiffEReal_iff.mp hmem_conj).2.2 u'
      rw [← coe_conjReal (hfin u), ← coe_conjReal (hfin u'), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hineq
      exact hineq
    have hσ_mono : ∀ u v : EuclideanSpace ℝ (Fin d),
        ⟪σ u - σ v, u - v⟫_ℝ ≤ (1 / μ) * ‖u - v‖ ^ 2 := by
      intro u v
      have h := hpsc1 (σ u) (σ v)
      rw [hσ u, hσ v] at h
      rwa [real_inner_comm] at h
    have hquad_σ := conjReal_quad_sandwich_of_section hμ hσ_sub hσ_mono
    have hhasGrad : ∀ v : EuclideanSpace ℝ (Fin d), HasGradientAt (conjReal f) (σ v) v := by
      intro v
      rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      let K : ℝ := 1 / (2 * μ) + 1
      have hK_pos : 0 < K := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (div_pos hc hK_pos)]
        with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      obtain ⟨hnn, hupp⟩ := hquad_σ (v + h) v
      rw [add_sub_cancel_left] at hnn hupp
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hlt : K * ‖h‖ ≤ c := by
        have hmul := (lt_div_iff₀ hK_pos).mp hh
        linarith
      calc conjReal f (v + h) - conjReal f v - ⟪σ v, h⟫_ℝ
          ≤ (1 / (2 * μ)) * ‖h‖ ^ 2 := hupp
        _ ≤ (K * ‖h‖) * ‖h‖ := by
            dsimp only [K]
            nlinarith [sq_nonneg ‖h‖]
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg h)
    have hdiff_conj : Differentiable ℝ (conjReal f) := fun v ↦ (hhasGrad v).differentiableAt
    have hgrad_conj : ∀ v : EuclideanSpace ℝ (Fin d), gradient (conjReal f) v = σ v :=
      fun v ↦ (hhasGrad v).gradient
    refine (isStronglyConvex_iff_conj_quad_upper hf hμ).mpr ⟨hfin, hdiff_conj, fun u v ↦ ?_⟩
    rw [hgrad_conj v]
    linarith [(hquad_σ u v).2]

/-- **Sharp repaired equivalence for the primal gradient quadratic upper bound**: for a
differentiable function `f : ℝ^d → ℝ` and `0 < μ`, `f` is `μ`-strongly convex if and only if `f` is
convex on `ℝ^d`, `gradient f` is surjective onto `ℝ^d`, and
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * μ)) * ‖gradient f x - gradient f y‖ ^ 2` for all
`x, y ∈ ℝ^d`. -/
theorem isStronglyConvex_iff_convexOn_surjective_and_psc2 {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (hμ : 0 < μ) :
    IsStronglyConvex μ f ↔
      ConvexOn ℝ Set.univ f ∧
        Function.Surjective (gradient f) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
            (1 / (2 * μ)) * ‖gradient f x - gradient f y‖ ^ 2 := by
  constructor
  · intro hsc
    have hgamma := hsc.inGammaClass hf hμ
    exact ⟨hgamma.convexOn,
      fun u ↦ ⟨gradient (conjReal f) u, hgamma.gradient_gradient_conjReal u⟩,
      hsc.apply_le_add_inner_add_inv_norm_grad_sq hf hμ⟩
  · rintro ⟨hf_conv, hsurj, hpsc2⟩
    refine (isStronglyConvex_iff_convexOn_surjective_and_psc1 hf hμ).mpr ⟨hf_conv, hsurj, ?_⟩
    intro x y
    have h1 := hpsc2 x y
    have h2 := hpsc2 y x
    rw [norm_sub_rev (gradient f y) (gradient f x)] at h2
    have hinner : -⟪gradient f x, y - x⟫_ℝ - ⟪gradient f y, x - y⟫_ℝ =
        ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]
      ring
    have hcoef : (1 / (2 * μ)) * ‖gradient f x - gradient f y‖ ^ 2 +
        (1 / (2 * μ)) * ‖gradient f x - gradient f y‖ ^ 2 =
          (1 / μ) * ‖gradient f x - gradient f y‖ ^ 2 := by ring
    linarith

/-- **Equivalent repaired primal gradient characterizations of strong convexity** (`List.TFAE`) for
a differentiable function `f : ℝ^d → ℝ` and `0 < μ`. -/
theorem isStronglyConvex_primal_grad_repaired_tfae {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (hμ : 0 < μ) :
    List.TFAE [
      IsStronglyConvex μ f,
      ConvexOn ℝ Set.univ f ∧
        Function.Surjective (gradient f) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤
            (1 / μ) * ‖gradient f x - gradient f y‖ ^ 2,
      ConvexOn ℝ Set.univ f ∧
        Function.Surjective (gradient f) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
            (1 / (2 * μ)) * ‖gradient f x - gradient f y‖ ^ 2,
      ConvexOn ℝ Set.univ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          μ * ‖x - y‖ ≤ ‖gradient f x - gradient f y‖] := by
  tfae_have 1 ↔ 2 := isStronglyConvex_iff_convexOn_surjective_and_psc1 hf hμ
  tfae_have 1 ↔ 3 := isStronglyConvex_iff_convexOn_surjective_and_psc2 hf hμ
  tfae_have 1 ↔ 4 := isStronglyConvex_iff_convexOn_and_norm_grad_ge hf hμ
  tfae_finish

end PrimalGradientCorollary

end Papers.arxiv_2110_15470
