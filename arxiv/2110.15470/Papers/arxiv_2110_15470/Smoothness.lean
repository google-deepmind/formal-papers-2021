module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Zhang, Jiani Wang, Hui Zhang, "New
   insights in smoothness and strong convexity with improved convergence of gradient descent",
   arXiv:2110.15470, https://arxiv.org/abs/2110.15470. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15470.Duality

import Mathlib.Topology.Order.Basic

/-!
# Primal, Dual, and Convex Characterizations of Smoothness

This module formalizes Section 3.1 of Lu Zhang, Jiani Wang, and Hui Zhang, *New insights in
smoothness and strong convexity with improved convergence of gradient descent* (`arXiv:2110.15470`,
2021-10-28), directly on `EuclideanSpace ℝ (Fin d)`.

Starting from the reformulation of Bregman `L`-smoothness `IsSmooth L f` as the global convexity
of `L * quadPotential - f`, we establish:

1. **Primal characterizations for differentiable functions**: equivalence of `IsSmooth L f` with
   the `λ ∈ [0, 1]` approximate concavity inequality, the `L`-upper bound on gradient monotonicity,
   and the quadratic upper bound with `‖x - y‖ ^ 2`.
2. **Fenchel dual characterizations on `InGammaClass` (`Γ(ℝ^d)`)**: for `0 < L`, equivalence of
   `IsSmooth L f` with `(1 / L)`-strong convexity of `conjReal f` in convex-combination, gradient
   monotonicity, and quadratic tangent lower-bound forms.
3. **Primal characterizations for convex differentiable functions**: via strongly convex quadratic
   perturbations `f + ε * quadPotential ∈ Γ(ℝ^d)` and passage to the limit `ε → 0⁺`, equivalence
   of `IsSmooth L f` (`0 < L`) with `(1 / L)`-cocoercivity of `gradient f`, the gradient-norm
   quadratic lower bound, and `L`-Lipschitz continuity of `gradient f`, together with the combined
   7-way equivalence across primal and convex-primal conditions.
4. **Joint convexity and smoothness characterizations**: for any differentiable `f` and `0 < L`,
   `(1 / L)`-cocoercivity of `gradient f` and the gradient-norm quadratic lower bound each
   characterize `ConvexOn ℝ Set.univ f ∧ IsSmooth L f` simultaneously without assuming convexity a
   priori, whereas `L`-Lipschitz continuity of `gradient f` does not (witnessed on `ℝ^d`, `d ≠ 0`,
   by `x ↦ -(2 * L) * quadPotential x`).

## Main declarations

- **Primal characterizations of `L`-smoothness**:
  - `Papers.arxiv_2110_15470.isSmooth_iff_comb`,
    `Papers.arxiv_2110_15470.isSmooth_iff_grad_mono_upper`,
    `Papers.arxiv_2110_15470.isSmooth_iff_quad_upper_norm_sub`,
    `Papers.arxiv_2110_15470.isSmooth_primal_tfae`.
- **Fenchel dual characterizations on `Γ(ℝ^d)`**:
  - `Papers.arxiv_2110_15470.InGammaClass.isSmooth_iff_conj_comb`,
    `Papers.arxiv_2110_15470.InGammaClass.isSmooth_iff_conj_grad_mono`,
    `Papers.arxiv_2110_15470.InGammaClass.isSmooth_iff_conj_quad_lower`,
    `Papers.arxiv_2110_15470.InGammaClass.isSmooth_dual_tfae`.
- **Convex-primal and joint characterizations of `L`-smoothness**:
  - `Papers.arxiv_2110_15470.isSmooth_iff_cocoercive_of_convexOn`,
    `Papers.arxiv_2110_15470.isSmooth_iff_grad_norm_lower_of_convexOn`,
    `Papers.arxiv_2110_15470.isSmooth_iff_grad_lipschitz_of_convexOn`,
    `Papers.arxiv_2110_15470.isSmooth_of_convexOn_tfae`,
    `Papers.arxiv_2110_15470.isSmooth_of_convexOn_full_tfae`.
  - `Papers.arxiv_2110_15470.convexOn_and_isSmooth_iff_cocoercive`,
    `Papers.arxiv_2110_15470.convexOn_and_isSmooth_iff_grad_norm_lower`,
    `Papers.arxiv_2110_15470.convexOn_and_isSmooth_tfae`.
- **Non-convex separation witness**:
  - `Papers.arxiv_2110_15470.isSmooth_neg_quadPotential_and_not_grad_lipschitz`.

## Source correspondence

Read against `main.tex` (`arXiv:2110.15470`, Section 3.1,
lines 229–304):

- Proposition 3.1, Eq. (16a)–(16c) (`main.tex:231–240`):
  `isSmooth_iff_comb`, `isSmooth_iff_grad_mono_upper`, `isSmooth_iff_quad_upper_norm_sub`,
  `isSmooth_primal_tfae`.
- Proposition 3.2, Eq. (17a)–(17c) (`main.tex:249–258`):
  `InGammaClass.isSmooth_iff_conj_comb`, `InGammaClass.isSmooth_iff_conj_grad_mono`,
  `InGammaClass.isSmooth_iff_conj_quad_lower`, `InGammaClass.isSmooth_dual_tfae`.
- Corollary 3.1, Eq. (18a)–(18c) (`main.tex:260–298`):
  `isSmooth_iff_cocoercive_of_convexOn`, `isSmooth_iff_grad_norm_lower_of_convexOn`,
  `isSmooth_iff_grad_lipschitz_of_convexOn`, `isSmooth_of_convexOn_tfae`,
  `isSmooth_of_convexOn_full_tfae`.
- Corollary 3.2 (`main.tex:299–301`): `convexOn_and_isSmooth_iff_cocoercive`,
  `convexOn_and_isSmooth_iff_grad_norm_lower`, `convexOn_and_isSmooth_tfae`.

## Formalization Notes

None.
-/

public section

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_15470

/-! ### 1. Primal characterizations of smoothness for differentiable functions -/

section PrimalSmoothness

variable {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Approximate concavity characterization of `L`-smoothness for a differentiable function
`f : ℝ^d → ℝ`: `IsSmooth L f` holds if and only if
`lam * f x + (1 - lam) * f y - (L / 2) * lam * (1 - lam) * ‖x - y‖ ^ 2 ≤`
`f (lam • x + (1 - lam) • y)` for all `x, y ∈ ℝ^d` and `lam ∈ [0, 1]`. -/
theorem isSmooth_iff_comb (hf : Differentiable ℝ f) :
    IsSmooth L f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam * f x + (1 - lam) * f y - (L / 2) * lam * (1 - lam) * ‖x - y‖ ^ 2 ≤
          f (lam • x + (1 - lam) • y) := by
  rw [isSmooth_iff_convexOn_sub hf, convexOn_univ_iff_comb]
  refine forall₂_congr fun x y ↦ forall₂_congr fun lam _ ↦ ?_
  rw [quadPotential_affine_comb]
  constructor <;> intro h <;> linarith

/-- Gradient monotonicity upper-bound characterization of `L`-smoothness for a differentiable
function `f : ℝ^d → ℝ`: `IsSmooth L f` holds if and only if
`⟪gradient f x - gradient f y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2` for all `x, y ∈ ℝ^d`. -/
theorem isSmooth_iff_grad_mono_upper (hf : Differentiable ℝ f) :
    IsSmooth L f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
  have hdiff : Differentiable ℝ (fun x ↦ L * quadPotential x - f x) :=
    (differentiable_quadPotential.const_mul L).sub hf
  rw [isSmooth_iff_convexOn_sub hf, convexOn_univ_iff_grad_mono hdiff]
  refine forall₂_congr fun x y ↦ ?_
  rw [gradient_const_mul_quadPotential_sub hf L x, gradient_const_mul_quadPotential_sub hf L y,
    show (L • x - gradient f x) - (L • y - gradient f y) =
      L • (x - y) - (gradient f x - gradient f y) by module,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg]

/-- Quadratic upper-bound characterization of `L`-smoothness with `‖x - y‖ ^ 2` for a
differentiable function `f : ℝ^d → ℝ`: `IsSmooth L f` holds if and only if
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2` for all `x, y ∈ ℝ^d`. -/
theorem isSmooth_iff_quad_upper_norm_sub (hf : Differentiable ℝ f) :
    IsSmooth L f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 := by
  have hdiff : Differentiable ℝ (fun x ↦ L * quadPotential x - f x) :=
    (differentiable_quadPotential.const_mul L).sub hf
  rw [isSmooth_iff_convexOn_sub hf, convexOn_univ_iff_tangent hdiff]
  refine forall₂_congr fun x y ↦ ?_
  rw [gradient_const_mul_quadPotential_sub hf L x, inner_sub_left, real_inner_smul_left]
  have hquad : L * quadPotential y - L * quadPotential x - L * ⟪x, y - x⟫_ℝ =
      (L / 2) * ‖x - y‖ ^ 2 := by
    have hbreg := bregmanDivergence_quadPotential y x
    rw [bregmanDivergence_eq_inner_gradient, gradient_quadPotential, norm_sub_rev y x] at hbreg
    linear_combination L * hbreg
  constructor <;> intro h <;> linarith

/-- **Primal characterizations of `L`-smoothness** (`List.TFAE`) for a differentiable function
`f : ℝ^d → ℝ`: `IsSmooth L f`, the `λ ∈ [0, 1]` approximate concavity inequality, the gradient
monotonicity upper bound, and the quadratic upper bound are equivalent. -/
theorem isSmooth_primal_tfae (hf : Differentiable ℝ f) :
    List.TFAE [
      IsSmooth L f,
      ∀ x y : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam * f x + (1 - lam) * f y - (L / 2) * lam * (1 - lam) * ‖x - y‖ ^ 2 ≤
          f (lam • x + (1 - lam) • y),
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2] := by
  tfae_have 1 ↔ 2 := isSmooth_iff_comb hf
  tfae_have 1 ↔ 3 := isSmooth_iff_grad_mono_upper hf
  tfae_have 1 ↔ 4 := isSmooth_iff_quad_upper_norm_sub hf
  tfae_finish

end PrimalSmoothness

/-! ### 2. Fenchel dual characterizations of smoothness on `Γ(ℝ^d)` -/

namespace InGammaClass

section DualSmoothness

variable {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Fenchel-dual convex-combination characterization of `L`-smoothness (`0 < L`) for `f ∈ Γ(ℝ^d)`:
`IsSmooth L f` holds if and only if `conjReal f` satisfies the `(1 / L)`-strong convexity chord
inequality on `ℝ^d`. -/
theorem isSmooth_iff_conj_comb (hf : InGammaClass f) (hL : 0 < L) :
    IsSmooth L f ↔
      ∀ u v : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        conjReal f (lam • u + (1 - lam) • v) ≤
          lam * conjReal f u + (1 - lam) * conjReal f v -
            (1 / (2 * L)) * lam * (1 - lam) * ‖u - v‖ ^ 2 := by
  rw [isSmooth_iff_convexOn_sub hf.differentiable,
    convexOn_sub_iff_convexOn_conjReal_sub hf.differentiable hf.convexOn hL hf.conj_ne_top,
    convexOn_univ_iff_comb]
  refine forall₂_congr fun u v ↦ forall₂_congr fun lam _ ↦ ?_
  rw [quadPotential_affine_comb]
  have hcoef : L⁻¹ * (1 / 2) = 1 / (2 * L) := by
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
  have hterm : L⁻¹ * (lam * quadPotential u + (1 - lam) * quadPotential v -
        1 / 2 * lam * (1 - lam) * ‖u - v‖ ^ 2) =
      lam * (L⁻¹ * quadPotential u) + (1 - lam) * (L⁻¹ * quadPotential v) -
        (1 / (2 * L)) * lam * (1 - lam) * ‖u - v‖ ^ 2 := by
    linear_combination -hcoef * (lam * (1 - lam) * ‖u - v‖ ^ 2)
  rw [hterm]
  constructor <;> intro h <;> linarith

/-- Fenchel-dual gradient monotonicity characterization of `L`-smoothness (`0 < L`) for
`f ∈ Γ(ℝ^d)`: `IsSmooth L f` holds if and only if `gradient (conjReal f)` is `(1 / L)`-strongly
monotone on `ℝ^d`. -/
theorem isSmooth_iff_conj_grad_mono (hf : InGammaClass f) (hL : 0 < L) :
    IsSmooth L f ↔
      ∀ u v : EuclideanSpace ℝ (Fin d),
        (1 / L) * ‖u - v‖ ^ 2 ≤ ⟪gradient (conjReal f) u - gradient (conjReal f) v, u - v⟫_ℝ := by
  have hdiff : Differentiable ℝ (fun u ↦ conjReal f u - L⁻¹ * quadPotential u) :=
    hf.differentiable_conjReal.sub (differentiable_quadPotential.const_mul L⁻¹)
  rw [isSmooth_iff_convexOn_sub hf.differentiable,
    convexOn_sub_iff_convexOn_conjReal_sub hf.differentiable hf.convexOn hL hf.conj_ne_top,
    convexOn_univ_iff_grad_mono hdiff]
  refine forall₂_congr fun u v ↦ ?_
  rw [gradient_sub_const_mul_quadPotential hf.differentiable_conjReal L⁻¹ u,
    gradient_sub_const_mul_quadPotential hf.differentiable_conjReal L⁻¹ v,
    show (gradient (conjReal f) u - L⁻¹ • u) - (gradient (conjReal f) v - L⁻¹ • v) =
      (gradient (conjReal f) u - gradient (conjReal f) v) - L⁻¹ • (u - v) by module,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg, one_div]

/-- Fenchel-dual quadratic tangent lower-bound characterization of `L`-smoothness (`0 < L`) for
`f ∈ Γ(ℝ^d)`: `IsSmooth L f` holds if and only if
`conjReal f v + ⟪gradient (conjReal f) v, u - v⟫_ℝ + (1 / (2 * L)) * ‖u - v‖ ^ 2 ≤ conjReal f u`
for all `u, v ∈ ℝ^d`. -/
theorem isSmooth_iff_conj_quad_lower (hf : InGammaClass f) (hL : 0 < L) :
    IsSmooth L f ↔
      ∀ u v : EuclideanSpace ℝ (Fin d),
        conjReal f v + ⟪gradient (conjReal f) v, u - v⟫_ℝ +
          (1 / (2 * L)) * ‖u - v‖ ^ 2 ≤ conjReal f u := by
  have hdiff : Differentiable ℝ (fun u ↦ conjReal f u - L⁻¹ * quadPotential u) :=
    hf.differentiable_conjReal.sub (differentiable_quadPotential.const_mul L⁻¹)
  rw [isSmooth_iff_convexOn_sub hf.differentiable,
    convexOn_sub_iff_convexOn_conjReal_sub hf.differentiable hf.convexOn hL hf.conj_ne_top,
    convexOn_univ_iff_tangent hdiff]
  have hquad : ∀ u v : EuclideanSpace ℝ (Fin d),
      L⁻¹ * quadPotential u - L⁻¹ * quadPotential v - L⁻¹ * ⟪v, u - v⟫_ℝ =
        (1 / (2 * L)) * ‖u - v‖ ^ 2 := fun u v ↦ by
    have hbreg := bregmanDivergence_quadPotential u v
    rw [bregmanDivergence_eq_inner_gradient, gradient_quadPotential] at hbreg
    have hcoef : L⁻¹ * (1 / 2) = 1 / (2 * L) := by
      have hL0 : L ≠ 0 := hL.ne'
      field_simp
    linear_combination L⁻¹ * hbreg - hcoef * ‖u - v‖ ^ 2
  constructor
  · intro h u v
    have hvu := h v u
    rw [gradient_sub_const_mul_quadPotential hf.differentiable_conjReal L⁻¹ v,
      inner_sub_left, real_inner_smul_left] at hvu
    linarith [hquad u v]
  · intro h v u
    have huv := h u v
    rw [gradient_sub_const_mul_quadPotential hf.differentiable_conjReal L⁻¹ v,
      inner_sub_left, real_inner_smul_left]
    linarith [hquad u v]

/-- **Fenchel-dual characterizations of `L`-smoothness** (`List.TFAE`) for `f ∈ Γ(ℝ^d)` and
`0 < L`: `IsSmooth L f`, the `(1 / L)`-strong convexity chord inequality for `conjReal f`,
`(1 / L)`-strong monotonicity of `gradient (conjReal f)`, and the quadratic tangent lower bound for
`conjReal f` are equivalent. -/
theorem isSmooth_dual_tfae (hf : InGammaClass f) (hL : 0 < L) :
    List.TFAE [
      IsSmooth L f,
      ∀ u v : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        conjReal f (lam • u + (1 - lam) • v) ≤
          lam * conjReal f u + (1 - lam) * conjReal f v -
            (1 / (2 * L)) * lam * (1 - lam) * ‖u - v‖ ^ 2,
      ∀ u v : EuclideanSpace ℝ (Fin d),
        (1 / L) * ‖u - v‖ ^ 2 ≤ ⟪gradient (conjReal f) u - gradient (conjReal f) v, u - v⟫_ℝ,
      ∀ u v : EuclideanSpace ℝ (Fin d),
        conjReal f v + ⟪gradient (conjReal f) v, u - v⟫_ℝ +
          (1 / (2 * L)) * ‖u - v‖ ^ 2 ≤ conjReal f u] := by
  tfae_have 1 ↔ 2 := hf.isSmooth_iff_conj_comb hL
  tfae_have 1 ↔ 3 := hf.isSmooth_iff_conj_grad_mono hL
  tfae_have 1 ↔ 4 := hf.isSmooth_iff_conj_quad_lower hL
  tfae_finish

end DualSmoothness

end InGammaClass

/-! ### 3. Convex-primal and joint characterizations of smoothness -/

section ConvexAndJointSmoothness

variable {d : ℕ}

/-- Auxiliary dual-to-primal transfer on `Γ(ℝ^d)`: substituting `u = ∇f(x)` and `v = ∇f(y)` into
the dual quadratic lower bound yields the primal gradient-norm lower bound. -/
private lemma grad_norm_lower_of_inGammaClass_of_isSmooth {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InGammaClass f) (hL : 0 < L) (hs : IsSmooth L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y := by
  have hdsm3 := (hf.isSmooth_iff_conj_quad_lower hL).mp hs (gradient f x) (gradient f y)
  rw [hf.gradient_conjReal_gradient y, conjReal_gradient_eq hf.convexOn hf.differentiable x,
    conjReal_gradient_eq hf.convexOn hf.differentiable y] at hdsm3
  have hinner : ⟪y, gradient f y⟫_ℝ + ⟪y, gradient f x - gradient f y⟫_ℝ - ⟪x, gradient f x⟫_ℝ =
      ⟪gradient f x, y - x⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, real_inner_comm y (gradient f x),
      real_inner_comm x (gradient f x)]
    ring
  linarith

/-- Perturbation-and-limit transfer (`f_ε = f + ε * φ₀ ∈ Γ(ℝ^d)`, `ε → 0⁺`): every convex
differentiable `L`-smooth function (`0 < L`) satisfies the gradient-norm lower bound. -/
private lemma grad_norm_lower_of_convexOn_of_isSmooth {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) (hL : 0 < L) (hs : IsSmooth L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y := by
  have hconv_sub : ConvexOn ℝ Set.univ (fun z ↦ L * quadPotential z - f z) :=
    (isSmooth_iff_convexOn_sub hf_diff).mp hs
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (f x + ε * quadPotential x) + (⟪gradient f x, y - x⟫_ℝ + ε * ⟪x, y - x⟫_ℝ) +
        (1 / (2 * (L + ε))) * ‖(gradient f x - gradient f y) + ε • (x - y)‖ ^ 2 ≤
          f y + ε * quadPotential y := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Set.mem_Ioi] at hε
    let fε : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f z + ε * quadPotential z
    have hfε_gamma : InGammaClass fε := inGammaClass_add_quadPotential hf_conv hf_diff hε
    have hfε_smooth : IsSmooth (L + ε) fε := by
      rw [isSmooth_iff_convexOn_sub hfε_gamma.differentiable]
      have hfun : (fun z ↦ (L + ε) * quadPotential z - fε z) =
          fun z ↦ L * quadPotential z - f z := by
        ext z; dsimp only [fε]; ring
      rwa [hfun]
    have hbound := grad_norm_lower_of_inGammaClass_of_isSmooth hfε_gamma (by linarith)
      hfε_smooth x y
    have hgx : gradient fε x = gradient f x + ε • x :=
      gradient_add_const_mul_quadPotential hf_diff ε x
    have hgy : gradient fε y = gradient f y + ε • y :=
      gradient_add_const_mul_quadPotential hf_diff ε y
    rw [hgx, hgy, inner_add_left, real_inner_smul_left,
      show (gradient f x + ε • x) - (gradient f y + ε • y) =
        (gradient f x - gradient f y) + ε • (x - y) by module] at hbound
    exact hbound
  have hcont_lhs : ContinuousAt
      (fun ε : ℝ ↦ (f x + ε * quadPotential x) + (⟪gradient f x, y - x⟫_ℝ + ε * ⟪x, y - x⟫_ℝ) +
        (1 / (2 * (L + ε))) * ‖(gradient f x - gradient f y) + ε • (x - y)‖ ^ 2) 0 := by
    have hden : ContinuousAt (fun ε : ℝ ↦ 1 / (2 * (L + ε))) 0 :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
        (by positivity)
    have hnorm : ContinuousAt
        (fun ε : ℝ ↦ ‖(gradient f x - gradient f y) + ε • (x - y)‖ ^ 2) 0 :=
      ((continuousAt_const.add (continuousAt_id.smul continuousAt_const)).norm).pow 2
    exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const))).add (hden.mul hnorm)
  have hcont_rhs : ContinuousAt (fun ε : ℝ ↦ f y + ε * quadPotential y) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hlim := le_of_tendsto_of_tendsto hcont_lhs.continuousWithinAt
    hcont_rhs.continuousWithinAt hev
  simpa using hlim

/-- Symmetrizing the gradient-norm lower bound yields `(1 / L)`-cocoercivity of `gradient f`. -/
private lemma cocoercive_of_grad_norm_lower {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L)
    (hlow : ∀ x y : EuclideanSpace ℝ (Fin d),
      f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  have h1 := hlow x y
  have h2 := hlow y x
  rw [norm_sub_rev (gradient f y) (gradient f x)] at h2
  have hinner : -⟪gradient f x, y - x⟫_ℝ - ⟪gradient f y, x - y⟫_ℝ =
      ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]
    ring
  have htwo : (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 +
      (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 =
      (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 := by
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
    ring
  linarith

/-- Cauchy–Schwarz converts `(1 / L)`-cocoercivity into `L`-Lipschitz continuity of `gradient f`. -/
private lemma grad_lipschitz_of_cocoercive {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L)
    (hcoco : ∀ x y : EuclideanSpace ℝ (Fin d),
      (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  by_cases h0 : ‖gradient f x - gradient f y‖ = 0
  · rw [h0]
    positivity
  · have hpos : 0 < ‖gradient f x - gradient f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs : (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤
        ‖gradient f x - gradient f y‖ * ‖x - y‖ :=
      (hcoco x y).trans (real_inner_le_norm _ _)
    have hmul := mul_le_mul_of_nonneg_left hcs hL.le
    have hL0 : L ≠ 0 := hL.ne'
    have hsq : ‖gradient f x - gradient f y‖ * ‖gradient f x - gradient f y‖ ≤
        (L * ‖x - y‖) * ‖gradient f x - gradient f y‖ := by
      have hlhs : L * ((1 / L) * ‖gradient f x - gradient f y‖ ^ 2) =
          ‖gradient f x - gradient f y‖ * ‖gradient f x - gradient f y‖ := by
        rw [← mul_assoc, mul_one_div_cancel hL0, one_mul, sq]
      linarith
    exact le_of_mul_le_mul_right hsq hpos

/-- Fundamental-theorem-of-calculus descent bound: any differentiable function with `L`-Lipschitz
gradient (`0 ≤ L`) is `L`-smooth. -/
private lemma isSmooth_of_grad_lipschitz {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : Differentiable ℝ f) (hL : 0 ≤ L)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    IsSmooth L f := by
  rw [isSmooth_iff_quad_upper]
  intro x y
  have hfd : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      HasFDerivWithinAt f (innerSL ℝ (gradient f z)) Set.univ z := fun z _ ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff z).hasGradientAt).hasFDerivWithinAt
  have hop : ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ‖innerSL ℝ (gradient f u) - innerSL ℝ (gradient f v)‖ ≤ L * ‖u - v‖ := fun u _ v _ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg _)) fun w ↦ ?_
    have hsub : (innerSL ℝ (gradient f u) - innerSL ℝ (gradient f v)) w =
        ⟪gradient f u - gradient f v, w⟫_ℝ := by
      simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
    rw [hsub, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hlip u v) (norm_nonneg w))
  have hdesc := le_add_fderiv_add_div_two convex_univ hfd hop (mem_univ y) (mem_univ x)
  simpa only [innerSL_apply_apply] using hdesc

/-- Cocoercivity characterization of `L`-smoothness (`0 < L`) for a convex differentiable function
`f : ℝ^d → ℝ`: `IsSmooth L f` holds if and only if
`(1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ` for all
`x, y ∈ ℝ^d`. -/
theorem isSmooth_iff_cocoercive_of_convexOn {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L) :
    IsSmooth L f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤
          ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  constructor
  · intro hs
    exact cocoercive_of_grad_norm_lower hL
      (grad_norm_lower_of_convexOn_of_isSmooth hf_conv hf_diff hL hs)
  · intro hcoco
    exact isSmooth_of_grad_lipschitz hf_diff hL.le (grad_lipschitz_of_cocoercive hL hcoco)

/-- Gradient-norm quadratic lower-bound characterization of `L`-smoothness (`0 < L`) for a convex
differentiable function `f : ℝ^d → ℝ`: `IsSmooth L f` holds if and only if
`f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y` for all
`x, y ∈ ℝ^d`. -/
theorem isSmooth_iff_grad_norm_lower_of_convexOn {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L) :
    IsSmooth L f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤
          f y := by
  constructor
  · exact grad_norm_lower_of_convexOn_of_isSmooth hf_conv hf_diff hL
  · intro hlow
    exact isSmooth_of_grad_lipschitz hf_diff hL.le
      (grad_lipschitz_of_cocoercive hL (cocoercive_of_grad_norm_lower hL hlow))

/-- Gradient Lipschitz characterization of `L`-smoothness (`0 < L`) for a convex differentiable
function `f : ℝ^d → ℝ`: `IsSmooth L f` holds if and only if
`‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖` for all `x, y ∈ ℝ^d`. -/
theorem isSmooth_iff_grad_lipschitz_of_convexOn {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L) :
    IsSmooth L f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  constructor
  · intro hs
    exact grad_lipschitz_of_cocoercive hL (cocoercive_of_grad_norm_lower hL
      (grad_norm_lower_of_convexOn_of_isSmooth hf_conv hf_diff hL hs))
  · exact isSmooth_of_grad_lipschitz hf_diff hL.le

/-- **Convex-primal characterizations of `L`-smoothness** (`List.TFAE`) for a convex differentiable
function `f : ℝ^d → ℝ` and `0 < L`: `IsSmooth L f`, `(1 / L)`-cocoercivity of `gradient f`, the
gradient-norm quadratic lower bound, and `L`-Lipschitz continuity of `gradient f` are equivalent.
-/
theorem isSmooth_of_convexOn_tfae {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L) :
    List.TFAE [
      IsSmooth L f,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖] := by
  tfae_have 1 ↔ 2 := isSmooth_iff_cocoercive_of_convexOn hf_conv hf_diff hL
  tfae_have 1 ↔ 3 := isSmooth_iff_grad_norm_lower_of_convexOn hf_conv hf_diff hL
  tfae_have 1 ↔ 4 := isSmooth_iff_grad_lipschitz_of_convexOn hf_conv hf_diff hL
  tfae_finish

/-- **Combined 7-way characterizations of `L`-smoothness** (`List.TFAE`) for a convex
differentiable function `f : ℝ^d → ℝ` and `0 < L`, uniting `IsSmooth L f` with the three general
primal conditions and the three convex-primal conditions. -/
theorem isSmooth_of_convexOn_full_tfae {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L) :
    List.TFAE [
      IsSmooth L f,
      ∀ x y : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam * f x + (1 - lam) * f y - (L / 2) * lam * (1 - lam) * ‖x - y‖ ^ 2 ≤
          f (lam • x + (1 - lam) • y),
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖] := by
  tfae_have 1 ↔ 2 := isSmooth_iff_comb hf_diff
  tfae_have 1 ↔ 3 := isSmooth_iff_grad_mono_upper hf_diff
  tfae_have 1 ↔ 4 := isSmooth_iff_quad_upper_norm_sub hf_diff
  tfae_have 1 ↔ 5 := isSmooth_iff_cocoercive_of_convexOn hf_conv hf_diff hL
  tfae_have 1 ↔ 6 := isSmooth_iff_grad_norm_lower_of_convexOn hf_conv hf_diff hL
  tfae_have 1 ↔ 7 := isSmooth_iff_grad_lipschitz_of_convexOn hf_conv hf_diff hL
  tfae_finish

/-- **Joint convexity and `L`-smoothness via cocoercivity**: for a differentiable function
`f : ℝ^d → ℝ` and `0 < L`, `f` is both globally convex and `L`-smooth if and only if `gradient f`
is `(1 / L)`-cocoercive. -/
theorem convexOn_and_isSmooth_iff_cocoercive {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hL : 0 < L) :
    (ConvexOn ℝ Set.univ f ∧ IsSmooth L f) ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤
          ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  constructor
  · rintro ⟨hf_conv, hs⟩
    exact (isSmooth_iff_cocoercive_of_convexOn hf_conv hf hL).mp hs
  · intro hcoco
    have hf_conv : ConvexOn ℝ Set.univ f := by
      rw [convexOn_univ_iff_grad_mono hf]
      intro x y
      have hnn : 0 ≤ (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 := by positivity
      exact hnn.trans (hcoco x y)
    exact ⟨hf_conv, isSmooth_of_grad_lipschitz hf hL.le (grad_lipschitz_of_cocoercive hL hcoco)⟩

/-- **Joint convexity and `L`-smoothness via the gradient-norm lower bound**: for a differentiable
function `f : ℝ^d → ℝ` and `0 < L`, `f` is both globally convex and `L`-smooth if and only if
`f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y` for all
`x, y ∈ ℝ^d`. -/
theorem convexOn_and_isSmooth_iff_grad_norm_lower {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hL : 0 < L) :
    (ConvexOn ℝ Set.univ f ∧ IsSmooth L f) ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤
          f y := by
  constructor
  · rintro ⟨hf_conv, hs⟩
    exact (isSmooth_iff_grad_norm_lower_of_convexOn hf_conv hf hL).mp hs
  · intro hlow
    exact (convexOn_and_isSmooth_iff_cocoercive hf hL).mpr
      (cocoercive_of_grad_norm_lower hL hlow)

/-- **Joint characterizations of convexity and `L`-smoothness** (`List.TFAE`) for a differentiable
function `f : ℝ^d → ℝ` and `0 < L`: `ConvexOn ℝ Set.univ f ∧ IsSmooth L f`, `(1 / L)`-cocoercivity
of `gradient f`, and the gradient-norm quadratic lower bound are equivalent. -/
theorem convexOn_and_isSmooth_tfae {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hL : 0 < L) :
    List.TFAE [
      ConvexOn ℝ Set.univ f ∧ IsSmooth L f,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ +
          (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y] := by
  tfae_have 1 ↔ 2 := convexOn_and_isSmooth_iff_cocoercive hf hL
  tfae_have 1 ↔ 3 := convexOn_and_isSmooth_iff_grad_norm_lower hf hL
  tfae_finish

end ConvexAndJointSmoothness

/-! ### 4. Non-convex separation witness for gradient Lipschitzness -/

section SeparationWitness

/-- **Sharpness of convexity for gradient Lipschitz equivalence**: on `ℝ^d` with `d ≠ 0` and
`0 < L`, the concave quadratic `f(x) = -(2 * L) * quadPotential x` is differentiable and Bregman
`L`-smooth (`L * φ₀ - f = (3 * L) * φ₀` is convex), yet `f` is not convex on `ℝ^d` and its
gradient is not `L`-Lipschitz (`‖∇f(x) - ∇f(y)‖ = 2 * L * ‖x - y‖`). -/
theorem isSmooth_neg_quadPotential_and_not_grad_lipschitz {d : ℕ} [NeZero d] {L : ℝ}
    (hL : 0 < L) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(2 * L) * quadPotential x
    Differentiable ℝ f ∧ IsSmooth L f ∧ ¬ ConvexOn ℝ Set.univ f ∧
      ¬ ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  intro f
  have hf_diff : Differentiable ℝ f := differentiable_quadPotential.const_mul (-(2 * L))
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hge : gradient f e = (-(2 * L)) • e := gradient_const_mul_quadPotential (-(2 * L)) e
  have hg0 : gradient f 0 = 0 :=
    (gradient_const_mul_quadPotential (-(2 * L)) (0 : EuclideanSpace ℝ (Fin d))).trans
      (smul_zero _)
  refine ⟨hf_diff, ?_, ?_, ?_⟩
  · rw [isSmooth_iff_convexOn_sub hf_diff]
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ L * quadPotential x - f x) =
        fun x ↦ (3 * L) • quadPotential x := by
      ext x; dsimp only [f]; simp only [smul_eq_mul]; ring
    rw [hfun]
    exact convexOn_quadPotential.smul (by positivity)
  · intro hconv
    have hmono := (convexOn_univ_iff_grad_mono hf_diff).mp hconv e 0
    rw [hge, hg0, sub_zero, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he_norm, one_pow, mul_one] at hmono
    linarith
  · intro hlip
    have hle := hlip e 0
    rw [hge, hg0, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * L), he_norm, mul_one, mul_one] at hle
    linarith

end SeparationWitness

end Papers.arxiv_2110_15470
