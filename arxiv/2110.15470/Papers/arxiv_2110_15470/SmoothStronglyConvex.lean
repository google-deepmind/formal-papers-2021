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
import Papers.arxiv_2110_15470.Smoothness

/-!
# Joint Characterizations of Smoothness and Strong Convexity

This module formalizes Section 3.3 of Lu Zhang, Jiani Wang, and Hui Zhang, *New insights in
smoothness and strong convexity with improved convergence of gradient descent* (`arXiv:2110.15470`,
2021-10-28, lines 344–357), directly on `EuclideanSpace ℝ (Fin d)`.

We reduce simultaneous `L`-smoothness and `μ`-strong convexity of a differentiable function
`f : ℝ^d → ℝ` to convexity and `(L - μ)`-smoothness of the quadratically shifted potential
`x ↦ f x - μ * quadPotential x`, establish explicit counterexamples showing that neither direction
of the printed `≤` inequality in Eq. (23a) holds, and prove both the sharp repaired `≥`
Nesterov coercion equivalence and the Taylor–Hendrickx–Glineur interpolation equivalence
(Eq. (23b)).

## Main declarations

- `Papers.arxiv_2110_15470.isSmooth_and_isStronglyConvex_iff_shifted`: reduction of
  `IsSmooth L f ∧ IsStronglyConvex μ f` to convexity and `(L - μ)`-smoothness of
  `x ↦ f x - μ * quadPotential x`.
- `Papers.arxiv_2110_15470.counterexample_prop3_5_sm_sc1_necessity`,
  `Papers.arxiv_2110_15470.counterexample_prop3_5_sm_sc1_sufficiency`: counterexamples on
  `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) showing that neither implication of Eq. (23a)
  holds with the printed `≤` sign.
- `Papers.arxiv_2110_15470.isSmooth_and_isStronglyConvex_iff_coercivity`: sharp repaired joint
  coercion characterization (`≥`).
- `Papers.arxiv_2110_15470.isSmooth_and_isStronglyConvex_iff_interpolation`: exact smooth
  strongly convex interpolation characterization (Eq. (23b)).
- `Papers.arxiv_2110_15470.isSmooth_and_isStronglyConvex_tfae`: `List.TFAE` equivalence combining
  `IsSmooth L f ∧ IsStronglyConvex μ f`, the repaired coercion inequality, and the interpolation
  inequality for `0 ≤ μ < L`.

## Source correspondence

Read against `main.tex` (`arXiv:2110.15470`, Section 3.3, Proposition 3.5, Eq. (23a)–(23b),
`main.tex:344–357`).

## Formalization Notes

In Section 3.3 (`main.tex:350`, `arXiv:2110.15470`), the first joint characterization Eq. (23a)
is printed with `≤`:
`⟪∇f(x) - ∇f(y), x - y⟫ ≤ (L μ / (L + μ)) ‖x - y‖² + (1 / (L + μ)) ‖∇f(x) - ∇f(y)‖²`,
which reverses the direction of Nesterov's coercion inequality (`≥`). As recorded in
`counterexample_prop3_5_sm_sc1_necessity` (`f(x) = ‖x‖²`, `μ = 1`, `L = 3`) and
`counterexample_prop3_5_sm_sc1_sufficiency` (`f(x) = 5 ‖x‖²`, `μ = 1`, `L = 3`), neither direction
of the equivalence holds on `ℝ^d` (`d ≥ 1`) with `≤`; reversing the inequality sign to `≥` yields
the sharp equivalence `isSmooth_and_isStronglyConvex_iff_coercivity`.
-/

public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2110_15470

section JointSmoothStronglyConvex

variable {d : ℕ}

/-- Shifted-potential reduction of joint `L`-smoothness and `μ`-strong convexity: for any
differentiable `f : ℝ^d → ℝ`, `f` is `L`-smooth and `μ`-strongly convex if and only if
`x ↦ f x - μ * quadPotential x` is convex on `ℝ^d` and `(L - μ)`-smooth. -/
theorem isSmooth_and_isStronglyConvex_iff_shifted {L μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) :
    (IsSmooth L f ∧ IsStronglyConvex μ f) ↔
      (ConvexOn ℝ Set.univ (fun x ↦ f x - μ * quadPotential x) ∧
        IsSmooth (L - μ) (fun x ↦ f x - μ * quadPotential x)) := by
  have hshift_diff : Differentiable ℝ (fun x ↦ f x - μ * quadPotential x) :=
    hf.sub (differentiable_quadPotential.const_mul μ)
  rw [isSmooth_iff_convexOn_sub hf, isStronglyConvex_iff_convexOn_sub hf,
    isSmooth_iff_convexOn_sub hshift_diff]
  have hfun : (fun x ↦ (L - μ) * quadPotential x - (f x - μ * quadPotential x)) =
      fun x ↦ L * quadPotential x - f x := by
    ext x; ring
  rw [hfun, and_comm]

/-- Counterexample to the necessity direction of the printed `≤` coercion inequality on `ℝ^d`
(`d ≥ 1`): `f(x) = ‖x‖ ^ 2` is differentiable, `3`-smooth, and `1`-strongly convex, yet violates
`⟪∇f(x) - ∇f(y), x - y⟫_ℝ ≤ ((3 * 1) / (3 + 1)) ‖x - y‖ ^ 2 + (1 / (3 + 1)) ‖∇f(x) - ∇f(y)‖ ^ 2`.
-/
theorem counterexample_prop3_5_sm_sc1_necessity [NeZero d] :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
    Differentiable ℝ f ∧ IsSmooth 3 f ∧ IsStronglyConvex 1 f ∧
      ¬ ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤
          ((3 * 1 : ℝ) / (3 + 1)) * ‖x - y‖ ^ 2 +
            (1 / (3 + 1 : ℝ)) * ‖gradient f x - gradient f y‖ ^ 2 := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf_eq : f = fun x ↦ 2 * quadPotential x := by
    ext x; rw [quadPotential_apply]; ring
  have hf_diff : Differentiable ℝ f := by
    rw [hf_eq]; exact differentiable_quadPotential.const_mul 2
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin d), gradient f x = (2 : ℝ) • x := fun x ↦ by
    rw [hf_eq]; exact gradient_const_mul_quadPotential 2 x
  refine ⟨hf_diff, ?_, ?_, ?_⟩
  · rw [isSmooth_iff]
    intro x y
    rw [hf_eq, bregmanDivergence_const_mul, bregmanDivergence_quadPotential]
    have hnn : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    linarith
  · rw [isStronglyConvex_iff]
    intro x y
    rw [hf_eq, bregmanDivergence_const_mul, bregmanDivergence_quadPotential]
    have hnn : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    linarith
  · intro hall
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have h := hall e 0
    rw [hf_grad e, hf_grad 0, smul_zero, sub_zero, sub_zero, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he] at h
    norm_num at h

/-- Counterexample to the sufficiency direction of the printed `≤` coercion inequality on `ℝ^d`
(`d ≥ 1`): `f(x) = 5 * ‖x‖ ^ 2` is differentiable and satisfies
`⟪∇f(x) - ∇f(y), x - y⟫_ℝ ≤ ((3 * 1) / (3 + 1)) ‖x - y‖ ^ 2 + (1 / (3 + 1)) ‖∇f(x) - ∇f(y)‖ ^ 2`
for all `x, y ∈ ℝ^d`, yet is not `3`-smooth. -/
theorem counterexample_prop3_5_sm_sc1_sufficiency [NeZero d] :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 5 * ‖x‖ ^ 2
    Differentiable ℝ f ∧
      (∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤
          ((3 * 1 : ℝ) / (3 + 1)) * ‖x - y‖ ^ 2 +
            (1 / (3 + 1 : ℝ)) * ‖gradient f x - gradient f y‖ ^ 2) ∧
      ¬ IsSmooth 3 f := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 5 * ‖x‖ ^ 2
  have hf_eq : f = fun x ↦ 10 * quadPotential x := by
    ext x; rw [quadPotential_apply]; ring
  have hf_diff : Differentiable ℝ f := by
    rw [hf_eq]; exact differentiable_quadPotential.const_mul 10
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin d), gradient f x = (10 : ℝ) • x := fun x ↦ by
    rw [hf_eq]; exact gradient_const_mul_quadPotential 10 x
  refine ⟨hf_diff, ?_, ?_⟩
  · intro x y
    rw [hf_grad x, hf_grad y, ← smul_sub, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow]
    have hnn : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    norm_num
    linarith
  · intro hsm
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have h := isSmooth_iff.mp hsm e 0
    rw [hf_eq, bregmanDivergence_const_mul, bregmanDivergence_quadPotential, sub_zero, he] at h
    norm_num at h

/-- **Joint coercion characterization of `L`-smoothness and `μ`-strong convexity** (repaired `≥`
Nesterov coercion inequality): for a differentiable function `f : ℝ^d → ℝ` with `0 ≤ μ ≤ L` and
`0 < L`, `f` is `L`-smooth and `μ`-strongly convex if and only if
`((L * μ) / (L + μ)) * ‖x - y‖ ^ 2 + (1 / (L + μ)) * ‖∇f(x) - ∇f(y)‖ ^ 2 ≤ ⟪∇f(x) - ∇f(y), x - y⟫_ℝ`
for all `x, y ∈ ℝ^d`. -/
theorem isSmooth_and_isStronglyConvex_iff_coercivity {L μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 0 < L) :
    (IsSmooth L f ∧ IsStronglyConvex μ f) ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ((L * μ) / (L + μ)) * ‖x - y‖ ^ 2 +
          (1 / (L + μ)) * ‖gradient f x - gradient f y‖ ^ 2 ≤
          ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  let fShift : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - μ * quadPotential x
  have hfShift : Differentiable ℝ fShift := hf.sub (differentiable_quadPotential.const_mul μ)
  have hsum_pos : 0 < L + μ := add_pos_of_pos_of_nonneg hL hμ
  rcases eq_or_lt_of_le hμL with rfl | hlt
  · constructor
    · rintro ⟨hsm, hsc⟩ x y
      let gShift : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ μ * quadPotential z - f z
      have hgShift : Differentiable ℝ gShift := (differentiable_quadPotential.const_mul μ).sub hf
      have hc1 : ConvexOn ℝ Set.univ fShift := (isStronglyConvex_iff_convexOn_sub hf).mp hsc
      have hc2 : ConvexOn ℝ Set.univ gShift := (isSmooth_iff_convexOn_sub hf).mp hsm
      have htan1 := (convexOn_univ_iff_tangent hfShift).mp hc1
      have htan2 := (convexOn_univ_iff_tangent hgShift).mp hc2
      have haff : ∀ a b : EuclideanSpace ℝ (Fin d),
          fShift b = fShift a + ⟪gradient fShift a, b - a⟫_ℝ := fun a b ↦ by
        have h1 := htan1 a b
        have h2 := htan2 a b
        dsimp only [fShift, gShift] at h1 h2 ⊢
        rw [gradient_sub_const_mul_quadPotential hf μ a] at h1 ⊢
        rw [gradient_const_mul_quadPotential_sub hf μ a,
          show μ • a - gradient f a = -(gradient f a - μ • a) by module, inner_neg_left] at h2
        linarith
      set v : EuclideanSpace ℝ (Fin d) := gradient fShift x - gradient fShift y
      have hv1 := haff x (x + v)
      have hv2 := haff y (x + v)
      have hv3 := haff y x
      rw [add_sub_cancel_left] at hv1
      have hv_diff : ⟪gradient fShift y, x + v - y⟫_ℝ - ⟪gradient fShift y, x - y⟫_ℝ =
          ⟪gradient fShift y, v⟫_ℝ := by
        rw [← inner_sub_right, show (x + v - y) - (x - y) = v by abel]
      have hv_sq : ‖v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have : ⟪gradient fShift x, v⟫_ℝ - ⟪gradient fShift y, v⟫_ℝ = 0 := by linarith
        rwa [← inner_sub_left] at this
      have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)
      have hdg : gradient f x - gradient f y = μ • (x - y) := by
        dsimp only [v, fShift] at hv0
        rw [gradient_sub_const_mul_quadPotential hf μ x,
          gradient_sub_const_mul_quadPotential hf μ y] at hv0
        calc gradient f x - gradient f y
            = (gradient f x - μ • x) - (gradient f y - μ • y) + μ • (x - y) := by module
          _ = 0 + μ • (x - y) := by rw [hv0]
          _ = μ • (x - y) := zero_add _
      rw [hdg, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg hμ, mul_pow]
      have hμ0 : μ ≠ 0 := hL.ne'
      have hident : (μ * μ / (μ + μ)) * ‖x - y‖ ^ 2 + (1 / (μ + μ)) * (μ ^ 2 * ‖x - y‖ ^ 2) =
          μ * ‖x - y‖ ^ 2 := by field_simp
      linarith
    · intro hcoerc
      have hdg : ∀ x y : EuclideanSpace ℝ (Fin d),
          gradient f x - gradient f y = μ • (x - y) := fun x y ↦ by
        have h := hcoerc x y
        have hmul := mul_le_mul_of_nonneg_left h hsum_pos.le
        have hμ0 : μ ≠ 0 := hL.ne'
        have hsq : ‖(gradient f x - gradient f y) - μ • (x - y)‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ, mul_pow, inner_smul_right]
          have hsimp : (μ + μ) * ((μ * μ / (μ + μ)) * ‖x - y‖ ^ 2 +
              (1 / (μ + μ)) * ‖gradient f x - gradient f y‖ ^ 2) =
              μ ^ 2 * ‖x - y‖ ^ 2 + ‖gradient f x - gradient f y‖ ^ 2 := by field_simp
          nlinarith
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
          (le_antisymm hsq (sq_nonneg _))))
      refine ⟨(isSmooth_iff_grad_mono_upper hf).mpr fun x y ↦ ?_,
        (isStronglyConvex_iff_convexOn_sub hf).mpr
          ((convexOn_univ_iff_grad_mono hfShift).mpr fun x y ↦ ?_)⟩
      · rw [hdg x y, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      · dsimp only [fShift]
        rw [gradient_sub_const_mul_quadPotential hf μ x,
          gradient_sub_const_mul_quadPotential hf μ y,
          show (gradient f x - μ • x) - (gradient f y - μ • y) =
            (gradient f x - gradient f y) - μ • (x - y) by module,
          hdg x y, sub_self, inner_zero_left]
  · have hdiff_pos : 0 < L - μ := sub_pos.mpr hlt
    rw [isSmooth_and_isStronglyConvex_iff_shifted hf,
      convexOn_and_isSmooth_iff_cocoercive hfShift hdiff_pos]
    refine forall₂_congr fun x y ↦ ?_
    dsimp only [fShift]
    rw [gradient_sub_const_mul_quadPotential hf μ x, gradient_sub_const_mul_quadPotential hf μ y,
      show (gradient f x - μ • x) - (gradient f y - μ • y) =
        (gradient f x - gradient f y) - μ • (x - y) by module]
    set Δx := x - y
    set Δg := gradient f x - gradient f y
    have hnorm : ‖Δg - μ • Δx‖ ^ 2 = ‖Δg‖ ^ 2 - 2 * μ * ⟪Δg, Δx⟫_ℝ + μ ^ 2 * ‖Δx‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ, mul_pow, inner_smul_right]; ring
    have hinner : ⟪Δg - μ • Δx, Δx⟫_ℝ = ⟪Δg, Δx⟫_ℝ - μ * ‖Δx‖ ^ 2 := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [hnorm, hinner, div_mul_eq_mul_div, one_mul, div_le_iff₀ hdiff_pos]
    constructor <;> intro h
    · have h1 : L * μ * ‖Δx‖ ^ 2 + ‖Δg‖ ^ 2 ≤ ⟪Δg, Δx⟫_ℝ * (L + μ) := by nlinarith
      have h2 := (div_le_iff₀ hsum_pos).mpr h1
      have hsplit : (L * μ * ‖Δx‖ ^ 2 + ‖Δg‖ ^ 2) / (L + μ) =
          (L * μ / (L + μ)) * ‖Δx‖ ^ 2 + (1 / (L + μ)) * ‖Δg‖ ^ 2 := by
        have hs0 : L + μ ≠ 0 := hsum_pos.ne'
        field_simp
      linarith
    · have hsplit : (L * μ * ‖Δx‖ ^ 2 + ‖Δg‖ ^ 2) / (L + μ) =
          (L * μ / (L + μ)) * ‖Δx‖ ^ 2 + (1 / (L + μ)) * ‖Δg‖ ^ 2 := by
        have hs0 : L + μ ≠ 0 := hsum_pos.ne'
        field_simp
      have h1 : L * μ * ‖Δx‖ ^ 2 + ‖Δg‖ ^ 2 ≤ ⟪Δg, Δx⟫_ℝ * (L + μ) :=
        (div_le_iff₀ hsum_pos).mp (by linarith)
      nlinarith

/-- **Smooth strongly convex interpolation characterization**: for a differentiable function
`f : ℝ^d → ℝ` with `0 ≤ μ < L`, `f` is `L`-smooth and `μ`-strongly convex if and only if
`f x + ⟪∇f(x), y - x⟫_ℝ + (1 / (2 * L)) ‖∇f(x) - ∇f(y)‖ ^ 2 +
  ((μ * L) / (2 * (L - μ))) ‖x - y - (1 / L) • (∇f(x) - ∇f(y))‖ ^ 2 ≤ f y`
for all `x, y ∈ ℝ^d`. -/
theorem isSmooth_and_isStronglyConvex_iff_interpolation {L μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (hμ : 0 ≤ μ) (hμL : μ < L) :
    (IsSmooth L f ∧ IsStronglyConvex μ f) ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 +
          ((μ * L) / (2 * (L - μ))) *
            ‖x - y - (1 / L) • (gradient f x - gradient f y)‖ ^ 2 ≤ f y := by
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  have hdiff_pos : 0 < L - μ := sub_pos.mpr hμL
  let fShift : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - μ * quadPotential x
  have hfShift : Differentiable ℝ fShift := hf.sub (differentiable_quadPotential.const_mul μ)
  rw [isSmooth_and_isStronglyConvex_iff_shifted hf,
    convexOn_and_isSmooth_iff_grad_norm_lower hfShift hdiff_pos]
  refine forall₂_congr fun x y ↦ ?_
  have hbreg_shift : fShift y - fShift x - ⟪gradient fShift x, y - x⟫_ℝ =
      (f y - f x - ⟪gradient f x, y - x⟫_ℝ) - (μ / 2) * ‖x - y‖ ^ 2 := by
    have h1 := bregmanDivergence_eq_inner_gradient fShift y x
    have h2 := bregmanDivergence_eq_inner_gradient f y x
    have heq : fShift = fun z ↦ 1 * f z + (-μ) * quadPotential z := by
      ext z; dsimp only [fShift]; ring
    have hlin : bregmanDivergence fShift y x =
        1 * bregmanDivergence f y x + (-μ) * bregmanDivergence quadPotential y x :=
      heq ▸ bregmanDivergence_linear_comb (hf x) (differentiable_quadPotential x) 1 (-μ) y
    rw [bregmanDivergence_quadPotential, norm_sub_rev y x] at hlin
    linarith
  have hgrad_diff : gradient fShift x - gradient fShift y =
      (gradient f x - gradient f y) - μ • (x - y) := by
    dsimp only [fShift]
    rw [gradient_sub_const_mul_quadPotential hf μ x, gradient_sub_const_mul_quadPotential hf μ y]
    module
  set Δx := x - y
  set Δg := gradient f x - gradient f y
  have hquad_eq : (μ / 2) * ‖Δx‖ ^ 2 + (1 / (2 * (L - μ))) * ‖Δg - μ • Δx‖ ^ 2 =
      (1 / (2 * L)) * ‖Δg‖ ^ 2 + ((μ * L) / (2 * (L - μ))) * ‖Δx - (1 / L) • Δg‖ ^ 2 := by
    have hn1 : ‖Δg - μ • Δx‖ ^ 2 = ‖Δg‖ ^ 2 - 2 * μ * ⟪Δg, Δx⟫_ℝ + μ ^ 2 * ‖Δx‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ, mul_pow, inner_smul_right]; ring
    have hn2 : ‖Δx - (1 / L) • Δg‖ ^ 2 =
        ‖Δx‖ ^ 2 - (2 / L) * ⟪Δg, Δx⟫_ℝ + (1 / L) ^ 2 * ‖Δg‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        inner_smul_right, real_inner_comm Δx Δg]
      ring
    rw [hn1, hn2]
    have hL0 : L ≠ 0 := hL.ne'
    have hd0 : L - μ ≠ 0 := hdiff_pos.ne'
    field_simp
    ring
  rw [hgrad_diff]
  dsimp only [Δx, Δg] at hquad_eq
  constructor <;> intro h <;> linarith

/-- **`List.TFAE` joint characterization of smoothness and strong convexity** for differentiable
`f : ℝ^d → ℝ` and `0 ≤ μ < L`, combining `IsSmooth L f ∧ IsStronglyConvex μ f`, Nesterov's
coercion inequality, and the Taylor–Hendrickx–Glineur interpolation inequality. -/
theorem isSmooth_and_isStronglyConvex_tfae {L μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 ≤ μ) (hμL : μ < L) :
    List.TFAE [
      IsSmooth L f ∧ IsStronglyConvex μ f,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ((L * μ) / (L + μ)) * ‖x - y‖ ^ 2 +
          (1 / (L + μ)) * ‖gradient f x - gradient f y‖ ^ 2 ≤
          ⟪gradient f x - gradient f y, x - y⟫_ℝ,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + (1 / (2 * L)) * ‖gradient f x - gradient f y‖ ^ 2 +
          ((μ * L) / (2 * (L - μ))) *
            ‖x - y - (1 / L) • (gradient f x - gradient f y)‖ ^ 2 ≤ f y] := by
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  tfae_have 1 ↔ 2 := isSmooth_and_isStronglyConvex_iff_coercivity hf hμ hμL.le hL
  tfae_have 1 ↔ 3 := isSmooth_and_isStronglyConvex_iff_interpolation hf hμ hμL
  tfae_finish

end JointSmoothStronglyConvex

end Papers.arxiv_2110_15470
