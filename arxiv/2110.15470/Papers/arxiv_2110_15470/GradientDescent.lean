module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Zhang, Jiani Wang, Hui Zhang, "New
   insights in smoothness and strong convexity with improved convergence of gradient descent",
   arXiv:2110.15470, https://arxiv.org/abs/2110.15470. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2110_15470.Duality

import Papers.arxiv_2110_15470.Smoothness
import Papers.arxiv_2110_15470.StrongConvexity

/-!
# Improved Linear Convergence of Gradient Descent under the Polyak–Łojasiewicz Condition

This module formalizes Section 4 of Lu Zhang, Jiani Wang, and Hui Zhang, *New insights in
smoothness and strong convexity with improved convergence of gradient descent* (`arXiv:2110.15470`,
2021-10-28, lines 359–394), directly on `EuclideanSpace ℝ (Fin d)`, together with a non-diagonal
two-dimensional joint benchmark witness on `EuclideanSpace ℝ (Fin 2)`.

Applying the strengthened convex `L`-smooth descent inequality to gradient descent with step size
`1 / L` under a nonempty optimal set and the Polyak–Łojasiewicz inequality improves the classical
per-step contraction factor `1 - ν / L` to `(L - ν) / (L + ν)`.

## Main declarations

- **Optimal set, optimal value, and Polyak–Łojasiewicz condition**:
  - `Papers.arxiv_2110_15470.optimalSet`,
    `Papers.arxiv_2110_15470.optimalValue`,
    `Papers.arxiv_2110_15470.optimalValue_eq_of_mem_optimalSet`,
    `Papers.arxiv_2110_15470.optimalValue_le_of_nonempty`.
  - `Papers.arxiv_2110_15470.IsPolyakLojasiewicz`,
    `Papers.arxiv_2110_15470.isPolyakLojasiewicz_iff_tauCeti`,
    `Papers.arxiv_2110_15470.IsStronglyConvex.nonempty_optimalSet_and_isPolyakLojasiewicz`.
- **Descent bounds and linear convergence rates**:
  - `Papers.arxiv_2110_15470.gradDescentStep_le_sub_norm_grad_sq`,
    `Papers.arxiv_2110_15470.gradDescentStep_convex_le_sub_norm_grad_sq`,
    `Papers.arxiv_2110_15470.pl_param_le_smooth_param`.
  - `Papers.arxiv_2110_15470.gradDescentStep_linear_convergence`,
    `Papers.arxiv_2110_15470.gradDescentIter_linear_convergence_step`,
    `Papers.arxiv_2110_15470.gradDescentIter_linear_convergence`.
  - `Papers.arxiv_2110_15470.gradDescentStep_improved_linear_convergence`,
    `Papers.arxiv_2110_15470.gradDescentIter_improved_linear_convergence_step`,
    `Papers.arxiv_2110_15470.gradDescentIter_improved_linear_convergence`,
    `Papers.arxiv_2110_15470.improved_rate_lt_classical_rate`.
- **Two-dimensional non-diagonal benchmark witness**:
  - `Papers.arxiv_2110_15470.coupledQuadraticBench`,
    `Papers.arxiv_2110_15470.coupledQuadraticBench_joint_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2110.15470`, Section 4, Lemma 4.1, Proposition 4.1,
Eq. (24)–(30), `main.tex:359–393`).

## Formalization Notes

None.
-/

public section

open PaperLib.Optimization.FirstOrder Set
open scoped InnerProductSpace

namespace Papers.arxiv_2110_15470

/-! ### 1. Improved linear convergence of gradient descent -/

section ImprovedGradientDescent

variable {d : ℕ}

/-- The global solution set `𝒳* = {x ∈ ℝ^d | IsMinOn f Set.univ x}` of the unconstrained
minimization problem `min_{x ∈ ℝ^d} f(x)`. -/
@[expose] def optimalSet (f : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | IsMinOn f Set.univ x}

/-- Definitional unfolding of `optimalSet`. -/
theorem optimalSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    optimalSet f = {x | IsMinOn f Set.univ x} :=
  rfl

@[simp, grind =]
theorem mem_optimalSet_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ optimalSet f ↔ IsMinOn f Set.univ x :=
  Iff.rfl

/-- The optimal function value `f̄ = sInf (Set.range f)` on `ℝ^d`. Analytical bounds guard `sInf`
with `(optimalSet f).Nonempty` so that `Set.range f` attains its global minimum. -/
@[expose] noncomputable def optimalValue (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf (Set.range f)

/-- Definitional unfolding of `optimalValue`. -/
theorem optimalValue_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    optimalValue f = sInf (Set.range f) :=
  rfl

/-- At every global minimizer `xStar ∈ optimalSet f`, `optimalValue f` equals `f xStar`. -/
theorem optimalValue_eq_of_mem_optimalSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hx : xStar ∈ optimalSet f) :
    optimalValue f = f xStar := by
  rw [optimalValue_def]
  have hmin := isMinOn_univ_iff.mp (mem_optimalSet_iff.mp hx)
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨f xStar, by rintro _ ⟨y, rfl⟩; exact hmin y⟩ ⟨xStar, rfl⟩
  · exact le_csInf ⟨f xStar, xStar, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact hmin y)

/-- When `optimalSet f` is nonempty, `optimalValue f` is a global lower bound on `f`. -/
theorem optimalValue_le_of_nonempty {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopt : (optimalSet f).Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    optimalValue f ≤ f x := by
  obtain ⟨xStar, hxStar⟩ := hopt
  rw [optimalValue_eq_of_mem_optimalSet hxStar]
  exact isMinOn_univ_iff.mp (mem_optimalSet_iff.mp hxStar) x

/-- The Polyak–Łojasiewicz (PL) inequality with modulus `ν : ℝ` on `ℝ^d`:
`ν * (f x - optimalValue f) ≤ (1 / 2) * ‖gradient f x‖ ^ 2` for every `x ∈ ℝ^d`. -/
@[expose] def IsPolyakLojasiewicz (ν : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d),
    ν * (f x - optimalValue f) ≤ (1 / 2) * ‖gradient f x‖ ^ 2

/-- Definitional unfolding of `IsPolyakLojasiewicz`. -/
theorem isPolyakLojasiewicz_def (ν : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPolyakLojasiewicz ν f =
      ∀ x : EuclideanSpace ℝ (Fin d),
        ν * (f x - optimalValue f) ≤ (1 / 2) * ‖gradient f x‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem isPolyakLojasiewicz_iff {ν : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPolyakLojasiewicz ν f ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        ν * (f x - optimalValue f) ≤ (1 / 2) * ‖gradient f x‖ ^ 2 :=
  Iff.rfl

/-- Bridge to the shared `TauCeti.IsPolyakLojasiewicz` predicate: when `optimalSet f` is nonempty
and `0 < ν`, `IsPolyakLojasiewicz ν f` agrees with
`TauCeti.IsPolyakLojasiewicz ν (optimalValue f) f (gradient f)`. -/
theorem isPolyakLojasiewicz_iff_tauCeti {ν : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopt : (optimalSet f).Nonempty) (hν : 0 < ν) :
    IsPolyakLojasiewicz ν f ↔
      TauCeti.IsPolyakLojasiewicz ν (optimalValue f) f (gradient f) := by
  rw [isPolyakLojasiewicz_iff, TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨fun h ↦ ⟨hν, fun x ↦ ⟨optimalValue_le_of_nonempty hopt x, by linarith [h x]⟩⟩,
    fun ⟨_, h⟩ x ↦ by linarith [(h x).2]⟩

/-- Every differentiable `μ`-strongly convex function on `ℝ^d` with `0 < μ` has a nonempty
optimal set and satisfies `IsPolyakLojasiewicz μ f`. -/
theorem IsStronglyConvex.nonempty_optimalSet_and_isPolyakLojasiewicz {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (hμ : 0 < μ)
    (hsc : IsStronglyConvex μ f) :
    (optimalSet f).Nonempty ∧ IsPolyakLojasiewicz μ f := by
  have hsc_on : StrongConvexOn Set.univ μ f := (isStronglyConvex_iff_strongConvexOn hf).mp hsc
  obtain ⟨xStar, hxStar, -⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hsc_on
  have hx_mem : xStar ∈ optimalSet f := mem_optimalSet_iff.mpr hxStar
  refine ⟨⟨xStar, hx_mem⟩, isPolyakLojasiewicz_iff.mpr fun x ↦ ?_⟩
  rw [optimalValue_eq_of_mem_optimalSet hx_mem]
  have hlow := isStronglyConvex_iff_quad_lower.mp hsc x xStar
  have hsq : 0 ≤ ‖gradient f x + μ • (xStar - x)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow, inner_smul_right] at hsq
  nlinarith

/-- One-step `L`-smooth descent bound for gradient descent with step size `1 / L` (`0 < L`):
`f (gradDescentStep L f x) ≤ f x - (1 / (2 * L)) * ‖gradient f x‖ ^ 2`. -/
theorem gradDescentStep_le_sub_norm_grad_sq {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L) (hsm : IsSmooth L f) (x : EuclideanSpace ℝ (Fin d)) :
    f (gradDescentStep L f x) ≤ f x - (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by
  have hupp := isSmooth_iff_quad_upper.mp hsm x (gradDescentStep L f x)
  have hdiff : gradDescentStep L f x - x = -((1 / L) • gradient f x) := by
    rw [gradDescentStep_apply]; abel
  rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow] at hupp
  have hL0 : L ≠ 0 := hL.ne'
  have hcoef : -((1 / L) * ‖gradient f x‖ ^ 2) + (L / 2) * ((1 / L) ^ 2 * ‖gradient f x‖ ^ 2) =
      -((1 / (2 * L)) * ‖gradient f x‖ ^ 2) := by
    field_simp; ring
  linarith

private lemma gradDescentIter_eq_self_of_isSmooth_of_mem_optimalSet {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 < L) (hsm : IsSmooth L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hx : xStar ∈ optimalSet f) (k : ℕ) :
    gradDescentIter L f xStar k = xStar := by
  have hdesc := gradDescentStep_le_sub_norm_grad_sq hL hsm xStar
  have hmin := isMinOn_univ_iff.mp (mem_optimalSet_iff.mp hx) (gradDescentStep L f xStar)
  have hpos : 0 < 1 / (2 * L) := by positivity
  have hsq : ‖gradient f xStar‖ ^ 2 ≤ 0 := by nlinarith
  have hg0 : gradient f xStar = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  induction k with
  | zero => simp
  | succ k ih => rw [gradDescentIter_succ, ih, gradDescentStep_apply, hg0, smul_zero, sub_zero]

/-- Strengthened one-step descent bound for a convex differentiable `L`-smooth function (`0 < L`)
under gradient descent with step size `1 / L`:
`f (gradDescentStep L f x) ≤ f x - (1 / (2 * L)) ‖∇f(x)‖ ^ 2 - (1 / (2 * L)) ‖∇f(x⁺)‖ ^ 2`. -/
theorem gradDescentStep_convex_le_sub_norm_grad_sq {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f) (hL : 0 < L) (hsm : IsSmooth L f)
    (x : EuclideanSpace ℝ (Fin d)) :
    f (gradDescentStep L f x) ≤
      f x - (1 / (2 * L)) * ‖gradient f x‖ ^ 2 -
        (1 / (2 * L)) * ‖gradient f (gradDescentStep L f x)‖ ^ 2 := by
  set xPlus := gradDescentStep L f x
  have hbreg := ((isSmooth_iff_grad_norm_lower_of_convexOn hconv hf hL).mp hsm) xPlus x
  have hdiff : x - xPlus = (1 / L) • gradient f x := by
    dsimp only [xPlus]; rw [gradDescentStep_apply]; abel
  rw [hdiff, inner_smul_right, norm_sub_sq_real] at hbreg
  have hL0 : L ≠ 0 := hL.ne'
  have hsimp : (1 / L) * ⟪gradient f xPlus, gradient f x⟫_ℝ +
      (1 / (2 * L)) * (‖gradient f xPlus‖ ^ 2 - 2 * ⟪gradient f xPlus, gradient f x⟫_ℝ +
        ‖gradient f x‖ ^ 2) =
      (1 / (2 * L)) * ‖gradient f x‖ ^ 2 + (1 / (2 * L)) * ‖gradient f xPlus‖ ^ 2 := by
    field_simp; ring
  linarith

/-- Compatibility bound `ν ≤ L` between the Polyak–Łojasiewicz modulus `ν` and smoothness
parameter `L > 0` for any non-constant function (`∃ x, optimalValue f < f x`) with nonempty
optimal set. -/
theorem pl_param_le_smooth_param {L ν : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L) (hsm : IsSmooth L f) (hopt : (optimalSet f).Nonempty)
    (hpl : IsPolyakLojasiewicz ν f) (hne : ∃ x : EuclideanSpace ℝ (Fin d), optimalValue f < f x) :
    ν ≤ L := by
  obtain ⟨x, hx⟩ := hne
  have hstep := gradDescentStep_le_sub_norm_grad_sq hL hsm x
  have hplx := isPolyakLojasiewicz_iff.mp hpl x
  have hlow := optimalValue_le_of_nonempty hopt (gradDescentStep L f x)
  have hmul : (1 / L) * (ν * (f x - optimalValue f)) ≤
      (1 / L) * ((1 / 2) * ‖gradient f x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hplx (by positivity)
  have hring : (1 / L) * ((1 / 2) * ‖gradient f x‖ ^ 2) = (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by
    ring
  have hgap_pos : 0 < f x - optimalValue f := sub_pos.mpr hx
  have hprod : (ν / L) * (f x - optimalValue f) ≤ 1 * (f x - optimalValue f) := by
    rw [div_eq_inv_mul, ← one_div]
    linarith
  have hdiv : ν / L ≤ 1 := le_of_mul_le_mul_right hprod hgap_pos
  exact (div_le_one hL).mp hdiv

/-- **Classical per-step linear convergence of gradient descent under PL**: if `f : ℝ^d → ℝ` is
`L`-smooth (`0 < L`), has a nonempty optimal set, and satisfies `IsPolyakLojasiewicz ν f`, then
for every `x ∈ ℝ^d`,
`0 ≤ f (gradDescentStep L f x) - optimalValue f ≤ (1 - ν / L) * (f x - optimalValue f)`. -/
theorem gradDescentStep_linear_convergence {L ν : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L) (hsm : IsSmooth L f) (hopt : (optimalSet f).Nonempty)
    (hpl : IsPolyakLojasiewicz ν f) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ f (gradDescentStep L f x) - optimalValue f ∧
      f (gradDescentStep L f x) - optimalValue f ≤ (1 - ν / L) * (f x - optimalValue f) := by
  refine ⟨sub_nonneg.mpr (optimalValue_le_of_nonempty hopt _), ?_⟩
  have hstep := gradDescentStep_le_sub_norm_grad_sq hL hsm x
  have hplx := isPolyakLojasiewicz_iff.mp hpl x
  have hmul : (1 / L) * (ν * (f x - optimalValue f)) ≤
      (1 / L) * ((1 / 2) * ‖gradient f x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hplx (by positivity)
  have h1 : (1 / L) * (ν * (f x - optimalValue f)) = (ν / L) * (f x - optimalValue f) := by ring
  have h2 : (1 / L) * ((1 / 2) * ‖gradient f x‖ ^ 2) = (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by
    ring
  linarith

/-- **Classical per-iterate linear convergence of gradient descent under PL**: for any `x₀ ∈ ℝ^d`
and `k : ℕ`, `0 ≤ f (x_{k+1}) - optimalValue f ≤ (1 - ν / L) * (f (x_k) - optimalValue f)`. -/
theorem gradDescentIter_linear_convergence_step {L ν : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L) (hsm : IsSmooth L f) (hopt : (optimalSet f).Nonempty)
    (hpl : IsPolyakLojasiewicz ν f) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ f (gradDescentIter L f x₀ (k + 1)) - optimalValue f ∧
      f (gradDescentIter L f x₀ (k + 1)) - optimalValue f ≤
        (1 - ν / L) * (f (gradDescentIter L f x₀ k) - optimalValue f) := by
  rw [gradDescentIter_succ]
  exact gradDescentStep_linear_convergence hL hsm hopt hpl (gradDescentIter L f x₀ k)

/-- **Multi-step classical linear convergence of gradient descent under PL**: for any `x₀ ∈ ℝ^d`
and `k : ℕ`,
`0 ≤ f (gradDescentIter L f x₀ k) - optimalValue f ≤ (1 - ν / L) ^ k * (f x₀ - optimalValue f)`. -/
theorem gradDescentIter_linear_convergence {L ν : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 < L) (hsm : IsSmooth L f) (hopt : (optimalSet f).Nonempty)
    (hpl : IsPolyakLojasiewicz ν f) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ f (gradDescentIter L f x₀ k) - optimalValue f ∧
      f (gradDescentIter L f x₀ k) - optimalValue f ≤
        (1 - ν / L) ^ k * (f x₀ - optimalValue f) := by
  refine ⟨sub_nonneg.mpr (optimalValue_le_of_nonempty hopt _), ?_⟩
  rcases eq_or_lt_of_le (optimalValue_le_of_nonempty hopt x₀) with h_eq | h_lt
  · have hx₀_opt : x₀ ∈ optimalSet f :=
      mem_optimalSet_iff.mpr
        (isMinOn_univ_iff.mpr fun y ↦ h_eq ▸ optimalValue_le_of_nonempty hopt y)
    rw [gradDescentIter_eq_self_of_isSmooth_of_mem_optimalSet hL hsm hx₀_opt k, ← h_eq,
      sub_self, mul_zero]
  · have hνL : ν ≤ L := pl_param_le_smooth_param hL hsm hopt hpl ⟨x₀, h_lt⟩
    have hrate_nn : 0 ≤ 1 - ν / L := sub_nonneg.mpr ((div_le_one hL).mpr hνL)
    induction k with
    | zero => simp
    | succ k ih =>
      calc f (gradDescentIter L f x₀ (k + 1)) - optimalValue f
          ≤ (1 - ν / L) * (f (gradDescentIter L f x₀ k) - optimalValue f) :=
            (gradDescentIter_linear_convergence_step hL hsm hopt hpl x₀ k).2
        _ ≤ (1 - ν / L) * ((1 - ν / L) ^ k * (f x₀ - optimalValue f)) :=
            mul_le_mul_of_nonneg_left ih hrate_nn
        _ = (1 - ν / L) ^ (k + 1) * (f x₀ - optimalValue f) := by rw [pow_succ', mul_assoc]

/-- **Improved per-step linear convergence of gradient descent for convex `L`-smooth PL
potentials**: if `f : ℝ^d → ℝ` is differentiable, convex, and `L`-smooth (`0 < L`), has a nonempty
optimal set, and satisfies `IsPolyakLojasiewicz ν f` with `0 ≤ ν`, then for every `x ∈ ℝ^d`,
`0 ≤ f (gradDescentStep L f x) - optimalValue f ≤ ((L - ν) / (L + ν)) * (f x - optimalValue f)`. -/
theorem gradDescentStep_improved_linear_convergence {L ν : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f) (hL : 0 < L) (hsm : IsSmooth L f)
    (hopt : (optimalSet f).Nonempty) (hν : 0 ≤ ν) (hpl : IsPolyakLojasiewicz ν f)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ f (gradDescentStep L f x) - optimalValue f ∧
      f (gradDescentStep L f x) - optimalValue f ≤
        ((L - ν) / (L + ν)) * (f x - optimalValue f) := by
  set xPlus := gradDescentStep L f x
  refine ⟨sub_nonneg.mpr (optimalValue_le_of_nonempty hopt xPlus), ?_⟩
  have hstep3 : f xPlus ≤
      f x - (1 / (2 * L)) * ‖gradient f x‖ ^ 2 - (1 / (2 * L)) * ‖gradient f xPlus‖ ^ 2 :=
    gradDescentStep_convex_le_sub_norm_grad_sq hf hconv hL hsm x
  have hpl_x := isPolyakLojasiewicz_iff.mp hpl x
  have hpl_plus := isPolyakLojasiewicz_iff.mp hpl xPlus
  have hm1 : (ν / L) * (f x - optimalValue f) ≤ (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hpl_x (by positivity : 0 ≤ 1 / L)
    linarith [show (1 / L) * (ν * (f x - optimalValue f)) = (ν / L) * (f x - optimalValue f) by
      ring, show (1 / L) * ((1 / 2) * ‖gradient f x‖ ^ 2) =
      (1 / (2 * L)) * ‖gradient f x‖ ^ 2 by ring]
  have hm2 : (ν / L) * (f xPlus - optimalValue f) ≤ (1 / (2 * L)) * ‖gradient f xPlus‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hpl_plus (by positivity : 0 ≤ 1 / L)
    linarith [show (1 / L) * (ν * (f xPlus - optimalValue f)) =
      (ν / L) * (f xPlus - optimalValue f) by ring,
      show (1 / L) * ((1 / 2) * ‖gradient f xPlus‖ ^ 2) =
      (1 / (2 * L)) * ‖gradient f xPlus‖ ^ 2 by ring]
  have hcomb : (1 + ν / L) * (f xPlus - optimalValue f) ≤
      (1 - ν / L) * (f x - optimalValue f) := by linarith
  have hsum_pos : 0 < L + ν := add_pos_of_pos_of_nonneg hL hν
  have hmul := mul_le_mul_of_nonneg_left hcomb hL.le
  have hL0 : L ≠ 0 := hL.ne'
  have hlhs : L * ((1 + ν / L) * (f xPlus - optimalValue f)) =
      (f xPlus - optimalValue f) * (L + ν) := by field_simp
  have hrhs : L * ((1 - ν / L) * (f x - optimalValue f)) =
      (L - ν) * (f x - optimalValue f) := by field_simp
  rw [hlhs, hrhs] at hmul
  have hdiv := (le_div_iff₀ hsum_pos).mpr hmul
  rwa [← div_mul_eq_mul_div] at hdiv

/-- **Improved per-iterate linear convergence of gradient descent for convex `L`-smooth PL
potentials**: for any `x₀ ∈ ℝ^d` and `k : ℕ`,
`0 ≤ f (x_{k+1}) - optimalValue f ≤ ((L - ν) / (L + ν)) * (f (x_k) - optimalValue f)`. -/
theorem gradDescentIter_improved_linear_convergence_step {L ν : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f)
    (hL : 0 < L) (hsm : IsSmooth L f) (hopt : (optimalSet f).Nonempty) (hν : 0 ≤ ν)
    (hpl : IsPolyakLojasiewicz ν f) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ f (gradDescentIter L f x₀ (k + 1)) - optimalValue f ∧
      f (gradDescentIter L f x₀ (k + 1)) - optimalValue f ≤
        ((L - ν) / (L + ν)) * (f (gradDescentIter L f x₀ k) - optimalValue f) := by
  rw [gradDescentIter_succ]
  exact gradDescentStep_improved_linear_convergence hf hconv hL hsm hopt hν hpl
    (gradDescentIter L f x₀ k)

/-- **Multi-step improved linear convergence of gradient descent for convex `L`-smooth PL
potentials**: for any `x₀ ∈ ℝ^d` and `k : ℕ`,
`0 ≤ f (gradDescentIter L f x₀ k) - optimalValue f ≤ ((L - ν) / (L + ν)) ^ k * (f x₀ - f̄)`. -/
theorem gradDescentIter_improved_linear_convergence {L ν : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f)
    (hL : 0 < L) (hsm : IsSmooth L f) (hopt : (optimalSet f).Nonempty) (hν : 0 ≤ ν)
    (hpl : IsPolyakLojasiewicz ν f) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ f (gradDescentIter L f x₀ k) - optimalValue f ∧
      f (gradDescentIter L f x₀ k) - optimalValue f ≤
        ((L - ν) / (L + ν)) ^ k * (f x₀ - optimalValue f) := by
  refine ⟨sub_nonneg.mpr (optimalValue_le_of_nonempty hopt _), ?_⟩
  rcases eq_or_lt_of_le (optimalValue_le_of_nonempty hopt x₀) with h_eq | h_lt
  · have hx₀_opt : x₀ ∈ optimalSet f :=
      mem_optimalSet_iff.mpr
        (isMinOn_univ_iff.mpr fun y ↦ h_eq ▸ optimalValue_le_of_nonempty hopt y)
    rw [gradDescentIter_eq_self_of_isSmooth_of_mem_optimalSet hL hsm hx₀_opt k, ← h_eq,
      sub_self, mul_zero]
  · have hνL : ν ≤ L := pl_param_le_smooth_param hL hsm hopt hpl ⟨x₀, h_lt⟩
    have hrate_nn : 0 ≤ (L - ν) / (L + ν) :=
      div_nonneg (sub_nonneg.mpr hνL) (add_pos_of_pos_of_nonneg hL hν).le
    induction k with
    | zero => simp
    | succ k ih =>
      calc f (gradDescentIter L f x₀ (k + 1)) - optimalValue f
          ≤ ((L - ν) / (L + ν)) * (f (gradDescentIter L f x₀ k) - optimalValue f) :=
            (gradDescentIter_improved_linear_convergence_step hf hconv hL hsm hopt hν hpl x₀ k).2
        _ ≤ ((L - ν) / (L + ν)) * (((L - ν) / (L + ν)) ^ k * (f x₀ - optimalValue f)) :=
            mul_le_mul_of_nonneg_left ih hrate_nn
        _ = ((L - ν) / (L + ν)) ^ (k + 1) * (f x₀ - optimalValue f) := by
            rw [pow_succ', mul_assoc]

/-- Strict contraction improvement: for `0 < ν < L`, the convex-smooth factor `(L - ν) / (L + ν)`
is strictly positive and strictly smaller than the classical PL factor `1 - ν / L < 1`. -/
theorem improved_rate_lt_classical_rate {L ν : ℝ} (hν : 0 < ν) (hνL : ν < L) :
    0 < (L - ν) / (L + ν) ∧ (L - ν) / (L + ν) < 1 - ν / L ∧ 1 - ν / L < 1 := by
  have hL : 0 < L := hν.trans hνL
  have hsub : 0 < L - ν := sub_pos.mpr hνL
  have hsum : 0 < L + ν := add_pos hL hν
  refine ⟨div_pos hsub hsum, ?_, ?_⟩
  · have hdiff : (1 - ν / L) - (L - ν) / (L + ν) = (ν * (L - ν)) / (L * (L + ν)) := by
      have hL0 : L ≠ 0 := hL.ne'
      have hs0 : L + ν ≠ 0 := hsum.ne'
      field_simp
      ring
    have hpos : 0 < (ν * (L - ν)) / (L * (L + ν)) := by positivity
    linarith
  · have hdiv_pos : 0 < ν / L := div_pos hν hL
    linarith

end ImprovedGradientDescent

/-! ### 2. Non-degenerate two-dimensional coupled quadratic benchmark witness -/

section CoupledQuadraticBenchmark

/-- Non-diagonal coupled quadratic benchmark on `ℝ^2` with Hessian `[[2, 1], [1, 2]]` (eigenvalues
`μ = 1` and `L = 3`) and unique global minimizer `x* = (1, -1)` attaining minimum `-1`:
`coupledQuadraticBench(x₀, x₁) = x₀² + x₀ x₁ + x₁² - x₀ + x₁`. -/
@[expose] noncomputable def coupledQuadraticBench (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + x 0 * x 1 + (x 1) ^ 2 - x 0 + x 1

/-- Definitional unfolding of `coupledQuadraticBench`. -/
theorem coupledQuadraticBench_def (x : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadraticBench x = (x 0) ^ 2 + x 0 * x 1 + (x 1) ^ 2 - x 0 + x 1 :=
  rfl

@[simp, grind =]
theorem coupledQuadraticBench_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadraticBench x = (x 0) ^ 2 + x 0 * x 1 + (x 1) ^ 2 - x 0 + x 1 :=
  rfl

private lemma hasGradientAt_coupledQuadraticBench (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt coupledQuadraticBench !₂[2 * x 0 + x 1 - 1, x 0 + 2 * x 1 + 1] x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) p1 x := p1.hasFDerivAt
  have hfd := ((((hp0.mul hp0).add (hp0.mul hp1)).add (hp1.mul hp1)).sub hp0).add hp1
  convert hfd using 1
  · ext z
    simp only [coupledQuadraticBench_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · ext v
    simp only [add_apply, sub_apply, smul_apply, p0, p1, PiLp.proj_apply,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_trivial, smul_eq_mul]
    ring

private lemma differentiable_coupledQuadraticBench : Differentiable ℝ coupledQuadraticBench :=
  fun x ↦ (hasGradientAt_coupledQuadraticBench x).differentiableAt

private lemma bregmanDivergence_coupledQuadraticBench (x y : EuclideanSpace ℝ (Fin 2)) :
    bregmanDivergence coupledQuadraticBench x y =
      (x 0 - y 0) ^ 2 + (x 0 - y 0) * (x 1 - y 1) + (x 1 - y 1) ^ 2 := by
  rw [bregmanDivergence_eq_inner_gradient, (hasGradientAt_coupledQuadraticBench y).gradient,
    coupledQuadraticBench_apply, coupledQuadraticBench_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, star_trivial]
  ring

private lemma isSmooth_three_coupledQuadraticBench : IsSmooth 3 coupledQuadraticBench := by
  rw [isSmooth_iff]
  intro x y
  rw [bregmanDivergence_coupledQuadraticBench, bregmanDivergence_quadPotential,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ((x 0 - y 0) - (x 1 - y 1)) ^ 2 := by positivity
  linarith

private lemma isStronglyConvex_one_coupledQuadraticBench :
    IsStronglyConvex 1 coupledQuadraticBench := by
  rw [isStronglyConvex_iff]
  intro x y
  rw [bregmanDivergence_coupledQuadraticBench, bregmanDivergence_quadPotential,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ((x 0 - y 0) + (x 1 - y 1)) ^ 2 := by positivity
  linarith

private lemma minimizer_mem_optimalSet_coupledQuadraticBench :
    (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ optimalSet coupledQuadraticBench := by
  rw [mem_optimalSet_iff, isMinOn_univ_iff]
  intro x
  simp only [coupledQuadraticBench_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h1 : 0 ≤ (3 / 4 : ℝ) * (x 0 + x 1) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 4 : ℝ) * (x 0 - x 1 - 2) ^ 2 := by positivity
  linarith

/-- **Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the coupled
non-diagonal quadratic objective `coupledQuadraticBench` simultaneously satisfies
`Differentiable ℝ`, `ConvexOn ℝ Set.univ`, `InGammaClass`, `IsSmooth 3`, `IsStronglyConvex 1`,
`(optimalSet coupledQuadraticBench).Nonempty`, `IsPolyakLojasiewicz 1`,
`optimalValue coupledQuadraticBench = -1`, and the improved per-step contraction bound
`coupledQuadraticBench (gradDescentIter 3 coupledQuadraticBench 0 1) - (-1) ≤
  (1 / 2) * (coupledQuadraticBench 0 - (-1))`. -/
theorem coupledQuadraticBench_joint_witness :
    Differentiable ℝ coupledQuadraticBench ∧
      ConvexOn ℝ Set.univ coupledQuadraticBench ∧
      InGammaClass coupledQuadraticBench ∧
      IsSmooth 3 coupledQuadraticBench ∧
      IsStronglyConvex 1 coupledQuadraticBench ∧
      (optimalSet coupledQuadraticBench).Nonempty ∧
      IsPolyakLojasiewicz 1 coupledQuadraticBench ∧
      optimalValue coupledQuadraticBench = -1 ∧
      coupledQuadraticBench (gradDescentIter 3 coupledQuadraticBench 0 1) - (-1) ≤
        (1 / 2) * (coupledQuadraticBench 0 - (-1)) := by
  have hf : Differentiable ℝ coupledQuadraticBench := differentiable_coupledQuadraticBench
  have hsm : IsSmooth 3 coupledQuadraticBench := isSmooth_three_coupledQuadraticBench
  have hsc : IsStronglyConvex 1 coupledQuadraticBench := isStronglyConvex_one_coupledQuadraticBench
  have hconv : ConvexOn ℝ Set.univ coupledQuadraticBench :=
    hsc.convexOn hf zero_le_one
  have hgamma : InGammaClass coupledQuadraticBench :=
    hsc.inGammaClass hf zero_lt_one
  obtain ⟨hopt, hpl⟩ := hsc.nonempty_optimalSet_and_isPolyakLojasiewicz hf zero_lt_one
  have hval : optimalValue coupledQuadraticBench = -1 := by
    rw [optimalValue_eq_of_mem_optimalSet minimizer_mem_optimalSet_coupledQuadraticBench]
    simp only [coupledQuadraticBench_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hiter := (gradDescentIter_improved_linear_convergence_step hf hconv
    (by norm_num : (0 : ℝ) < 3) hsm hopt zero_le_one hpl 0 0).2
  rw [gradDescentIter_zero, hval, show ((3 : ℝ) - 1) / (3 + 1) = 1 / 2 by norm_num] at hiter
  exact ⟨hf, hconv, hgamma, hsm, hsc, hopt, hpl, hval, hiter⟩

end CoupledQuadraticBenchmark

end Papers.arxiv_2110_15470
