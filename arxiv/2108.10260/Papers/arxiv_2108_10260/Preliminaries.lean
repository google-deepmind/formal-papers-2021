module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Purnanand Elango, Ufuk Topcu,
   Behçet Açıkmeşe, "Proportional-Integral Projected Gradient Method for Conic Optimization",
   arXiv:2108.10260, https://arxiv.org/abs/2108.10260. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Jensen

/-!
# Preliminaries for the Proportional-Integral Projected Gradient Method

Foundational definitions, optimality criteria, and convex/conic projection inequalities for
*Proportional-Integral Projected Gradient Method for Conic Optimization* (`arXiv:2108.10260v2`).

## Main declarations

- `Papers.arxiv_2108_10260.bregman`: Bregman divergence `B_f(z, z')`.
- `Papers.arxiv_2108_10260.IsStronglyConvex`, `Papers.arxiv_2108_10260.IsSmooth`:
  `μ`-strong convexity (`μ = 0` for convexity) and `λ`-smoothness of `f` via `B_f`.
- `Papers.arxiv_2108_10260.convexOn_weighted_sum_le`: weighted finite Jensen inequality.
- `Papers.arxiv_2108_10260.ConicProblem`: conic optimization problem `(f, g, H, D, K)`.
- `Papers.arxiv_2108_10260.ConicProblem.IsSlackFeasible`,
  `Papers.arxiv_2108_10260.ConicProblem.IsSlackOptimal`,
  `Papers.arxiv_2108_10260.ConicProblem.isSlackOptimal_iff_isOptimal`: equality-constrained
  slack reformulation and exact equivalence with conic optimality.
- `Papers.arxiv_2108_10260.ConicProblem.quadDist`: quadratic distance `d_K(w)`.
- `Papers.arxiv_2108_10260.ConicProblem.lagrangian`: saddle-point Lagrangian `L(z, w)`.
- `Papers.arxiv_2108_10260.ConicProblem.Assumptions`: standing assumptions (continuously
  differentiable `f`, `μ`-strong convexity and `λ`-smoothness with `0 ≤ μ ≤ λ`, closed convex `D`
  and closed convex cone `K`, and saddle point `(z⋆, w⋆) ∈ D × K°`).
- `Papers.arxiv_2108_10260.ConicProblem.isOptimal_of_primalDualGap_nonpos`,
  `Papers.arxiv_2108_10260.ConicProblem.isOptimal_of_isSaddlePoint`,
  `Papers.arxiv_2108_10260.ConicProblem.primalDualGap_eq_zero_of_nonpos`: KKT saddle-point
  optimality sufficient condition and zero primal-dual gap characterization.
- `Papers.arxiv_2108_10260.ConicProblem.convexOn_quadDist`,
  `Papers.arxiv_2108_10260.ConicProblem.convexOn_lagrangian_fst`,
  `Papers.arxiv_2108_10260.ConicProblem.convexOn_neg_lagrangian_snd`: convexity helpers used in
  ergodic convergence proofs.

## Source correspondence

- `introduction/introduction.tex`: conic optimization `\eqref{opt: conic}`, slack reformulation
  `\eqref{opt: slack}`, and saddle-point reformulation `\eqref{opt: saddle}`.
- `preliminary/preliminary.tex`: Bregman divergence `\eqref{eqn: Bregman}`, strong convexity
  `\eqref{eqn: strongly convex}`, smoothness, projections `\eqref{eqn: projection}`, polar cones
  `\eqref{eqn: polar cone}`.
- `method/method.tex`: `\eqref{eqn: dist func}`, `\eqref{eqn: Lagrangian}`,
  `Assumption \ref{asp: opt}`, `Proposition \ref{prop: kkt}`.
- `appendix/prop.tex`: `Lemma \ref{lem: set optimal}`, `Lemma \ref{lem: polar cone}`, proof of
  `Proposition \ref{prop: kkt}`.
- `appendix/lem.tex`: `\eqref{eqn: 3pt}`, `\eqref{eqn: los}`, `Lemma \ref{lem: projection}`,
  `Lemma \ref{lem: Moreau}`.
- `appendix/thm1.tex`: `Lemma \ref{lem: Jensen}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2108_10260

open scoped InnerProductSpace Matrix.Norms.L2Operator
open PaperLib.Optimization.FirstOrder

/-! ### Bregman divergence, strong convexity, smoothness, and basic identities -/

section BregmanAndRegularity

variable {n : Type*} [Fintype n]

/-- The Bregman divergence `B_f(z, z') = f z - f z' - ⟪grad z', z - z'⟫` from `z` to `z'`
associated with a function `f` and its gradient `grad`. When `f` is Fréchet differentiable with
`HasGradientAt f (grad z') z'`, this coincides with `bregmanDivergence f z z'`. -/
noncomputable def bregman (f : EuclideanSpace ℝ n → ℝ)
    (grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (z z' : EuclideanSpace ℝ n) : ℝ :=
  f z - f z' - ⟪grad z', z - z'⟫_ℝ

/-- Definitional formula for `bregman`. -/
lemma bregman_def (f : EuclideanSpace ℝ n → ℝ) (grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (z z' : EuclideanSpace ℝ n) :
    bregman f grad z z' = f z - f z' - ⟪grad z', z - z'⟫_ℝ := rfl

/-- When `HasGradientAt f (grad z') z'`, `bregman f grad z z'` coincides with
`bregmanDivergence f z z'`. -/
theorem bregman_eq_bregmanDivergence {f : EuclideanSpace ℝ n → ℝ}
    {grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {z z' : EuclideanSpace ℝ n}
    (hf : HasGradientAt f (grad z') z') :
    bregman f grad z z' = bregmanDivergence f z z' := by
  rw [bregman_def,
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp hf).bregmanDivergence_eq z]
  rfl

/-- `μ`-strong convexity of `f` (with `0 ≤ μ`, reducing to convexity when `μ = 0`) in terms of
its Bregman divergence `B_f(z, z') ≥ (μ / 2) * ‖z - z'‖^2` for all `z, z'`. -/
def IsStronglyConvex (f : EuclideanSpace ℝ n → ℝ)
    (grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ z z' : EuclideanSpace ℝ n, μ / 2 * ‖z - z'‖ ^ 2 ≤ bregman f grad z z'

/-- Definitional formula for `IsStronglyConvex`. -/
lemma isStronglyConvex_def (f : EuclideanSpace ℝ n → ℝ)
    (grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (μ : ℝ) :
    IsStronglyConvex f grad μ =
      (0 ≤ μ ∧ ∀ z z' : EuclideanSpace ℝ n, μ / 2 * ‖z - z'‖ ^ 2 ≤ bregman f grad z z') := rfl

/-- Characterization of `IsStronglyConvex`. -/
@[simp, grind =]
lemma isStronglyConvex_iff {f : EuclideanSpace ℝ n → ℝ}
    {grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {μ : ℝ} :
    IsStronglyConvex f grad μ ↔
      0 ≤ μ ∧ ∀ z z' : EuclideanSpace ℝ n, μ / 2 * ‖z - z'‖ ^ 2 ≤ bregman f grad z z' := .rfl

/-- Equivalence between `IsStronglyConvex f grad μ` (with `0 ≤ μ` and `HasGradientAt`) and
Mathlib's `StrongConvexOn Set.univ μ f`. -/
theorem isStronglyConvex_iff_strongConvexOn {f : EuclideanSpace ℝ n → ℝ}
    {grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n} (hf : ∀ z, HasGradientAt f (grad z) z)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    IsStronglyConvex f grad μ ↔ StrongConvexOn Set.univ μ f := by
  rw [isStronglyConvex_def, strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hf z)]
  simp only [Set.mem_univ, forall_const, hμ, true_and, bregman_def]
  exact ⟨fun h x y ↦ by linarith [h y x], fun h z z' ↦ by linarith [h z' z]⟩

/-- `λ`-smoothness of `f` (`0 ≤ lam`) in terms of its Bregman divergence
`B_f(z, z') ≤ (lam / 2) * ‖z - z'‖^2` for all `z, z'`. -/
def IsSmooth (f : EuclideanSpace ℝ n → ℝ)
    (grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ z z' : EuclideanSpace ℝ n, bregman f grad z z' ≤ lam / 2 * ‖z - z'‖ ^ 2

/-- Definitional formula for `IsSmooth`. -/
lemma isSmooth_def (f : EuclideanSpace ℝ n → ℝ)
    (grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (lam : ℝ) :
    IsSmooth f grad lam =
      (0 ≤ lam ∧ ∀ z z' : EuclideanSpace ℝ n, bregman f grad z z' ≤ lam / 2 * ‖z - z'‖ ^ 2) := rfl

/-- Characterization of `IsSmooth`. -/
@[simp, grind =]
lemma isSmooth_iff {f : EuclideanSpace ℝ n → ℝ}
    {grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {lam : ℝ} :
    IsSmooth f grad lam ↔
      0 ≤ lam ∧ ∀ z z' : EuclideanSpace ℝ n, bregman f grad z z' ≤ lam / 2 * ‖z - z'‖ ^ 2 := .rfl

/-- Any `f` satisfying `TauCeti.HasLipschitzGrad lam f grad` also satisfies
`IsSmooth f grad lam`. -/
theorem isSmooth_of_hasLipschitzGrad {f : EuclideanSpace ℝ n → ℝ}
    {grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {lam : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad lam f grad) : IsSmooth f grad lam := by
  refine ⟨hsmooth.nonneg, fun z z' ↦ ?_⟩
  have hle := hsmooth.apply_le_add_inner_add_div_norm_sq z' z
  rw [bregman_def]
  linarith

/-- If `f` is `0`-strongly convex with gradient `grad`, then `f` is convex on `Set.univ`. -/
theorem convexOn_of_isStronglyConvex {f : EuclideanSpace ℝ n → ℝ}
    {grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {μ : ℝ}
    (hf : ∀ z, HasGradientAt f (grad z) z) (hsc : IsStronglyConvex f grad μ) :
    ConvexOn ℝ Set.univ f := by
  rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hf z)]
  intro z' _ z _
  have h0 : 0 ≤ μ / 2 * ‖z - z'‖ ^ 2 := mul_nonneg (div_nonneg hsc.1 zero_le_two) (sq_nonneg _)
  have hle := h0.trans (hsc.2 z z')
  rw [bregman_def] at hle
  linarith

/-- Three-point Bregman identity:
`⟪grad z - grad z', z'' - z⟫ = B_f(z'', z') - B_f(z'', z) - B_f(z, z')`. -/
theorem bregman_three_point (f : EuclideanSpace ℝ n → ℝ)
    (grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (z z' z'' : EuclideanSpace ℝ n) :
    ⟪grad z - grad z', z'' - z⟫_ℝ =
      bregman f grad z'' z' - bregman f grad z'' z - bregman f grad z z' := by
  simp only [bregman_def, inner_sub_left,
    show z'' - z' = (z'' - z) + (z - z') by abel, inner_add_right]
  ring

/-- Three-point squared-norm identity:
`2 * ⟪z - z', z'' - z⟫ = ‖z'' - z'‖^2 - ‖z'' - z‖^2 - ‖z - z'‖^2`. -/
theorem two_mul_inner_eq_norm_sq_sub (z z' z'' : EuclideanSpace ℝ n) :
    2 * ⟪z - z', z'' - z⟫_ℝ = ‖z'' - z'‖ ^ 2 - ‖z'' - z‖ ^ 2 - ‖z - z'‖ ^ 2 := by
  have hsq : ‖z'' - z'‖ ^ 2 = ‖(z'' - z) + (z - z')‖ ^ 2 := by
    congr 1; abel_nf
  rw [hsq, norm_add_sq_real, real_inner_comm (z'' - z) (z - z')]
  ring

/-- Convexity of the half-squared Euclidean norm `x ↦ (1/2) * ‖x‖^2`. -/
private lemma convexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have ha2 : a = a * (a + b) := by rw [hab, mul_one]
    have hb2 : b = b * (a + b) := by rw [hab, mul_one]
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  have h3 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    nlinarith [norm_nonneg (a • x + b • y)]
  simp only [smul_eq_mul]
  linarith

/-- Weighted finite Jensen inequality on a real normed space: for a globally convex function `g`
and nonnegative weights `γ_0, ..., γ_{k-1}` with strictly positive sum `∑_{j=0}^{k-1} γ_j > 0`,
`g ((∑ γ_j)⁻¹ • ∑ γ_j • u_j) ≤ (∑ γ_j)⁻¹ * ∑ γ_j * g (u_j)`. -/
theorem convexOn_weighted_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (k : ℕ) (γ : ℕ → ℝ)
    (hγ_nonneg : ∀ j < k, 0 ≤ γ j) (hγ_pos : 0 < ∑ j ∈ Finset.range k, γ j) (u : ℕ → E) :
    g ((∑ j ∈ Finset.range k, γ j)⁻¹ • ∑ j ∈ Finset.range k, γ j • u j) ≤
      (∑ j ∈ Finset.range k, γ j)⁻¹ * ∑ j ∈ Finset.range k, γ j * g (u j) := by
  let S : ℝ := ∑ j ∈ Finset.range k, γ j
  let w : ℕ → ℝ := fun j ↦ γ j / S
  have hw_nonneg : ∀ j ∈ Finset.range k, 0 ≤ w j := fun j hj ↦
    div_nonneg (hγ_nonneg j (Finset.mem_range.mp hj)) hγ_pos.le
  have hw_sum : ∑ j ∈ Finset.range k, w j = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hγ_pos.ne'
  have hjens := hg.map_sum_le hw_nonneg hw_sum (fun j _ ↦ Set.mem_univ (u j))
  have hlhs : ∑ j ∈ Finset.range k, w j • u j = S⁻¹ • ∑ j ∈ Finset.range k, γ j • u j := by
    simp only [w, div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum]
  have hrhs : ∑ j ∈ Finset.range k, w j • g (u j) = S⁻¹ * ∑ j ∈ Finset.range k, γ j * g (u j) := by
    simp only [w, smul_eq_mul, div_eq_inv_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlhs, hrhs] at hjens
  exact hjens

end BregmanAndRegularity

/-! ### Convexity and KKT optimality (`Lemma \ref{lem: set optimal}` / `prop: kkt`) -/

section OptimalityHelpers

/-- First-order necessary optimality condition on a convex set:
if `D` is convex, `f` has gradient `grad`, and `f z⋆ ≤ f z` for all `z ∈ D` with `z⋆ ∈ D`,
then `0 ≤ ⟪grad z⋆, z - z⋆⟫` for all `z ∈ D`. -/
theorem inner_grad_sub_nonneg_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} (hD : Convex ℝ D)
    {f : E → ℝ} {grad : E → E} (hf : ∀ z, HasGradientAt f (grad z) z)
    {zStar : E} (hzStar : zStar ∈ D) (hmin : ∀ z ∈ D, f zStar ≤ f z)
    {z : E} (hz : z ∈ D) : 0 ≤ ⟪grad zStar, z - zStar⟫_ℝ := by
  have hline :
      HasDerivAt (fun t : ℝ ↦ f (zStar + t • (z - zStar))) ⟪grad zStar, z - zStar⟫_ℝ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ zStar + t • (z - zStar)) (z - zStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - zStar)).const_add zStar
    have hfd : HasFDerivAt f (innerSL ℝ (grad zStar)) (zStar + (0 : ℝ) • (z - zStar)) := by
      simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf zStar)
    simpa [Function.comp_def, innerSL_apply_apply] using
      (hfd.comp_hasDerivAt 0 hpath)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hline.hasDerivWithinAt
  have hnonneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ slope (fun s : ℝ ↦ f (zStar + s • (z - zStar))) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : zStar + t • (z - zStar) ∈ D := by
      have heq : zStar + t • (z - zStar) = (1 - t) • zStar + t • z := by module
      rw [heq]
      exact hD hzStar hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr (hmin _ hmem)) ht.1.le
  exact ge_of_tendsto hslope hnonneg

end OptimalityHelpers

/-! ### Conic optimization problem, quadratic distance, and Lagrangian -/

section ProblemDefs

/-- A conic optimization problem: minimize `f z` subject to `H z - g ∈ K` and `z ∈ D`, where
`f : ℝ^n → ℝ` has gradient `grad`, `H ∈ ℝ^{m × n}`, `g ∈ ℝ^m`, `D ⊆ ℝ^n`, and `K ⊆ ℝ^m` is a
closed convex cone. -/
structure ConicProblem (n m : Type*) [Fintype n] [Fintype m] where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  obj : EuclideanSpace ℝ n → ℝ
  /-- Gradient map `∇f : ℝ^n → ℝ^n`. -/
  grad : EuclideanSpace ℝ n → EuclideanSpace ℝ n
  /-- Linear constraint operator `H : Matrix m n ℝ`. -/
  constraintMatrix : Matrix m n ℝ
  /-- Constraint offset vector `g : EuclideanSpace ℝ m`. -/
  constraintVec : EuclideanSpace ℝ m
  /-- Closed convex feasible set `D ⊆ ℝ^n`. -/
  domain : Set (EuclideanSpace ℝ n)
  /-- Closed convex cone `K ⊆ ℝ^m`. -/
  cone : ProperCone ℝ (EuclideanSpace ℝ m)

namespace ConicProblem

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Linear map `z ↦ H *ᵥ z` (`ℝ^n → ℝ^m`) without requiring `[DecidableEq n]`. -/
noncomputable def applyMatrix (P : ConicProblem n m) (z : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ m :=
  WithLp.toLp 2 (P.constraintMatrix.mulVec z.ofLp)

/-- Definitional formula for `ConicProblem.applyMatrix`. -/
lemma applyMatrix_def (P : ConicProblem n m) (z : EuclideanSpace ℝ n) :
    P.applyMatrix z = WithLp.toLp 2 (P.constraintMatrix.mulVec z.ofLp) := rfl

/-- Coordinate evaluation of `ConicProblem.applyMatrix`. -/
@[simp]
lemma applyMatrix_apply (P : ConicProblem n m) (z : EuclideanSpace ℝ n) (i : m) :
    (P.applyMatrix z).ofLp i = P.constraintMatrix.mulVec z.ofLp i := rfl

/-- Compatibility of `ConicProblem.applyMatrix` with `Matrix.toEuclideanLin`. -/
lemma applyMatrix_eq_toEuclideanLin [DecidableEq n] (P : ConicProblem n m)
    (z : EuclideanSpace ℝ n) :
    P.applyMatrix z = P.constraintMatrix.toEuclideanLin z := by
  ext i
  simp [applyMatrix_apply]

/-- Additivity of `ConicProblem.applyMatrix`. -/
lemma applyMatrix_add (P : ConicProblem n m) (z₁ z₂ : EuclideanSpace ℝ n) :
    P.applyMatrix (z₁ + z₂) = P.applyMatrix z₁ + P.applyMatrix z₂ := by
  classical
  simp only [applyMatrix_eq_toEuclideanLin, map_add]

/-- Distributivity of `ConicProblem.applyMatrix` over subtraction. -/
lemma applyMatrix_sub (P : ConicProblem n m) (z₁ z₂ : EuclideanSpace ℝ n) :
    P.applyMatrix (z₁ - z₂) = P.applyMatrix z₁ - P.applyMatrix z₂ := by
  classical
  simp only [applyMatrix_eq_toEuclideanLin, map_sub]

/-- Scalar homogeneity of `ConicProblem.applyMatrix`. -/
lemma applyMatrix_smul (P : ConicProblem n m) (c : ℝ) (z : EuclideanSpace ℝ n) :
    P.applyMatrix (c • z) = c • P.applyMatrix z := by
  classical
  simp only [applyMatrix_eq_toEuclideanLin, map_smul]

/-- Adjoint matrix-vector map `w ↦ Hᵀ w` as an element of `EuclideanSpace ℝ n`. -/
noncomputable def applyMatrixTranspose (P : ConicProblem n m) (w : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 (P.constraintMatrix.transpose.mulVec w.ofLp)

/-- Definitional formula for `ConicProblem.applyMatrixTranspose`. -/
lemma applyMatrixTranspose_def (P : ConicProblem n m) (w : EuclideanSpace ℝ m) :
    P.applyMatrixTranspose w = WithLp.toLp 2 (P.constraintMatrix.transpose.mulVec w.ofLp) := rfl

/-- Coordinate evaluation of `ConicProblem.applyMatrixTranspose`. -/
@[simp]
lemma applyMatrixTranspose_apply (P : ConicProblem n m) (w : EuclideanSpace ℝ m) (j : n) :
    (P.applyMatrixTranspose w).ofLp j = P.constraintMatrix.transpose.mulVec w.ofLp j := rfl

/-- Adjoint inner-product identity `⟪H z, w⟫ = ⟪z, Hᵀ w⟫`. -/
lemma inner_applyMatrix_eq_inner_transpose (P : ConicProblem n m)
    (z : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    ⟪P.applyMatrix z, w⟫_ℝ = ⟪z, P.applyMatrixTranspose w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
    applyMatrix_apply, applyMatrixTranspose_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The polar cone `K° = {w | ∀ y ∈ K, ⟪y, w⟫ ≤ 0}` of `P.cone`. -/
noncomputable def polarCone (P : ConicProblem n m) : ProperCone ℝ (EuclideanSpace ℝ m) :=
  P.cone.polar

/-- Definitional formula for `ConicProblem.polarCone`. -/
lemma polarCone_def (P : ConicProblem n m) : P.polarCone = P.cone.polar := rfl

/-- Quadratic distance function `d_K(w) = min_{v ∈ K} (1/2) ‖w - v‖^2 = (1/2) ‖w - π_K[w]‖^2`. -/
noncomputable def quadDist (P : ConicProblem n m) (w : EuclideanSpace ℝ m) : ℝ :=
  (1 / 2 : ℝ) * ‖w - P.cone.proj w‖ ^ 2

/-- Definitional formula for `ConicProblem.quadDist`. -/
lemma quadDist_def (P : ConicProblem n m) (w : EuclideanSpace ℝ m) :
    P.quadDist w = (1 / 2 : ℝ) * ‖w - P.cone.proj w‖ ^ 2 := rfl

/-- `quadDist` is nonnegative everywhere. -/
theorem quadDist_nonneg (P : ConicProblem n m) (w : EuclideanSpace ℝ m) :
    0 ≤ P.quadDist w := by
  rw [quadDist_def]
  positivity

/-- `quadDist` vanishes on `P.cone` and only there. -/
@[simp, grind =]
theorem quadDist_eq_zero_iff (P : ConicProblem n m) {w : EuclideanSpace ℝ m} :
    P.quadDist w = 0 ↔ w ∈ P.cone := by
  rw [quadDist_def, mul_eq_zero]
  constructor
  · rintro (h | h)
    · norm_num at h
    · have hw : w - P.cone.proj w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      exact ProperCone.proj_eq_self_iff.mp (sub_eq_zero.mp hw).symm
  · intro hw
    right
    rw [ProperCone.proj_of_mem hw, sub_self, norm_zero, sq, mul_zero]

/-- `quadDist w` equals `(1/2) * ‖K°.proj w‖^2` by Moreau's orthogonal decomposition. -/
theorem quadDist_eq_half_norm_polar_proj_sq (P : ConicProblem n m) (w : EuclideanSpace ℝ m) :
    P.quadDist w = (1 / 2 : ℝ) * ‖P.cone.polar.proj w‖ ^ 2 := by
  rw [quadDist_def,
    show w - P.cone.proj w = P.cone.polar.proj w from
      sub_eq_of_eq_add' (P.cone.add_polar_proj_eq_self w).symm]

/-- Variational upper bound: `d_K(w) ≤ (1/2) ‖w - v‖^2` for every `v ∈ P.cone`. -/
theorem quadDist_le_half_norm_sub_sq (P : ConicProblem n m) (w : EuclideanSpace ℝ m)
    {v : EuclideanSpace ℝ m} (hv : v ∈ P.cone) :
    P.quadDist w ≤ (1 / 2 : ℝ) * ‖w - v‖ ^ 2 := by
  rw [quadDist_def]
  have hvi : ‖w - P.cone.proj w‖ ≤ ‖w - v‖ := by
    rw [P.cone.norm_sub_proj_eq_iInf w]
    have hbdd : BddBelow (Set.range fun u : ↥(P.cone : Set (EuclideanSpace ℝ m)) ↦ ‖w - u.1‖) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hbdd ⟨v, hv⟩
  have hsq : ‖w - P.cone.proj w‖ ^ 2 ≤ ‖w - v‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (w - P.cone.proj w), norm_nonneg (w - v)]) hvi
  linarith

/-- Attained infimum characterization of `quadDist`:
`d_K(w) = sInf ((fun v ↦ (1/2) * ‖w - v‖^2) '' P.cone)`. -/
theorem quadDist_eq_sInf (P : ConicProblem n m) (w : EuclideanSpace ℝ m) :
    P.quadDist w = sInf ((fun v : EuclideanSpace ℝ m ↦ (1 / 2 : ℝ) * ‖w - v‖ ^ 2) '' P.cone) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨P.cone.proj w, P.cone.proj_mem w, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact P.quadDist_le_half_norm_sub_sq w hv
  · exact csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩
      ⟨P.cone.proj w, P.cone.proj_mem w, rfl⟩

/-- `quadDist` is convex on all of `EuclideanSpace ℝ m`. -/
theorem convexOn_quadDist (P : ConicProblem n m) : ConvexOn ℝ Set.univ P.quadDist := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let u := P.cone.proj x
  let v := P.cone.proj y
  have hu : u ∈ P.cone := P.cone.proj_mem x
  have hv : v ∈ P.cone := P.cone.proj_mem y
  have huv : a • u + b • v ∈ P.cone := P.cone.convex hu hv ha hb hab
  have hle := P.quadDist_le_half_norm_sub_sq (a • x + b • y) huv
  have hdiff : a • x + b • y - (a • u + b • v) = a • (x - u) + b • (y - v) := by
    rw [smul_sub, smul_sub]
    abel
  rw [hdiff] at hle
  have hconv := convexOn_half_norm_sq.2 (Set.mem_univ (x - u)) (Set.mem_univ (y - v)) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  exact hle.trans hconv

/-- Convexity of the composite constraint violation `z ↦ d_K(H z - g)`. -/
theorem convexOn_quadDist_comp (P : ConicProblem n m) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ n ↦
      P.quadDist (P.applyMatrix z - P.constraintVec)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have haff : P.applyMatrix (a • z₁ + b • z₂) - P.constraintVec =
      a • (P.applyMatrix z₁ - P.constraintVec) +
        b • (P.applyMatrix z₂ - P.constraintVec) := by
    rw [applyMatrix_add, applyMatrix_smul, applyMatrix_smul, smul_sub, smul_sub]
    calc
      a • P.applyMatrix z₁ + b • P.applyMatrix z₂ - P.constraintVec
        = a • P.applyMatrix z₁ + b • P.applyMatrix z₂ - (a + b) • P.constraintVec := by
          rw [hab, one_smul]
      _ = (a • P.applyMatrix z₁ - a • P.constraintVec) +
            (b • P.applyMatrix z₂ - b • P.constraintVec) := by
          rw [add_smul]; abel
  dsimp only
  rw [haff]
  simpa only [smul_eq_mul] using P.convexOn_quadDist.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Saddle-point Lagrangian `L(z, w) = f(z) + ⟪H z - g, w⟫`. -/
noncomputable def lagrangian (P : ConicProblem n m) (z : EuclideanSpace ℝ n)
    (w : EuclideanSpace ℝ m) : ℝ :=
  P.obj z + ⟪P.applyMatrix z - P.constraintVec, w⟫_ℝ

/-- Definitional formula for `ConicProblem.lagrangian`. -/
lemma lagrangian_def (P : ConicProblem n m) (z : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    P.lagrangian z w = P.obj z + ⟪P.applyMatrix z - P.constraintVec, w⟫_ℝ :=
  rfl

/-- `L(z, w)` is convex in `z` whenever `f` is convex. -/
theorem convexOn_lagrangian_fst (P : ConicProblem n m) (hf : ConvexOn ℝ Set.univ P.obj)
    (w : EuclideanSpace ℝ m) : ConvexOn ℝ Set.univ (fun z ↦ P.lagrangian z w) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hobj := hf.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  simp only [lagrangian_def, smul_eq_mul] at hobj ⊢
  have hlin : ⟪P.applyMatrix (a • z₁ + b • z₂) - P.constraintVec, w⟫_ℝ =
      a * ⟪P.applyMatrix z₁ - P.constraintVec, w⟫_ℝ +
        b * ⟪P.applyMatrix z₂ - P.constraintVec, w⟫_ℝ := by
    rw [applyMatrix_add, applyMatrix_smul, applyMatrix_smul,
      show a • P.applyMatrix z₁ + b • P.applyMatrix z₂ - P.constraintVec =
          a • (P.applyMatrix z₁ - P.constraintVec) + b • (P.applyMatrix z₂ - P.constraintVec) by
        calc _ = a • P.applyMatrix z₁ + b • P.applyMatrix z₂ - (a + b) • P.constraintVec := by
                rw [hab, one_smul]
          _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hlin]
  linarith

/-- `w ↦ -L(z, w)` is affine (hence convex) on `EuclideanSpace ℝ m`. -/
theorem convexOn_neg_lagrangian_snd (P : ConicProblem n m) (z : EuclideanSpace ℝ n) :
    ConvexOn ℝ Set.univ (fun w ↦ -P.lagrangian z w) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp only [lagrangian_def, inner_add_right, real_inner_smul_right, smul_eq_mul]
  have hobj : (a + b) * P.obj z = P.obj z := by rw [hab, one_mul]
  nlinarith

/-- Optimization feasibility predicate: `z ∈ D` and `H z - g ∈ K`. -/
def IsFeasible (P : ConicProblem n m) (z : EuclideanSpace ℝ n) : Prop :=
  z ∈ P.domain ∧ P.applyMatrix z - P.constraintVec ∈ P.cone

/-- Characterization of `ConicProblem.IsFeasible`. -/
@[simp, grind =]
lemma isFeasible_iff (P : ConicProblem n m) {z : EuclideanSpace ℝ n} :
    P.IsFeasible z ↔
      z ∈ P.domain ∧ P.applyMatrix z - P.constraintVec ∈ P.cone := .rfl

/-- Conic optimality predicate: `z⋆` is feasible and `f z⋆ ≤ f z` for all feasible `z`. -/
def IsOptimal (P : ConicProblem n m) (zStar : EuclideanSpace ℝ n) : Prop :=
  P.IsFeasible zStar ∧ ∀ z, P.IsFeasible z → P.obj zStar ≤ P.obj z

/-- Characterization of `ConicProblem.IsOptimal`. -/
@[simp, grind =]
lemma isOptimal_iff (P : ConicProblem n m) {zStar : EuclideanSpace ℝ n} :
    P.IsOptimal zStar ↔ P.IsFeasible zStar ∧ ∀ z, P.IsFeasible z → P.obj zStar ≤ P.obj z := .rfl

/-- Slack-variable feasibility predicate: `H z - y = g`, `y ∈ K`, and `z ∈ D`. -/
def IsSlackFeasible (P : ConicProblem n m) (z : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) : Prop :=
  P.applyMatrix z - y = P.constraintVec ∧ y ∈ P.cone ∧ z ∈ P.domain

/-- Characterization of `ConicProblem.IsSlackFeasible`. -/
@[simp, grind =]
lemma isSlackFeasible_iff (P : ConicProblem n m) {z : EuclideanSpace ℝ n}
    {y : EuclideanSpace ℝ m} :
    P.IsSlackFeasible z y ↔
      P.applyMatrix z - y = P.constraintVec ∧ y ∈ P.cone ∧ z ∈ P.domain := .rfl

/-- Slack-variable optimality predicate: `(z⋆, y⋆)` is slack-feasible and minimizes `f z` over all
slack-feasible pairs `(z, y)`. -/
def IsSlackOptimal (P : ConicProblem n m) (zStar : EuclideanSpace ℝ n)
    (yStar : EuclideanSpace ℝ m) : Prop :=
  P.IsSlackFeasible zStar yStar ∧
    ∀ z y, P.IsSlackFeasible z y → P.obj zStar ≤ P.obj z

/-- Characterization of `ConicProblem.IsSlackOptimal`. -/
@[simp, grind =]
lemma isSlackOptimal_iff (P : ConicProblem n m) {zStar : EuclideanSpace ℝ n}
    {yStar : EuclideanSpace ℝ m} :
    P.IsSlackOptimal zStar yStar ↔
      P.IsSlackFeasible zStar yStar ∧
        ∀ z y, P.IsSlackFeasible z y → P.obj zStar ≤ P.obj z := .rfl

/-- Existence of a slack witness `y` making `(z, y)` slack-feasible is equivalent to conic
feasibility of `z`. -/
theorem exists_isSlackFeasible_iff (P : ConicProblem n m) {z : EuclideanSpace ℝ n} :
    (∃ y, P.IsSlackFeasible z y) ↔ P.IsFeasible z := by
  constructor
  · rintro ⟨y, heq, hy, hz⟩
    exact ⟨hz, by rwa [show P.applyMatrix z - P.constraintVec = y by rw [← heq]; abel]⟩
  · rintro ⟨hz, hzk⟩
    exact ⟨P.applyMatrix z - P.constraintVec, by abel, hzk, hz⟩

/-- Exact equivalence between the equality-constrained slack reformulation and conic optimality:
`z⋆` is optimal for the conic problem if and only if `(z⋆, y⋆)` is optimal for the slack problem
for some `y⋆` (specifically `y⋆ = H z⋆ - g`). -/
theorem isSlackOptimal_iff_isOptimal (P : ConicProblem n m) {zStar : EuclideanSpace ℝ n} :
    (∃ yStar, P.IsSlackOptimal zStar yStar) ↔ P.IsOptimal zStar := by
  constructor
  · rintro ⟨yStar, hfeas, hmin⟩
    refine ⟨P.exists_isSlackFeasible_iff.mp ⟨yStar, hfeas⟩, fun z hz ↦ ?_⟩
    obtain ⟨y, hy⟩ := P.exists_isSlackFeasible_iff.mpr hz
    exact hmin z y hy
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨yStar, hyStar⟩ := P.exists_isSlackFeasible_iff.mpr hfeas
    exact ⟨yStar, hyStar, fun z y hzy ↦ hmin z (P.exists_isSlackFeasible_iff.mp ⟨y, hzy⟩)⟩

/-- Saddle-point predicate for `(zStar, wStar) ∈ D × K°`:
`L(zStar, w) ≤ L(zStar, wStar) ≤ L(z, wStar)` for all `z ∈ D` and `w ∈ K°`. -/
def IsSaddlePoint (P : ConicProblem n m) (zStar : EuclideanSpace ℝ n)
    (wStar : EuclideanSpace ℝ m) : Prop :=
  zStar ∈ P.domain ∧ wStar ∈ P.polarCone ∧
    ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
      P.lagrangian zStar w ≤ P.lagrangian zStar wStar ∧
        P.lagrangian zStar wStar ≤ P.lagrangian z wStar

/-- Characterization of `ConicProblem.IsSaddlePoint`. -/
@[simp, grind =]
lemma isSaddlePoint_iff (P : ConicProblem n m) {zStar : EuclideanSpace ℝ n}
    {wStar : EuclideanSpace ℝ m} :
    P.IsSaddlePoint zStar wStar ↔
      zStar ∈ P.domain ∧ wStar ∈ P.polarCone ∧
        ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
          P.lagrangian zStar w ≤ P.lagrangian zStar wStar ∧
            P.lagrangian zStar wStar ≤ P.lagrangian z wStar := .rfl

/-- Standing regularity, convexity, and saddle-point assumptions for conic optimization. -/
def Assumptions (P : ConicProblem n m) (mu lam : ℝ)
    (zStar : EuclideanSpace ℝ n) (wStar : EuclideanSpace ℝ m) : Prop :=
  (∀ z, HasGradientAt P.obj (P.grad z) z) ∧
  Continuous P.grad ∧
  0 ≤ mu ∧ mu ≤ lam ∧
  IsStronglyConvex P.obj P.grad mu ∧
  IsSmooth P.obj P.grad lam ∧
  IsClosed P.domain ∧ Convex ℝ P.domain ∧
  P.IsSaddlePoint zStar wStar

/-- Nonnegativity of the primal-dual gap `L(zBar, wStar) - L(zStar, wBar)` evaluated against any
saddle point `(zStar, wStar) ∈ D × K°` at `(zBar, wBar) ∈ D × K°`. -/
theorem primalDualGap_nonneg_of_isSaddlePoint (P : ConicProblem n m)
    {zStar zBar : EuclideanSpace ℝ n} {wStar wBar : EuclideanSpace ℝ m}
    (hsaddle : P.IsSaddlePoint zStar wStar) (hzBar : zBar ∈ P.domain)
    (hwBar : wBar ∈ P.polarCone) :
    0 ≤ P.lagrangian zBar wStar - P.lagrangian zStar wBar := by
  have hsp := hsaddle.2.2 zBar hzBar wBar hwBar
  linarith

/-- Sufficient KKT saddle-point condition for conic optimality:
if `(zBar, wBar) ∈ D × K°` satisfies `L(zBar, w) - L(z, wBar) ≤ 0` for all `z ∈ D` and
`w ∈ K°`, then `zBar` is an optimal solution of the conic problem (`H zBar - g ∈ K` and
`f zBar ≤ f z` for every feasible `z`). -/
theorem isOptimal_of_primalDualGap_nonpos (P : ConicProblem n m)
    {zBar : EuclideanSpace ℝ n} {wBar : EuclideanSpace ℝ m}
    (hzBar : zBar ∈ P.domain) (hwBar : wBar ∈ P.polarCone)
    (hgap : ∀ z ∈ P.domain, ∀ w ∈ P.polarCone, P.lagrangian zBar w - P.lagrangian z wBar ≤ 0) :
    P.IsOptimal zBar := by
  have hsaddle : ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
      P.lagrangian zBar w ≤ P.lagrangian zBar wBar ∧ P.lagrangian zBar wBar ≤ P.lagrangian z wBar :=
    fun z hz w hw ↦
      ⟨sub_nonpos.mp (hgap zBar hzBar w hw), sub_nonpos.mp (hgap z hz wBar hwBar)⟩
  have hcomp_ineq : ∀ w ∈ P.polarCone,
      ⟪P.applyMatrix zBar - P.constraintVec, w - wBar⟫_ℝ ≤ 0 := by
    have hgrad_neg : ∀ w, HasGradientAt (fun u ↦ -P.lagrangian zBar u)
        (-(P.applyMatrix zBar - P.constraintVec)) w := by
      intro w
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      have haff : (fun u ↦ -P.lagrangian zBar u) =
          fun u ↦ -P.obj zBar + (innerSL ℝ (-(P.applyMatrix zBar - P.constraintVec))) u := by
        funext u
        simp only [lagrangian_def, innerSL_apply_apply, inner_neg_left]
        ring
      rw [haff]
      simpa using ((innerSL ℝ (-(P.applyMatrix zBar - P.constraintVec))).hasFDerivAt).const_add
        (-P.obj zBar)
    have hmin_neg : ∀ w ∈ (P.polarCone : Set (EuclideanSpace ℝ m)),
        -P.lagrangian zBar wBar ≤ -P.lagrangian zBar w :=
      fun w hw ↦ neg_le_neg (hsaddle zBar hzBar w hw).1
    intro w hw
    have hvi := inner_grad_sub_nonneg_of_isMinOn P.polarCone.convex hgrad_neg hwBar hmin_neg hw
    rw [inner_neg_left] at hvi
    linarith
  have hcomp_zero : ⟪P.applyMatrix zBar - P.constraintVec, wBar⟫_ℝ = 0 := by
    have h0 := hcomp_ineq 0 P.polarCone.zero_mem
    have h2 := hcomp_ineq ((2 : ℝ) • wBar) (P.polarCone.smul_mem hwBar zero_le_two)
    rw [zero_sub, inner_neg_right] at h0
    rw [show (2 : ℝ) • wBar - wBar = wBar by module] at h2
    linarith
  have hpol_pol : P.applyMatrix zBar - P.constraintVec ∈ P.cone.polar.polar := by
    rw [ProperCone.mem_polar_iff]
    intro w hw
    have hle := hcomp_ineq w hw
    rw [inner_sub_right, hcomp_zero, sub_zero, real_inner_comm] at hle
    exact hle
  have hfeasBar : P.applyMatrix zBar - P.constraintVec ∈ P.cone := by
    rwa [ProperCone.polar_polar] at hpol_pol
  refine ⟨⟨hzBar, hfeasBar⟩, fun z ⟨hzD, hzk⟩ ↦ ?_⟩
  have hdual_nonpos : ⟪P.applyMatrix z - P.constraintVec, wBar⟫_ℝ ≤ 0 :=
    (ProperCone.mem_polar_iff.mp hwBar) _ hzk
  have hL_le : P.lagrangian z wBar ≤ P.obj z := by
    rw [lagrangian_def]
    linarith
  have hbar_le : P.obj zBar ≤ P.lagrangian z wBar := by
    have h1 := (hsaddle z hzD wBar hwBar).2
    rw [lagrangian_def, hcomp_zero, add_zero] at h1
    exact h1
  exact hbar_le.trans hL_le

/-- Every saddle point `(zStar, wStar)` of the Lagrangian over `D × K°` yields an optimal primal
solution `zStar` of the conic problem. -/
theorem isOptimal_of_isSaddlePoint (P : ConicProblem n m)
    {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hsaddle : P.IsSaddlePoint zStar wStar) : P.IsOptimal zStar :=
  P.isOptimal_of_primalDualGap_nonpos hsaddle.1 hsaddle.2.1 fun z hz w hw ↦ by
    have hsp := hsaddle.2.2 z hz w hw
    linarith

/-- Under `IsSaddlePoint zStar wStar`, if `(zBar, wBar) ∈ D × K°` satisfies
`L(zBar, w) - L(z, wBar) ≤ 0` for all `z ∈ D` and `w ∈ K°`, then the primal-dual gap
`L(zBar, wStar) - L(zStar, wBar)` equals zero. -/
theorem primalDualGap_eq_zero_of_nonpos (P : ConicProblem n m)
    {zStar zBar : EuclideanSpace ℝ n} {wStar wBar : EuclideanSpace ℝ m}
    (hsaddle : P.IsSaddlePoint zStar wStar) (hzBar : zBar ∈ P.domain)
    (hwBar : wBar ∈ P.polarCone)
    (hgap : ∀ z ∈ P.domain, ∀ w ∈ P.polarCone, P.lagrangian zBar w - P.lagrangian z wBar ≤ 0) :
    P.lagrangian zBar wStar - P.lagrangian zStar wBar = 0 :=
  le_antisymm (hgap zStar hsaddle.1 wStar hsaddle.2.1)
    (P.primalDualGap_nonneg_of_isSaddlePoint hsaddle hzBar hwBar)

/-- Operator-norm bound in squared form: `‖P.applyMatrix z‖^2 ≤ σ * ‖z‖^2` whenever
`[DecidableEq n]` and `‖P.constraintMatrix‖^2 ≤ σ` (`L2Operator` norm). -/
theorem norm_applyMatrix_sq_le [DecidableEq n] (P : ConicProblem n m) {sigma : ℝ}
    (hsigma : ‖P.constraintMatrix‖ ^ 2 ≤ sigma) (z : EuclideanSpace ℝ n) :
    ‖P.applyMatrix z‖ ^ 2 ≤ sigma * ‖z‖ ^ 2 := by
  have hop : ‖P.applyMatrix z‖ ≤ ‖P.constraintMatrix‖ * ‖z‖ := by
    rw [applyMatrix_eq_toEuclideanLin]
    exact Matrix.l2_opNorm_mulVec P.constraintMatrix z
  have hsq : ‖P.applyMatrix z‖ ^ 2 ≤ (‖P.constraintMatrix‖ * ‖z‖) ^ 2 := by
    nlinarith [norm_nonneg (P.applyMatrix z), norm_nonneg P.constraintMatrix, norm_nonneg z]
  calc
    ‖P.applyMatrix z‖ ^ 2 ≤ ‖P.constraintMatrix‖ ^ 2 * ‖z‖ ^ 2 := by
      simpa [mul_pow] using hsq
    _ ≤ sigma * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hsigma (sq_nonneg _)

/-- Operator-norm bound via Frobenius/Hilbert-Schmidt entrywise bound (without `[DecidableEq n]`):
if `(∑ i, ∑ j, (P.constraintMatrix i j)^2) ≤ sigma` then `‖P.applyMatrix z‖^2 ≤ sigma * ‖z‖^2`. -/
theorem norm_applyMatrix_sq_le_of_sq_sum (P : ConicProblem n m) {sigma : ℝ}
    (hsigma : ∑ i : m, ∑ j : n, P.constraintMatrix i j ^ 2 ≤ sigma) (z : EuclideanSpace ℝ n) :
    ‖P.applyMatrix z‖ ^ 2 ≤ sigma * ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hrow : ∀ i : m, ‖(P.applyMatrix z).ofLp i‖ ^ 2 ≤
      (∑ j : n, P.constraintMatrix i j ^ 2) * ‖z‖ ^ 2 := by
    intro i
    simp only [Real.norm_eq_abs, sq_abs, applyMatrix_apply, Matrix.mulVec, dotProduct]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : n ↦ P.constraintMatrix i j)
      (fun j : n ↦ z.ofLp j)
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  calc
    ∑ i : m, ‖(P.applyMatrix z).ofLp i‖ ^ 2
      ≤ ∑ i : m, (∑ j : n, P.constraintMatrix i j ^ 2) * ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : m, ∑ j : n, P.constraintMatrix i j ^ 2) * ‖z‖ ^ 2 := by
        rw [← Finset.sum_mul]
    _ ≤ sigma * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hsigma (sq_nonneg _)

end ConicProblem

end ProblemDefs

end Papers.arxiv_2108_10260
