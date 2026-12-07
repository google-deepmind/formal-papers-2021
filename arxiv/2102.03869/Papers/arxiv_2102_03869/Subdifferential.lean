module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Deleu, Yoshua Bengio, "Structured
   Sparsity Inducing Adaptive Optimizers for Deep Learning", arXiv:2102.03869 (v2),
   https://arxiv.org/abs/2102.03869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2102_03869.Penalties
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fréchet Subdifferential, Descent Lemmas, and Structured Penalty Smoothness

This module establishes the variational calculus and smoothness infrastructure required for the
non-asymptotic convergence analysis of inexact ProxGen:
1. Matrix-vector action and Fréchet subdifferential calculus on `EuclideanSpace ℝ (Fin N)` on top
   of `VariationalAnalysis.innerFrechetSubdiff` (closedness, convexity, liminf characterization,
   exact singleton collapse at differentiable points, smooth perturbation rule, Fermat optimality
   condition, shifted weighted proximal subgradient inclusion, and bridge from `proxSet` to
   `TauCeti.moreauYosidaResolvent`).
2. Descent lemmas for $L$-smooth functions on convex sets, the whole space, and closed balls.
3. Positive-definite preconditioner quadratic lower and operator-norm upper bounds.
4. Local smoothness and Lipschitz-gradient bounds on closed balls away from group zeros for
   the mixed $\ell_1/\ell_2$ and group MCP structured sparsity penalties, together with the
   Pythagorean group-wise proximal approximation error bound.

## Main declarations

- **Matrix action, Fréchet subdifferential, and Moreau–Yosida bridge**: `matMulVec`,
  `frechetSubgradSet`, `frechetSubgradSet_eq_innerFrechetSubdiff`, `isClosed_frechetSubgradSet`,
  `convex_frechetSubgradSet`, `mem_frechetSubgradSet_iff_eventually`,
  `mem_frechetSubgradSet_iff_liminf`, `frechetSubgradSet_eq_singleton_of_hasGradientAt`,
  `infDist_zero_frechetSubgradSet_of_hasGradientAt`,
  `mem_frechetSubgradSet_add_iff_of_hasGradientAt`,
  `zero_mem_frechetSubgradSet_of_isMinOn`,
  `neg_subgrad_mem_frechetSubgradSet_of_isMinOn`,
  `grad_sub_mem_frechetSubgradSet_of_isMinOn`,
  `isMinOn_weightedProxObj_shift_iff`, `weightedProx_shift_spec`,
  `proxSet_eq_moreauYosidaResolvent`.
- **Descent lemmas and preconditioner bounds**: `descent_lemma_on_convex`,
  `descent_lemma_univ`, `descent_lemma_closedBall`, `scaled_quad_lower_bound`,
  `inv_precond_norm_le`.
- **Smoothness and group approximation**: `hasGradientAt_norm_of_ne_zero`,
  `hasGradientAt_mcp_norm_of_ne_zero`, `hasGradientAt_mixedL1L2`,
  `lipschitz_grad_mixedL1L2_on_closedBall`, `hasGradientAt_groupMCP`,
  `lipschitz_grad_groupMCP_on_closedBall`, `norm_sum_groupRestrict_sub_sq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.03869v2`):
- `\label{def:frechet-subdifferential}` (Appendix B): `frechetSubgradSet`,
  `frechetSubgradSet_eq_innerFrechetSubdiff`, `isClosed_frechetSubgradSet`,
  `convex_frechetSubgradSet`, `mem_frechetSubgradSet_iff_liminf`,
  `frechetSubgradSet_eq_singleton_of_hasGradientAt`,
  `mem_frechetSubgradSet_add_iff_of_hasGradientAt`.
- `\eqref{eq:proximal-operator}` (Section 3.3): `proxSet_eq_moreauYosidaResolvent`.
- `\label{hyp:prox-approximation}` (Section 5, smoothness of structured sparsity penalties on
  balls around non-zero group iterates): `hasGradientAt_mixedL1L2`,
  `lipschitz_grad_mixedL1L2_on_closedBall`, `hasGradientAt_groupMCP`,
  `lipschitz_grad_groupMCP_on_closedBall`, `norm_sum_groupRestrict_sub_sq`.
- Appendix B (`\eqref{eq:proof-prox-minimizer}`–`\eqref{eq:proof-h-smooth}` and subgradient
  inclusion for `weightedProx`): `weightedProx_shift_spec`, `descent_lemma_univ`,
  `descent_lemma_closedBall`, `scaled_quad_lower_bound`, `inv_precond_norm_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2102_03869

/-! ### Algebraic, Norm, and Gradient Helpers -/

section Helpers

/-- Sum of two gradients on a complete real inner product space. -/
lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {gf gg x : E}
    (hf : HasGradientAt f gf x) (hg : HasGradientAt g gg x) :
    HasGradientAt (fun z ↦ f z + g z) (gf + gg) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

/-- Sufficient quadratic remainder bound for `HasGradientAt` on `EuclideanSpace ℝ (Fin N)`. -/
lemma hasGradientAt_of_sq_bound {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {v xStar : EuclideanSpace ℝ (Fin N)} {C : ℝ}
    (hbound : ∀ z, |g z - g xStar - ⟪v, z - xStar⟫_ℝ| ≤ C * ‖z - xStar‖ ^ 2) :
    HasGradientAt g v xStar := by
  rw [hasGradientAt_iff_tendsto]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ |C| * ‖z - xStar‖) := by fun_prop
  refine squeeze_zero (g := fun z ↦ |C| * ‖z - xStar‖) (fun _ ↦ by positivity) (fun z ↦ ?_)
    (by simpa using hcont.tendsto xStar)
  rw [Real.norm_eq_abs]
  by_cases hzx : z = xStar
  · simp [hzx]
  · have hpos : 0 < ‖z - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    calc ‖z - xStar‖⁻¹ * |g z - g xStar - ⟪v, z - xStar⟫_ℝ|
        ≤ ‖z - xStar‖⁻¹ * (C * ‖z - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound z) (inv_nonneg.mpr hpos.le)
      _ ≤ ‖z - xStar‖⁻¹ * (|C| * ‖z - xStar‖ ^ 2) := by
          gcongr; exact le_abs_self C
      _ = |C| * ‖z - xStar‖ := by field_simp [hpos.ne']

/-- Local quadratic remainder bound on a neighborhood implies `HasGradientAt`. -/
lemma hasGradientAt_of_eventually_sq_bound {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {v xStar : EuclideanSpace ℝ (Fin N)} {C : ℝ}
    (hbound : ∀ᶠ z in 𝓝 xStar, |g z - g xStar - ⟪v, z - xStar⟫_ℝ| ≤ C * ‖z - xStar‖ ^ 2) :
    HasGradientAt g v xStar := by
  rw [hasGradientAt_iff_tendsto]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ |C| * ‖z - xStar‖) := by fun_prop
  refine squeeze_zero' (g := fun z ↦ |C| * ‖z - xStar‖)
    (Eventually.of_forall fun _ ↦ by positivity) ?_ (by simpa using hcont.tendsto xStar)
  filter_upwards [hbound] with z hz
  rw [Real.norm_eq_abs]
  by_cases hzx : z = xStar
  · simp [hzx]
  · have hpos : 0 < ‖z - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    calc ‖z - xStar‖⁻¹ * |g z - g xStar - ⟪v, z - xStar⟫_ℝ|
        ≤ ‖z - xStar‖⁻¹ * (C * ‖z - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hpos.le)
      _ ≤ ‖z - xStar‖⁻¹ * (|C| * ‖z - xStar‖ ^ 2) := by
          gcongr; exact le_abs_self C
      _ = |C| * ‖z - xStar‖ := by field_simp [hpos.ne']

/-- Cauchy-Schwarz square bound `‖u + v‖^2 ≤ 2 (‖u‖^2 + ‖v‖^2)`. -/
lemma norm_add_two_sq_le {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Cauchy-Schwarz square bound `‖u + v + w‖^2 ≤ 3 (‖u‖^2 + ‖v‖^2 + ‖w‖^2)`. -/
lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    linarith [norm_add_le (u + v) w, norm_add_le u v]
  have hsq : ‖u + v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖)]

/-- Cauchy-Schwarz square bound `‖u₁ + u₂ + u₃ + u₄‖^2 ≤ 4 (‖u₁‖^2 + ‖u₂‖^2 + ‖u₃‖^2 + ‖u₄‖^2)`. -/
lemma norm_add_four_sq_le {E : Type*} [SeminormedAddCommGroup E] (u₁ u₂ u₃ u₄ : E) :
    ‖u₁ + u₂ + u₃ + u₄‖ ^ 2 ≤ 4 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2) := by
  have h1 : ‖u₁ + u₂ + u₃ + u₄‖ ^ 2 ≤ 2 * (‖u₁ + u₂‖ ^ 2 + ‖u₃ + u₄‖ ^ 2) := by
    simpa [add_assoc] using norm_add_two_sq_le (u₁ + u₂) (u₃ + u₄)
  have h2 := norm_add_two_sq_le u₁ u₂
  have h3 := norm_add_two_sq_le u₃ u₄
  linarith

/-- Young's inequality for inner products: `⟪u, v⟫ ≤ (1 / (2c)) ‖u‖^2 + (c / 2) ‖v‖^2`. -/
lemma real_inner_le_young {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (u v : E) :
    ⟪u, v⟫_ℝ ≤ (1 / (2 * c)) * ‖u‖ ^ 2 + (c / 2) * ‖v‖ ^ 2 := by
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hmul : 0 ≤ c * (‖u‖ / c - ‖v‖) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hid : (1 / (2 * c)) * ‖u‖ ^ 2 - ‖u‖ * ‖v‖ + (c / 2) * ‖v‖ ^ 2 =
      (1 / 2 : ℝ) * (c * (‖u‖ / c - ‖v‖) ^ 2) := by
    field_simp [hc.ne']; ring
  linarith

/-- Symmetric absolute-value Young's inequality for inner products. -/
lemma abs_real_inner_le_young {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (u v : E) :
    |⟪u, v⟫_ℝ| ≤ (1 / (2 * c)) * ‖u‖ ^ 2 + (c / 2) * ‖v‖ ^ 2 := by
  rw [abs_le]
  refine ⟨?_, real_inner_le_young hc u v⟩
  have h := real_inner_le_young hc (-u) v
  simpa [inner_neg_left, norm_neg] using neg_le_neg h

/-- Geometric partial sum bound `∑_{t < T} r^t ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, r ^ t ≤ 1 / (1 - r) := by
  have htele : ∑ t ∈ Finset.range T, (r ^ t - r ^ (t + 1)) = 1 - r ^ T := by
    simpa using Finset.sum_range_sub' (fun t ↦ r ^ t) T
  have hfactor : ∑ t ∈ Finset.range T, (r ^ t - r ^ (t + 1)) =
      (1 - r) * ∑ t ∈ Finset.range T, r ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrT : 0 ≤ r ^ T := pow_nonneg hr0 T
  rw [le_div_iff₀ h1r, mul_comm]
  linarith

private lemma continuous_finset_sum' {X α : Type*} [TopologicalSpace X] (t : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ t, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ t, f a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    convert (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) using 1
    ext x; simp [Finset.sum_insert ha]

end Helpers

/-! ### Matrix Action and Fréchet Subdifferential on `EuclideanSpace ℝ (Fin N)` -/

section Subdifferential

/-- Matrix-vector multiplication on `EuclideanSpace ℝ (Fin N)`. -/
def matMulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)

/-- Definitional unfolding of `matMulVec`. -/
lemma matMulVec_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    matMulVec A v = WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) := rfl

/-- Coordinate evaluation of `matMulVec`. -/
@[simp, grind =] lemma matMulVec_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    matMulVec A v i = (A *ᵥ WithLp.ofLp v) i := rfl

private lemma ofLp_matMulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    WithLp.ofLp (matMulVec A v) = A *ᵥ WithLp.ofLp v := rfl

/-- `matMulVec A` maps zero to zero. -/
@[simp, grind =] lemma matMulVec_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    matMulVec A 0 = 0 := by
  ext i; simp

/-- `matMulVec A` distributes over addition. -/
lemma matMulVec_add {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u v : EuclideanSpace ℝ (Fin N)) :
    matMulVec A (u + v) = matMulVec A u + matMulVec A v := by
  ext i; simp [Matrix.mulVec_add]

/-- `matMulVec A` distributes over subtraction. -/
lemma matMulVec_sub {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u v : EuclideanSpace ℝ (Fin N)) :
    matMulVec A (u - v) = matMulVec A u - matMulVec A v := by
  ext i; simp [Matrix.mulVec_sub]

/-- `matMulVec A` commutes with scalar multiplication. -/
lemma matMulVec_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    matMulVec A (c • v) = c • matMulVec A v := by
  ext i; simp [Matrix.mulVec_smul]

/-- Matrix multiplication corresponds to composition of `matMulVec`. -/
lemma matMulVec_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    matMulVec (A * B) v = matMulVec A (matMulVec B v) := by
  ext i; simp [matMulVec_def, Matrix.mulVec_mulVec]

/-- Identity matrix acts as the identity under `matMulVec`. -/
@[simp, grind =] lemma matMulVec_one {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    matMulVec 1 v = v := by
  ext i; simp

/-- Adjoint identity `⟪A u, v⟫ = ⟪u, Aᵀ v⟫` on `EuclideanSpace ℝ (Fin N)`. -/
lemma inner_matMulVec_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪matMulVec A u, v⟫_ℝ = ⟪u, matMulVec Aᵀ v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, ofLp_matMulVec, ofLp_matMulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Symmetry identity `⟪A u, v⟫ = ⟪u, A v⟫` when `A` is symmetric. -/
lemma inner_matMulVec_symm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪matMulVec A u, v⟫_ℝ = ⟪u, matMulVec A v⟫_ℝ := by
  rw [inner_matMulVec_left, hA.eq]

/-- The Fréchet subdifferential of `F : EuclideanSpace ℝ (Fin N) → ℝ` at `x`, defined on top of
the canonical Hilbert Riesz primal Fréchet subdifferential
`VariationalAnalysis.innerFrechetSubdiff`. -/
noncomputable def frechetSubgradSet {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (F z : EReal)) x

/-- `frechetSubgradSet` coincides with the canonical Hilbert Riesz primal Fréchet subdifferential
`VariationalAnalysis.innerFrechetSubdiff` of `z ↦ (F z : EReal)`. -/
theorem frechetSubgradSet_eq_innerFrechetSubdiff {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    frechetSubgradSet F x =
      VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (F z : EReal)) x := rfl

/-- Definitional unfolding of `frechetSubgradSet`. -/
lemma frechetSubgradSet_def {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    frechetSubgradSet F x =
      {v | innerSL ℝ v ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (F z : EReal)) x} :=
  VariationalAnalysis.innerFrechetSubdiff_def (fun z ↦ (F z : EReal)) x

/-- Membership characterization for `frechetSubgradSet`. -/
@[simp, grind =] lemma mem_frechetSubgradSet_iff {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {x v : EuclideanSpace ℝ (Fin N)} :
    v ∈ frechetSubgradSet F x ↔
      innerSL ℝ v ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (F z : EReal)) x :=
  VariationalAnalysis.mem_innerFrechetSubdiff_iff

/-- At every point `x`, `frechetSubgradSet F x` is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_frechetSubgradSet {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsClosed (frechetSubgradSet F x) :=
  VariationalAnalysis.isClosed_innerFrechetSubdiff (fun z ↦ (F z : EReal)) x

/-- At every point `x`, `frechetSubgradSet F x` is convex. -/
theorem convex_frechetSubgradSet {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    Convex ℝ (frechetSubgradSet F x) :=
  VariationalAnalysis.convex_innerFrechetSubdiff (fun z ↦ (F z : EReal)) x

/-- Filter-eventuality characterization of `frechetSubgradSet` for real-valued functions. -/
theorem mem_frechetSubgradSet_iff_eventually {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {x v : EuclideanSpace ℝ (Fin N)} :
    v ∈ frechetSubgradSet F x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, F x + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ ≤ F y := by
  rw [mem_frechetSubgradSet_iff, VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  rfl

/-- Liminf characterization of `frechetSubgradSet` matching the variational definition. -/
theorem mem_frechetSubgradSet_iff_liminf {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {x v : EuclideanSpace ℝ (Fin N)} :
    v ∈ frechetSubgradSet F x ↔
      0 ≤ Filter.liminf
        (fun y ↦ (((F y - F x - ⟪v, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)) (𝓝[≠] x) := by
  rw [mem_frechetSubgradSet_iff_eventually, Filter.liminf_eq]
  set q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (F y - F x - ⟪v, y - x⟫_ℝ) / ‖y - x‖
  set S : Set EReal := {a : EReal | ∀ᶠ y in 𝓝[≠] x, a ≤ (q y : EReal)}
  constructor
  · intro hv
    have hε_le : ∀ ε > (0 : ℝ), ((-ε : ℝ) : EReal) ≤ sSup S := by
      intro ε hε
      refine le_sSup ?_
      change ∀ᶠ y in 𝓝[≠] x, ((-ε : ℝ) : EReal) ≤ (q y : EReal)
      have hne : ∀ᶠ y in 𝓝[≠] x, y ≠ x := eventually_nhdsWithin_of_forall fun _ hy ↦ hy
      have hev := eventually_nhdsWithin_of_eventually_nhds (s := {y | y ≠ x}) (hv ε hε)
      filter_upwards [hne, hev] with y hyx hy
      rw [EReal.coe_le_coe_iff]
      have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      rw [le_div_iff₀ hpos]
      linarith
    generalize hL : sSup S = L
    induction L with
    | bot =>
      have h1 := hε_le 1 zero_lt_one
      rw [hL] at h1
      exact False.elim (EReal.coe_ne_bot (-1 : ℝ) (le_bot_iff.mp h1))
    | top => exact le_top
    | coe r =>
      change ((0 : ℝ) : EReal) ≤ (r : EReal)
      rw [EReal.coe_le_coe_iff]
      by_contra! hr
      have h1 := hε_le (-r / 2) (by linarith)
      rw [hL, EReal.coe_le_coe_iff] at h1
      linarith
  · intro hlim ε hε
    have hlt : ((-ε : ℝ) : EReal) < sSup S :=
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hlim
    obtain ⟨a, haS, hεa⟩ := lt_sSup_iff.mp hlt
    have hev : ∀ᶠ y in 𝓝[≠] x, ((-ε : ℝ) : EReal) ≤ (q y : EReal) :=
      haS.mono fun _ hy ↦ hεa.le.trans hy
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with y hy
    by_cases hyx : y = x
    · subst hyx; simp
    · have h1 : -ε ≤ q y := EReal.coe_le_coe_iff.mp (hy hyx)
      have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      rw [le_div_iff₀ hpos] at h1
      linarith

/-- At a point where `F` has gradient `g`, `frechetSubgradSet F x` reduces to `{g}`. -/
theorem frechetSubgradSet_eq_singleton_of_hasGradientAt {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {g x : EuclideanSpace ℝ (Fin N)}
    (hg : HasGradientAt F g x) :
    frechetSubgradSet F x = {g} := by
  ext v
  rw [Set.mem_singleton_iff, mem_frechetSubgradSet_iff_eventually]
  constructor
  · intro hv
    have hle_zero : ∀ w : EuclideanSpace ℝ (Fin N), ⟪v - g, w⟫_ℝ ≤ 0 := by
      intro w
      by_cases hw : w = 0
      · simp [hw]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have hε : 0 < δ / (2 * ‖w‖) := div_pos hδ (by positivity)
        have h1 := hv (δ / (2 * ‖w‖)) hε
        have h2 := hg.hasFDerivAt.isLittleO.bound hε
        obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
        let t : ℝ := r / (2 * ‖w‖)
        have ht_pos : 0 < t := div_pos hr (by positivity)
        have htw_norm : ‖(x + t • w) - x‖ = t * ‖w‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have htw_lt : dist (x + t • w) x < r := by
          rw [dist_eq_norm, htw_norm]
          calc t * ‖w‖ = r / 2 := by dsimp [t]; field_simp [hw_pos.ne']
            _ < r := half_lt_self hr
        obtain ⟨hy1, hy2⟩ := hball htw_lt
        have hy2' : F (x + t • w) - F x - ⟪g, (x + t • w) - x⟫_ℝ ≤
            (δ / (2 * ‖w‖)) * ‖(x + t • w) - x‖ := by
          have h := (Real.le_norm_self (F (x + t • w) - F x -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) g) ((x + t • w) - x))).trans hy2
          rwa [InnerProductSpace.toDual_apply_apply] at h
        have hsub : ⟪v - g, (x + t • w) - x⟫_ℝ ≤ 2 * (δ / (2 * ‖w‖)) * ‖(x + t • w) - x‖ := by
          rw [inner_sub_left]; linarith
        rw [htw_norm, add_sub_cancel_left, inner_smul_right] at hsub
        have hcancel : t * ⟪v - g, w⟫_ℝ ≤ t * δ := by
          calc t * ⟪v - g, w⟫_ℝ ≤ 2 * (δ / (2 * ‖w‖)) * (t * ‖w‖) := hsub
            _ = t * δ := by field_simp [hw_pos.ne']
        exact (le_of_mul_le_mul_left hcancel ht_pos).trans (by linarith)
    have hnorm : ‖v - g‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hle_zero (v - g)
    have hzero : ‖v - g‖ = 0 := by nlinarith [sq_nonneg ‖v - g‖, norm_nonneg (v - g)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero.le)
  · rintro rfl ε hε
    filter_upwards [hg.hasFDerivAt.isLittleO.bound hε] with y hy
    have h1 : -(F y - F x - ⟪v, y - x⟫_ℝ) ≤
        ‖F y - F x - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) v) (y - x)‖ := by
      rw [InnerProductSpace.toDual_apply_apply]
      exact neg_le_abs _
    linarith

/-- At a point where `F` has gradient `g`, the distance from `0` to `frechetSubgradSet F x`
equals `‖g‖`. -/
theorem infDist_zero_frechetSubgradSet_of_hasGradientAt {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {g x : EuclideanSpace ℝ (Fin N)}
    (hg : HasGradientAt F g x) :
    Metric.infDist 0 (frechetSubgradSet F x) = ‖g‖ := by
  rw [frechetSubgradSet_eq_singleton_of_hasGradientAt hg, Metric.infDist_singleton, dist_zero_left]

/-- Exact smooth perturbation rule for `frechetSubgradSet`. -/
theorem mem_frechetSubgradSet_add_iff_of_hasGradientAt {N : ℕ}
    {f h : EuclideanSpace ℝ (Fin N) → ℝ} {g x v : EuclideanSpace ℝ (Fin N)}
    (hf : HasGradientAt f g x) :
    v ∈ frechetSubgradSet (fun z ↦ f z + h z) x ↔ v - g ∈ frechetSubgradSet h x := by
  have hfun : (fun z ↦ (((f z + h z : ℝ) : EReal))) = (fun z ↦ (h z : EReal) + (f z : EReal)) := by
    ext z; rw [EReal.coe_add, add_comm]
  have hf' : HasFDerivAt f (innerSL ℝ g) x := by
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) g = innerSL ℝ g := by
      ext y; rfl
    rw [← hdual]; exact hf.hasFDerivAt
  rw [mem_frechetSubgradSet_iff, mem_frechetSubgradSet_iff, hfun,
    VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hf', map_sub]

/-- Fermat rule: at any global minimizer `x`, `0 ∈ frechetSubgradSet F x`. -/
theorem zero_mem_frechetSubgradSet_of_isMinOn {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hmin : IsMinOn F Set.univ x) :
    0 ∈ frechetSubgradSet F x := by
  rw [mem_frechetSubgradSet_iff_eventually]
  refine fun ε hε ↦ Eventually.of_forall fun y ↦ ?_
  have hy : F x ≤ F y := hmin (Set.mem_univ y)
  simp only [inner_zero_left, add_zero]
  linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

private lemma smul_mem_frechetSubgradSet_of_pos {N : ℕ} {h : EuclideanSpace ℝ (Fin N) → ℝ}
    {x v : EuclideanSpace ℝ (Fin N)} {c : ℝ} (hc : 0 < c) (hv : v ∈ frechetSubgradSet h x) :
    c • v ∈ frechetSubgradSet (fun z ↦ c * h z) x := by
  rw [mem_frechetSubgradSet_iff_eventually] at hv ⊢
  intro ε hε
  filter_upwards [hv (ε / c) (div_pos hε hc)] with y hy
  have hmul := mul_le_mul_of_nonneg_left hy hc.le
  simp only [inner_smul_left, RCLike.conj_to_real] at hmul ⊢
  have hcancel : c * (ε / c) = ε := mul_div_cancel₀ ε hc.ne'
  rw [mul_sub, mul_add, ← mul_assoc, hcancel] at hmul
  linarith

private lemma hasGradientAt_quad_linear {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (α : ℝ) (x m xStar : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ⟪z - x, matMulVec A (z - x)⟫_ℝ + α * ⟪m, z⟫_ℝ)
      (matMulVec A (xStar - x) + α • m) xStar := by
  let L_A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := matMulVec A
      map_add' := matMulVec_add A
      map_smul' := fun c v ↦ by simpa using matMulVec_smul A c v
      cont := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        simp only [Matrix.mulVec, dotProduct]
        refine continuous_finset_sum' Finset.univ fun j _ ↦ continuous_const.mul ?_
        exact PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j }
  refine hasGradientAt_of_sq_bound (C := (1 / 2) * ‖L_A‖) fun z ↦ ?_
  have hid : ((1 / 2 : ℝ) * ⟪z - x, matMulVec A (z - x)⟫_ℝ + α * ⟪m, z⟫_ℝ) -
      ((1 / 2 : ℝ) * ⟪xStar - x, matMulVec A (xStar - x)⟫_ℝ + α * ⟪m, xStar⟫_ℝ) -
      ⟪matMulVec A (xStar - x) + α • m, z - xStar⟫_ℝ =
      (1 / 2 : ℝ) * ⟪z - xStar, matMulVec A (z - xStar)⟫_ℝ := by
    have hzx : z - x = (xStar - x) + (z - xStar) := by abel
    have h1 : ⟪xStar - x, matMulVec A (z - xStar)⟫_ℝ =
        ⟪matMulVec A (xStar - x), z - xStar⟫_ℝ := by
      rw [← inner_matMulVec_symm hA, real_inner_comm]
    have h2 : ⟪z - xStar, matMulVec A (xStar - x)⟫_ℝ =
        ⟪matMulVec A (xStar - x), z - xStar⟫_ℝ := real_inner_comm _ _
    simp only [hzx, matMulVec_add, inner_add_left, inner_add_right, h1, h2,
      inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcs : |⟪z - xStar, matMulVec A (z - xStar)⟫_ℝ| ≤ ‖z - xStar‖ * ‖L_A (z - xStar)‖ :=
    abs_real_inner_le_norm _ _
  have hop : ‖L_A (z - xStar)‖ ≤ ‖L_A‖ * ‖z - xStar‖ := L_A.le_opNorm (z - xStar)
  have hmul : ‖z - xStar‖ * ‖L_A (z - xStar)‖ ≤ ‖L_A‖ * ‖z - xStar‖ ^ 2 := by
    calc ‖z - xStar‖ * ‖L_A (z - xStar)‖
        ≤ ‖z - xStar‖ * (‖L_A‖ * ‖z - xStar‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = ‖L_A‖ * ‖z - xStar‖ ^ 2 := by ring
  nlinarith

/-- First-order Fréchet subdifferential inclusion at a minimizer of the weighted proximal
subproblem. -/
theorem neg_subgrad_mem_frechetSubgradSet_of_isMinOn {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) {α : ℝ} (hα : 0 < α) {h : EuclideanSpace ℝ (Fin N) → ℝ}
    {x m xStar : EuclideanSpace ℝ (Fin N)}
    (hmin : IsMinOn
      (fun z ↦ (1 / 2 : ℝ) * ⟪z - x, matMulVec A (z - x)⟫_ℝ + α * ⟪m, z⟫_ℝ + α * h z)
      Set.univ xStar) :
    -((1 / α) • matMulVec A (xStar - x) + m) ∈ frechetSubgradSet h xStar := by
  have h0 : 0 ∈ frechetSubgradSet
      (fun z ↦ ((1 / 2 : ℝ) * ⟪z - x, matMulVec A (z - x)⟫_ℝ + α * ⟪m, z⟫_ℝ) + α * h z)
      xStar :=
    zero_mem_frechetSubgradSet_of_isMinOn hmin
  have hgrad := hasGradientAt_quad_linear hA α x m xStar
  have hsub := (mem_frechetSubgradSet_add_iff_of_hasGradientAt hgrad).mp h0
  rw [zero_sub] at hsub
  have hscaled := smul_mem_frechetSubgradSet_of_pos (inv_pos.mpr hα) hsub
  have hfun : (fun z ↦ α⁻¹ * (α * h z)) = h := by
    ext z; rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  rw [hfun] at hscaled
  have hvec : α⁻¹ • -(matMulVec A (xStar - x) + α • m) =
      -((1 / α) • matMulVec A (xStar - x) + m) := by
    rw [smul_neg, smul_add, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, one_div]
  rwa [hvec] at hscaled

/-- Composite Fréchet subdifferential inclusion at a weighted proximal minimizer. -/
theorem grad_sub_mem_frechetSubgradSet_of_isMinOn {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) {α : ℝ} (hα : 0 < α) {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf x m xStar : EuclideanSpace ℝ (Fin N)} (hf : HasGradientAt f gf xStar)
    (hmin : IsMinOn
      (fun z ↦ (1 / 2 : ℝ) * ⟪z - x, matMulVec A (z - x)⟫_ℝ + α * ⟪m, z⟫_ℝ + α * h z)
      Set.univ xStar) :
    gf - m - (1 / α) • matMulVec A (xStar - x) ∈ frechetSubgradSet (fun z ↦ f z + h z) xStar := by
  rw [mem_frechetSubgradSet_add_iff_of_hasGradientAt hf]
  have hvec : (gf - m - (1 / α) • matMulVec A (xStar - x)) - gf =
      -((1 / α) • matMulVec A (xStar - x) + m) := by abel
  rw [hvec]
  exact neg_subgrad_mem_frechetSubgradSet_of_isMinOn hA hα hmin

private lemma weightedProxObj_shift_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (α : ℝ) (h : EuclideanSpace ℝ (Fin N) → ℝ) (x m z : EuclideanSpace ℝ (Fin N)) :
    weightedProxObj A α h (x - α • matMulVec A⁻¹ m) z =
      ((1 / 2 : ℝ) * ⟪z - x, matMulVec A (z - x)⟫_ℝ + α * ⟪m, z⟫_ℝ + α * h z) +
        ((1 / 2 : ℝ) * α ^ 2 * ⟪matMulVec A⁻¹ m, m⟫_ℝ - α * ⟪m, x⟫_ℝ) := by
  rw [weightedProxObj_def]
  have hsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.1
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAAinv : matMulVec A (matMulVec A⁻¹ m) = m := by
    rw [← matMulVec_mul, Matrix.mul_nonsing_inv A hdet, matMulVec_one]
  have hdiff : z - (x - α • matMulVec A⁻¹ m) = (z - x) + α • matMulVec A⁻¹ m := by abel
  have hmat : WithLp.toLp 2 (A *ᵥ WithLp.ofLp ((z - x) + α • matMulVec A⁻¹ m)) =
      matMulVec A (z - x) + α • m := by
    change matMulVec A ((z - x) + α • matMulVec A⁻¹ m) = _
    rw [matMulVec_add, matMulVec_smul, hAAinv]
  have h1 : ⟪matMulVec A⁻¹ m, matMulVec A (z - x)⟫_ℝ = ⟪m, z - x⟫_ℝ := by
    rw [← inner_matMulVec_symm hsym, hAAinv]
  have h2 : ⟪z - x, m⟫_ℝ = ⟪m, z - x⟫_ℝ := real_inner_comm _ _
  simp only [hdiff, hmat, inner_add_left, inner_add_right, inner_smul_right,
    inner_smul_left, RCLike.conj_to_real, h1, h2, inner_sub_right]
  ring

/-- Equivalence between `IsMinOn (weightedProxObj A α h (x - α A⁻¹ m))` and the shifted linear
plus quadratic proximal objective. -/
theorem isMinOn_weightedProxObj_shift_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (α : ℝ) (h : EuclideanSpace ℝ (Fin N) → ℝ)
    (x m xStar : EuclideanSpace ℝ (Fin N)) :
    IsMinOn (weightedProxObj A α h (x - α • matMulVec A⁻¹ m)) Set.univ xStar ↔
      IsMinOn (fun z ↦ (1 / 2 : ℝ) * ⟪z - x, matMulVec A (z - x)⟫_ℝ + α * ⟪m, z⟫_ℝ + α * h z)
        Set.univ xStar := by
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left]
  refine ⟨fun hmin z ↦ ?_, fun hmin z ↦ ?_⟩
  · have hle := hmin z
    rw [weightedProxObj_shift_eq hA α h x m xStar, weightedProxObj_shift_eq hA α h x m z] at hle
    linarith
  · have hle := hmin z
    rw [weightedProxObj_shift_eq hA α h x m xStar, weightedProxObj_shift_eq hA α h x m z]
    linarith

/-- Objective decrease and subdifferential inclusion satisfied by the exact weighted proximal
update `xStar = weightedProx A α h (x - α A⁻¹ m)`. -/
theorem weightedProx_shift_spec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    {α : ℝ} (hα : 0 < α) {f h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_cont : Continuous h)
    (hh_bdd : BddBelow (Set.range h)) {gf x m xStar : EuclideanSpace ℝ (Fin N)}
    (hf : HasGradientAt f gf xStar)
    (hxStar : xStar = weightedProx A α h (x - α • matMulVec A⁻¹ m)) :
    (⟪m, xStar - x⟫_ℝ + h xStar +
        (1 / (2 * α)) * ⟪xStar - x, matMulVec A (xStar - x)⟫_ℝ ≤ h x) ∧
      (gf - m - (1 / α) • matMulVec A (xStar - x) ∈
        frechetSubgradSet (fun z ↦ f z + h z) xStar) := by
  have hne := nonempty_weightedProxSet_of_posDef hA hα hh_cont hh_bdd (x - α • matMulVec A⁻¹ m)
  have hmem := weightedProx_mem_of_nonempty hne
  rw [← hxStar, mem_weightedProxSet_iff, isMinOn_weightedProxObj_shift_iff hA α h x m xStar]
    at hmem
  have hsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.1
  refine ⟨?_, grad_sub_mem_frechetSubgradSet_of_isMinOn hsym hα hf hmem⟩
  have hle : (1 / 2 : ℝ) * ⟪xStar - x, matMulVec A (xStar - x)⟫_ℝ + α * ⟪m, xStar⟫_ℝ + α * h xStar ≤
      (1 / 2 : ℝ) * ⟪x - x, matMulVec A (x - x)⟫_ℝ + α * ⟪m, x⟫_ℝ + α * h x :=
    hmem (Set.mem_univ x)
  simp only [sub_self, inner_zero_left, mul_zero, zero_add] at hle
  have hmul : α * (⟪m, xStar - x⟫_ℝ + h xStar +
      (1 / (2 * α)) * ⟪xStar - x, matMulVec A (xStar - x)⟫_ℝ) ≤ α * h x := by
    rw [inner_sub_right]
    have hcancel : α * ((1 / (2 * α)) * ⟪xStar - x, matMulVec A (xStar - x)⟫_ℝ) =
        (1 / 2 : ℝ) * ⟪xStar - x, matMulVec A (xStar - x)⟫_ℝ := by
      field_simp [hα.ne']
    nlinarith
  exact le_of_mul_le_mul_left hmul hα

/-- For any positive step size `0 < τ`, the unweighted proximal argmin set `proxSet (τ : ℝ) h x`
coincides with the canonical Moreau–Yosida resolvent `TauCeti.moreauYosidaResolvent` of the
`EReal` coercion of `h`. -/
theorem proxSet_eq_moreauYosidaResolvent {ι : Type*} [Fintype ι] {τ : NNReal} (hτ : 0 < τ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    proxSet (τ : ℝ) h x = TauCeti.moreauYosidaResolvent (fun z ↦ (h z : EReal)) τ x := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hscale : ∀ w : EuclideanSpace ℝ ι,
      proxObj (τ : ℝ) h x w = (τ : ℝ) * (h w + dist x w ^ 2 / (2 * (τ : ℝ))) := fun w ↦ by
    rw [proxObj_def, dist_eq_norm, norm_sub_rev]
    field_simp [hτ_pos.ne']
    ring
  ext z
  rw [mem_proxSet_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff,
    isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff, hscale z, hscale y, mul_le_mul_iff_right₀ hτ_pos]

end Subdifferential

/-! ### Descent Lemma for $L$-Smooth Functions -/

section DescentLemma

/-- Quadratic upper bound (descent lemma) for a function with $L$-Lipschitz gradient on a
convex set `S` contained in a domain `U`. -/
theorem descent_lemma_on_convex {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {S U : Set (EuclideanSpace ℝ (Fin N))} {L : ℝ}
    (hS : Convex ℝ S) (hSU : S ⊆ U)
    (hφ : ∀ u ∈ U, HasGradientAt φ (gφ u) u)
    (hL : ∀ u ∈ S, ∀ v ∈ S, ‖gφ u - gφ v‖ ≤ L * ‖u - v‖)
    {u v : EuclideanSpace ℝ (Fin N)} (hu : u ∈ S) (hv : v ∈ S) :
    φ v ≤ φ u + ⟪gφ u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ u + t • (v - u)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    have hcomb : γ t = (1 - t) • u + t • v := by
      dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hS hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v - u) t := fun t ↦ by
    convert (hasDerivAt_const t u).add ((hasDerivAt_id t).smul_const (v - u)) using 1
    · ext s; simp [γ]
    · simp
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (φ ∘ γ) ⟪gφ (γ t), v - u⟫_ℝ t := by
    intro t ht
    have h1 := ((hφ (γ t) (hSU (hγ_mem t ht))).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
    simpa [InnerProductSpace.toDual_apply_apply] using h1
  let B : ℝ → ℝ := fun t ↦ φ u + t * ⟪gφ u, v - u⟫_ℝ + (L / 2) * t ^ 2 * ‖v - u‖ ^ 2
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (⟪gφ u, v - u⟫_ℝ + L * t * ‖v - u‖ ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun _ : ℝ ↦ φ u) 0 t := hasDerivAt_const t (φ u)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gφ u, v - u⟫_ℝ) ⟪gφ u, v - u⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gφ u, v - u⟫_ℝ
    have h3 : HasDerivAt (fun s : ℝ ↦ ((L / 2) * ‖v - u‖ ^ 2) * s ^ 2)
        (((L / 2) * ‖v - u‖ ^ 2) * (2 * t)) t := by
      convert ((hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖v - u‖ ^ 2)) using 1; ring
    have h3' : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖v - u‖ ^ 2)
        (L * t * ‖v - u‖ ^ 2) t := by
      convert h3 using 1
      · ext s; ring
      · ring
    convert (h1.add h2).add h3' using 1
    simp
  have hle_1 := image_le_of_deriv_right_le_deriv_boundary
    (f := φ ∘ γ) (f' := fun t ↦ ⟪gφ (γ t), v - u⟫_ℝ)
    (B := B) (B' := fun t ↦ ⟪gφ u, v - u⟫_ℝ + L * t * ‖v - u‖ ^ 2)
    (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [B, γ])
    (fun t _ ↦ (hB_deriv t).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_deriv t).hasDerivWithinAt)
    (fun t ht ↦ by
      have hlip := hL (γ t) (hγ_mem t (Ico_subset_Icc_self ht)) u hu
      have hγu : γ t - u = t • (v - u) := by dsimp [γ]; abel
      rw [hγu, norm_smul, Real.norm_of_nonneg ht.1] at hlip
      have hinner : ⟪gφ (γ t), v - u⟫_ℝ - ⟪gφ u, v - u⟫_ℝ ≤ ‖gφ (γ t) - gφ u‖ * ‖v - u‖ := by
        rw [← inner_sub_left]; exact real_inner_le_norm _ _
      have hmul : ‖gφ (γ t) - gφ u‖ * ‖v - u‖ ≤ L * t * ‖v - u‖ ^ 2 := by
        calc ‖gφ (γ t) - gφ u‖ * ‖v - u‖
            ≤ (L * (t * ‖v - u‖)) * ‖v - u‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
          _ = L * t * ‖v - u‖ ^ 2 := by ring
      linarith)
    (right_mem_Icc.mpr zero_le_one)
  have hγ1 : γ 1 = v := by dsimp [γ]; rw [one_smul, add_sub_cancel]
  simpa [B, hγ1] using hle_1

/-- Global descent lemma for an $L$-smooth function on `EuclideanSpace ℝ (Fin N)`. -/
theorem descent_lemma_univ {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L : ℝ}
    (hφ : ∀ u, HasGradientAt φ (gφ u) u) (hL : ∀ u v, ‖gφ u - gφ v‖ ≤ L * ‖u - v‖)
    (u v : EuclideanSpace ℝ (Fin N)) :
    φ v ≤ φ u + ⟪gφ u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2 :=
  descent_lemma_on_convex convex_univ (Set.Subset.rfl)
    (fun u _ ↦ hφ u) (fun u _ v _ ↦ hL u v) (Set.mem_univ u) (Set.mem_univ v)

/-- Local descent lemma on a closed ball `Metric.closedBall xStar ε` contained in a smoothness
neighborhood `U`. -/
theorem descent_lemma_closedBall {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} {ε L : ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hSU : Metric.closedBall xStar ε ⊆ U)
    (hφ : ∀ u ∈ U, HasGradientAt φ (gφ u) u)
    (hL : ∀ u ∈ Metric.closedBall xStar ε, ∀ v ∈ Metric.closedBall xStar ε,
      ‖gφ u - gφ v‖ ≤ L * ‖u - v‖)
    {u v : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ Metric.closedBall xStar ε) (hv : v ∈ Metric.closedBall xStar ε) :
    φ v ≤ φ u + ⟪gφ u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2 :=
  descent_lemma_on_convex (convex_closedBall xStar ε) hSU hφ hL hu hv

end DescentLemma

/-! ### Positive-Definite Preconditioner Bounds -/

section PreconditionerBounds

/-- Scaled quadratic lower bound `(δ / (2 * α₀)) * ‖v‖^2 ≤ (1 / (2 * α)) * ⟪v, A v⟫` when
`0 < α ≤ α₀` and `A ⪰ δ I`. -/
theorem scaled_quad_lower_bound {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {δ α α₀ : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hα_le : α ≤ α₀)
    (hA : ∀ v : EuclideanSpace ℝ (Fin N), δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec A v⟫_ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    (δ / (2 * α₀)) * ‖v‖ ^ 2 ≤ (1 / (2 * α)) * ⟪v, matMulVec A v⟫_ℝ := by
  have h1 : (δ / (2 * α₀)) * ‖v‖ ^ 2 ≤ (δ / (2 * α)) * ‖v‖ ^ 2 := by
    have hdiv : δ / (2 * α₀) ≤ δ / (2 * α) :=
      div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  have h2 : (δ / (2 * α)) * ‖v‖ ^ 2 ≤ (1 / (2 * α)) * ⟪v, matMulVec A v⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left (hA v) (by positivity : (0 : ℝ) ≤ 1 / (2 * α))
    calc (δ / (2 * α)) * ‖v‖ ^ 2 = (1 / (2 * α)) * (δ * ‖v‖ ^ 2) := by ring
      _ ≤ (1 / (2 * α)) * ⟪v, matMulVec A v⟫_ℝ := hmul
  exact h1.trans h2

/-- Operator norm bound `‖(1 / α) • A v‖ ≤ (1 / γ) * ‖v‖` implied by `α A⁻¹ ⪰ γ I`. -/
theorem inv_precond_norm_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hγ_bound : ∀ w : EuclideanSpace ℝ (Fin N), γ * ‖w‖ ^ 2 ≤ ⟪w, matMulVec (α • A⁻¹) w⟫_ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖(1 / α) • matMulVec A v‖ ≤ (1 / γ) * ‖v‖ := by
  let B : Matrix (Fin N) (Fin N) ℝ := (1 / α) • A
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hinvB : (α • A⁻¹) * B = 1 := by
    dsimp [B]
    rw [smul_mul_smul_comm, mul_one_div_cancel hα.ne', one_smul,
      Matrix.nonsing_inv_mul A hdet]
  let w : EuclideanSpace ℝ (Fin N) := matMulVec B v
  have hw_eq : w = (1 / α) • matMulVec A v := by
    ext i
    simp [w, B, matMulVec_apply, Matrix.smul_mulVec, one_div]
  have hAinv_w : matMulVec (α • A⁻¹) w = v := by
    dsimp [w]
    rw [← matMulVec_mul, hinvB, matMulVec_one]
  have hquad : γ * ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
    calc γ * ‖w‖ ^ 2 ≤ ⟪w, matMulVec (α • A⁻¹) w⟫_ℝ := hγ_bound w
      _ = ⟪w, v⟫_ℝ := by rw [hAinv_w]
      _ ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
  rw [← hw_eq]
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have h1 : γ * ‖w‖ ≤ ‖v‖ := by
      have hmul : ‖w‖ * (γ * ‖w‖) ≤ ‖w‖ * ‖v‖ := by
        linarith [show ‖w‖ * (γ * ‖w‖) = γ * ‖w‖ ^ 2 by ring]
      exact le_of_mul_le_mul_left hmul hw_pos
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hγ]
    exact h1

end PreconditionerBounds

/-! ### Smoothness of Structured Sparsity Penalties Away from Group Zeros -/

section StructuredSmoothness

private lemma norm_sub_linear_bound_of_near {N : ℕ} {z₀ z : EuclideanSpace ℝ (Fin N)}
    (hz₀ : z₀ ≠ 0) (hnear : ‖z - z₀‖ < ‖z₀‖ / 2) :
    0 ≤ ‖z‖ - ‖z₀‖ - ⟪(1 / ‖z₀‖) • z₀, z - z₀⟫_ℝ ∧
      ‖z‖ - ‖z₀‖ - ⟪(1 / ‖z₀‖) • z₀, z - z₀⟫_ℝ ≤ (1 / ‖z₀‖) * ‖z - z₀‖ ^ 2 := by
  set r₀ := ‖z₀‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hz₀
  set u := z - z₀
  have hz_eq : z = z₀ + u := by dsimp [u]; abel
  set L := r₀ + ⟪z₀, u⟫_ℝ / r₀
  have hcs_abs : |⟪z₀, u⟫_ℝ| ≤ r₀ * ‖u‖ := abs_real_inner_le_norm z₀ u
  have hL_pos : r₀ / 2 < L := by
    have h1 : -⟪z₀, u⟫_ℝ ≤ r₀ * ‖u‖ := (neg_le_abs _).trans hcs_abs
    have h2 : r₀ * ‖u‖ < r₀ * (r₀ / 2) := mul_lt_mul_of_pos_left hnear hr₀
    have hdiv : -⟪z₀, u⟫_ℝ / r₀ < r₀ / 2 := by
      rw [div_lt_div_iff₀ hr₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    dsimp [L]
    linarith [show -(⟪z₀, u⟫_ℝ / r₀) = -⟪z₀, u⟫_ℝ / r₀ by ring]
  have hz_low : r₀ / 2 < ‖z‖ := by
    have htri : ‖z₀‖ ≤ ‖z‖ + ‖u‖ := by
      calc ‖z₀‖ = ‖z - (z - z₀)‖ := by congr 1; abel
        _ ≤ ‖z‖ + ‖u‖ := norm_sub_le z u
    linarith
  have hsum_pos : r₀ < ‖z‖ + L := by linarith
  have hsq_diff : ‖z‖ ^ 2 - L ^ 2 = ‖u‖ ^ 2 - (⟪z₀, u⟫_ℝ / r₀) ^ 2 := by
    rw [hz_eq, norm_add_sq_real]
    dsimp [L]
    field_simp [hr₀.ne']
    ring
  have hcs_sq : (⟪z₀, u⟫_ℝ / r₀) ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 : |⟪z₀, u⟫_ℝ / r₀| ≤ ‖u‖ := by
      rw [abs_div, abs_of_pos hr₀, div_le_iff₀ hr₀]
      linarith
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  have hlin_eq : ‖z‖ - r₀ - ⟪(1 / r₀) • z₀, u⟫_ℝ = ‖z‖ - L := by
    rw [inner_smul_left, RCLike.conj_to_real]
    dsimp [L]; ring
  rw [hlin_eq]
  have hprod : (‖z‖ - L) * (‖z‖ + L) = ‖u‖ ^ 2 - (⟪z₀, u⟫_ℝ / r₀) ^ 2 := by
    linarith [hsq_diff]
  have hge0 : 0 ≤ ‖z‖ - L := by
    have hnonneg : 0 ≤ (‖z‖ - L) * (‖z‖ + L) := by linarith
    exact nonneg_of_mul_nonneg_left hnonneg (hr₀.trans hsum_pos)
  refine ⟨hge0, ?_⟩
  have hle_prod : (‖z‖ - L) * r₀ ≤ ‖u‖ ^ 2 := by
    calc (‖z‖ - L) * r₀ ≤ (‖z‖ - L) * (‖z‖ + L) := mul_le_mul_of_nonneg_left hsum_pos.le hge0
      _ = ‖u‖ ^ 2 - (⟪z₀, u⟫_ℝ / r₀) ^ 2 := hprod
      _ ≤ ‖u‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  rw [one_div_mul_eq_div, le_div_iff₀ hr₀]
  exact hle_prod

/-- The Euclidean norm `z ↦ ‖z‖` has gradient `(1 / ‖z₀‖) • z₀` at any `z₀ ≠ 0`. -/
theorem hasGradientAt_norm_of_ne_zero {N : ℕ} {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : z₀ ≠ 0) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖) ((1 / ‖z₀‖) • z₀) z₀ := by
  refine hasGradientAt_of_eventually_sq_bound (C := 1 / ‖z₀‖) ?_
  have hr₀ : 0 < ‖z₀‖ / 2 := div_pos (norm_pos_iff.mpr hz₀) (by norm_num)
  filter_upwards [Metric.ball_mem_nhds z₀ hr₀] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  obtain ⟨h1, h2⟩ := norm_sub_linear_bound_of_near hz₀ hz
  rw [abs_of_nonneg h1]
  exact h2

/-- Unit-radial gradient map `z ↦ (1 / ‖z‖) • z` is `(2 / ρ)`-Lipschitz on `{w | ρ ≤ ‖w‖}` for
`0 < ρ`. -/
lemma lipschitz_unit_radial_of_norm_ge {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {u v : EuclideanSpace ℝ (Fin N)} (hu : ρ ≤ ‖u‖) (hv : ρ ≤ ‖v‖) :
    ‖(1 / ‖u‖) • u - (1 / ‖v‖) • v‖ ≤ (2 / ρ) * ‖u - v‖ := by
  have hu_pos : 0 < ‖u‖ := hρ.trans_le hu
  have hv_pos : 0 < ‖v‖ := hρ.trans_le hv
  have hsplit : (1 / ‖u‖) • u - (1 / ‖v‖) • v =
      (1 / ‖u‖) • (u - v) + (1 / ‖u‖ - 1 / ‖v‖) • v := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖(1 / ‖u‖) • (u - v)‖ = (1 / ‖u‖) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(1 / ‖u‖ - 1 / ‖v‖) • v‖ = |‖v‖ - ‖u‖| / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : 1 / ‖u‖ - 1 / ‖v‖ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hu_pos hv_pos)]
    field_simp [hu_pos.ne', hv_pos.ne']
  have habs_le : |‖v‖ - ‖u‖| / ‖u‖ ≤ (1 / ‖u‖) * ‖u - v‖ := by
    rw [one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hu_pos.le
    rw [norm_sub_rev u v]
    exact abs_norm_sub_norm_le v u
  have hinv_le : 1 / ‖u‖ ≤ 1 / ρ := one_div_le_one_div_of_le hρ hu
  calc ‖(1 / ‖u‖) • u - (1 / ‖v‖) • v‖
      ≤ ‖(1 / ‖u‖) • (u - v)‖ + ‖(1 / ‖u‖ - 1 / ‖v‖) • v‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = (1 / ‖u‖) * ‖u - v‖ + |‖v‖ - ‖u‖| / ‖u‖ := by rw [h1, h2]
    _ ≤ (1 / ‖u‖) * ‖u - v‖ + (1 / ‖u‖) * ‖u - v‖ := add_le_add_right habs_le _
    _ = 2 * (1 / ‖u‖) * ‖u - v‖ := by ring
    _ ≤ 2 * (1 / ρ) * ‖u - v‖ := by gcongr
    _ = (2 / ρ) * ‖u - v‖ := by ring

private lemma mcp_scalar_quad_remainder {beta lam r₀ r : ℝ} (hbeta : 0 < beta)
    (hr₀ : 0 < r₀) (hr : 0 ≤ r) :
    |mcp beta lam r - mcp beta lam r₀ - max 0 (lam - r₀ / beta) * (r - r₀)| ≤
      (1 / (2 * beta)) * (r - r₀) ^ 2 := by
  have habs_r : |r| = r := abs_of_nonneg hr
  have habs_r₀ : |r₀| = r₀ := abs_of_nonneg hr₀.le
  by_cases h₀ : r₀ ≤ beta * lam
  · have hd₀ : max 0 (lam - r₀ / beta) = lam - r₀ / beta :=
      max_eq_right (sub_nonneg.mpr ((div_le_iff₀ hbeta).mpr (by simpa [mul_comm] using h₀)))
    rw [hd₀, mcp_of_abs_le (x := r₀) (by rwa [habs_r₀]), habs_r₀]
    by_cases h₁ : r ≤ beta * lam
    · rw [mcp_of_abs_le (x := r) (by rwa [habs_r]), habs_r]
      have hid : (lam * r - r ^ 2 / (2 * beta)) - (lam * r₀ - r₀ ^ 2 / (2 * beta)) -
          (lam - r₀ / beta) * (r - r₀) = -(r - r₀) ^ 2 / (2 * beta) := by
        field_simp [hbeta.ne']; ring
      rw [hid, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
      ring_nf; exact le_rfl
    · push Not at h₁
      rw [mcp_of_lt_abs (x := r) (by rwa [habs_r])]
      set a := beta * lam - r₀
      set b := r - beta * lam
      have ha : 0 ≤ a := sub_nonneg.mpr h₀
      have hb : 0 < b := sub_pos.mpr h₁
      have hid : beta * lam ^ 2 / 2 - (lam * r₀ - r₀ ^ 2 / (2 * beta)) -
          (lam - r₀ / beta) * (r - r₀) = -(a ^ 2 + 2 * a * b) / (2 * beta) := by
        dsimp [a, b]; field_simp [hbeta.ne']; ring
      rw [hid, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      have hsq : a ^ 2 + 2 * a * b ≤ (r - r₀) ^ 2 := by
        have hab : r - r₀ = a + b := by dsimp [a, b]; ring
        rw [hab]; nlinarith [sq_nonneg b]
      have hdiv : (a ^ 2 + 2 * a * b) / (2 * beta) ≤ (r - r₀) ^ 2 / (2 * beta) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      linarith [show (1 / (2 * beta)) * (r - r₀) ^ 2 = (r - r₀) ^ 2 / (2 * beta) by ring]
  · push Not at h₀
    have hd₀ : max 0 (lam - r₀ / beta) = 0 :=
      max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hbeta).mpr (by simpa [mul_comm] using h₀.le)))
    rw [hd₀, zero_mul, sub_zero, mcp_of_lt_abs (x := r₀) (by rwa [habs_r₀])]
    by_cases h₁ : r ≤ beta * lam
    · rw [mcp_of_abs_le (x := r) (by rwa [habs_r]), habs_r]
      have hid : (lam * r - r ^ 2 / (2 * beta)) - beta * lam ^ 2 / 2 =
          -(beta * lam - r) ^ 2 / (2 * beta) := by
        field_simp [hbeta.ne']; ring
      rw [hid, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
      have hsq : (beta * lam - r) ^ 2 ≤ (r - r₀) ^ 2 := by
        have hlt : beta * lam - r < r₀ - r := sub_lt_sub_right h₀ r
        have h1 := pow_le_pow_left₀ (sub_nonneg.mpr h₁) hlt.le 2
        linarith [show (r₀ - r) ^ 2 = (r - r₀) ^ 2 by ring]
      have hdiv : (beta * lam - r) ^ 2 / (2 * beta) ≤ (r - r₀) ^ 2 / (2 * beta) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      linarith [show (1 / (2 * beta)) * (r - r₀) ^ 2 = (r - r₀) ^ 2 / (2 * beta) by ring]
    · push Not at h₁
      rw [mcp_of_lt_abs (x := r) (by rwa [habs_r]), sub_self, abs_zero]
      positivity

/-- Composite `z ↦ mcp beta lam ‖z‖` is differentiable at every `z₀ ≠ 0` when `0 < β` and
`0 ≤ λ`, with gradient `max 0 (λ - ‖z₀‖ / β) • ((1 / ‖z₀‖) • z₀)`. -/
theorem hasGradientAt_mcp_norm_of_ne_zero {N : ℕ} {beta lam : ℝ} (hbeta : 0 < beta)
    (hlam : 0 ≤ lam) {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : z₀ ≠ 0) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦ mcp beta lam ‖z‖)
      (max 0 (lam - ‖z₀‖ / beta) • ((1 / ‖z₀‖) • z₀)) z₀ := by
  refine hasGradientAt_of_eventually_sq_bound (C := lam / ‖z₀‖ + 1 / (2 * beta)) ?_
  have hr₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  filter_upwards [Metric.ball_mem_nhds z₀ (div_pos hr₀_pos (by norm_num : (0 : ℝ) < 2))] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  obtain ⟨hlin1, hlin2⟩ := norm_sub_linear_bound_of_near hz₀ hz
  have hsc := mcp_scalar_quad_remainder (lam := lam) hbeta hr₀_pos (norm_nonneg z)
  set d₀ := max 0 (lam - ‖z₀‖ / beta)
  have hd₀_nonneg : 0 ≤ d₀ := le_max_left 0 _
  have hd₀_le : d₀ ≤ lam := max_le hlam (sub_le_self lam (by positivity))
  have hinner : ⟪d₀ • ((1 / ‖z₀‖) • z₀), z - z₀⟫_ℝ = d₀ * ⟪(1 / ‖z₀‖) • z₀, z - z₀⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real]
  have hsplit : mcp beta lam ‖z‖ - mcp beta lam ‖z₀‖ - ⟪d₀ • ((1 / ‖z₀‖) • z₀), z - z₀⟫_ℝ =
      (mcp beta lam ‖z‖ - mcp beta lam ‖z₀‖ - d₀ * (‖z‖ - ‖z₀‖)) +
        d₀ * (‖z‖ - ‖z₀‖ - ⟪(1 / ‖z₀‖) • z₀, z - z₀⟫_ℝ) := by
    rw [hinner]; ring
  have hnorm_diff : (‖z‖ - ‖z₀‖) ^ 2 ≤ ‖z - z₀‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le z z₀) 2
    rwa [sq_abs] at h1
  calc |mcp beta lam ‖z‖ - mcp beta lam ‖z₀‖ - ⟪d₀ • ((1 / ‖z₀‖) • z₀), z - z₀⟫_ℝ|
      ≤ |mcp beta lam ‖z‖ - mcp beta lam ‖z₀‖ - d₀ * (‖z‖ - ‖z₀‖)| +
          |d₀ * (‖z‖ - ‖z₀‖ - ⟪(1 / ‖z₀‖) • z₀, z - z₀⟫_ℝ)| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ (1 / (2 * beta)) * (‖z‖ - ‖z₀‖) ^ 2 +
          d₀ * (‖z‖ - ‖z₀‖ - ⟪(1 / ‖z₀‖) • z₀, z - z₀⟫_ℝ) := by
        rw [abs_mul, abs_of_nonneg hd₀_nonneg, abs_of_nonneg hlin1]
        exact add_le_add_left hsc _
    _ ≤ (1 / (2 * beta)) * ‖z - z₀‖ ^ 2 + lam * ((1 / ‖z₀‖) * ‖z - z₀‖ ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hnorm_diff (by positivity)) ?_
        exact (mul_le_mul_of_nonneg_left hlin2 hd₀_nonneg).trans
          (mul_le_mul_of_nonneg_right hd₀_le (by positivity))
    _ = (lam / ‖z₀‖ + 1 / (2 * beta)) * ‖z - z₀‖ ^ 2 := by ring

/-- Gradient map of `z ↦ mcp beta lam ‖z‖` is `(2 * λ / ρ + 1 / β)`-Lipschitz on `{w | ρ ≤ ‖w‖}`
for `0 < β`, `0 ≤ λ`, and `0 < ρ`. -/
lemma lipschitz_mcp_norm_grad_of_norm_ge {N : ℕ} {beta lam ρ : ℝ} (hbeta : 0 < beta)
    (hlam : 0 ≤ lam) (hρ : 0 < ρ) {u v : EuclideanSpace ℝ (Fin N)}
    (hu : ρ ≤ ‖u‖) (hv : ρ ≤ ‖v‖) :
    ‖max 0 (lam - ‖u‖ / beta) • ((1 / ‖u‖) • u) -
        max 0 (lam - ‖v‖ / beta) • ((1 / ‖v‖) • v)‖ ≤
      (2 * lam / ρ + 1 / beta) * ‖u - v‖ := by
  set du := max 0 (lam - ‖u‖ / beta)
  set dv := max 0 (lam - ‖v‖ / beta)
  set eu := (1 / ‖u‖) • u
  set ev := (1 / ‖v‖) • v
  have hv_pos : 0 < ‖v‖ := hρ.trans_le hv
  have hev_norm : ‖ev‖ = 1 := by
    dsimp [ev]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hv_pos.ne']
  have hdu_nonneg : 0 ≤ du := le_max_left 0 _
  have hdu_le : du ≤ lam := max_le hlam (sub_le_self lam (by positivity))
  have hd_lip : |du - dv| ≤ (1 / beta) * ‖u - v‖ := by
    have h1 : |du - dv| ≤ |(lam - ‖u‖ / beta) - (lam - ‖v‖ / beta)| := by
      dsimp [du, dv]
      rw [max_comm 0 (lam - ‖u‖ / beta), max_comm 0 (lam - ‖v‖ / beta)]
      exact abs_max_sub_max_le_abs _ _ 0
    have h2 : (lam - ‖u‖ / beta) - (lam - ‖v‖ / beta) = (‖v‖ - ‖u‖) / beta := by ring
    rw [h2, abs_div, abs_of_pos hbeta] at h1
    calc |du - dv| ≤ |‖v‖ - ‖u‖| / beta := h1
      _ ≤ ‖v - u‖ / beta := div_le_div_of_nonneg_right (abs_norm_sub_norm_le v u) hbeta.le
      _ = (1 / beta) * ‖u - v‖ := by rw [norm_sub_rev v u, one_div_mul_eq_div]
  have he_lip := lipschitz_unit_radial_of_norm_ge hρ hu hv
  have hsplit : du • eu - dv • ev = du • (eu - ev) + (du - dv) • ev := by
    rw [smul_sub, sub_smul]; abel
  calc ‖du • eu - dv • ev‖
      ≤ ‖du • (eu - ev)‖ + ‖(du - dv) • ev‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = du * ‖eu - ev‖ + |du - dv| * ‖ev‖ := by
        rw [norm_smul, Real.norm_of_nonneg hdu_nonneg, norm_smul, Real.norm_eq_abs]
    _ ≤ lam * ((2 / ρ) * ‖u - v‖) + ((1 / beta) * ‖u - v‖) * 1 := by
        rw [hev_norm]
        exact add_le_add (mul_le_mul hdu_le he_lip (norm_nonneg _) hlam)
          (mul_le_mul_of_nonneg_right hd_lip zero_le_one)
    _ = (2 * lam / ρ + 1 / beta) * ‖u - v‖ := by ring

private noncomputable def groupRestrictLinearMap {N : ℕ} (g : Finset (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := groupRestrict g
      map_add' := groupRestrict_add g
      map_smul' := fun c u ↦ by simpa using groupRestrict_smul g c u }

private lemma norm_groupRestrict_le {N : ℕ} (g : Finset (Fin N)) (u : EuclideanSpace ℝ (Fin N)) :
    ‖groupRestrict g u‖ ≤ ‖u‖ := by
  have hsq : ‖groupRestrict g u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_groupRestrict_sq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma hasGradientAt_comp_groupRestrict {N : ℕ} (g : Finset (Fin N))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {v z₀ : EuclideanSpace ℝ (Fin N)}
    (hφ : HasGradientAt φ v (groupRestrict g z₀)) :
    HasGradientAt (fun z ↦ φ (groupRestrict g z)) (groupRestrict g v) z₀ := by
  let L_g := groupRestrictLinearMap g
  have hcomp := hφ.hasFDerivAt.comp z₀ L_g.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext u
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  dsimp [L_g, groupRestrictLinearMap]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, groupRestrict_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ g <;> simp [hi]

private lemma hasGradientAt_const_mul {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf x : EuclideanSpace ℝ (Fin N)} (c : ℝ) (hf : HasGradientAt f gf x) :
    HasGradientAt (fun z ↦ c * f z) (c • gf) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  convert hf.const_smul c using 1
  simp

private lemma hasGradientAt_finset_sum {N : ℕ} {α : Type*} (s : Finset α)
    {F : α → EuclideanSpace ℝ (Fin N) → ℝ}
    {gF : α → EuclideanSpace ℝ (Fin N)} {z₀ : EuclideanSpace ℝ (Fin N)}
    (hF : ∀ a ∈ s, HasGradientAt (F a) (gF a) z₀) :
    HasGradientAt (fun z ↦ ∑ a ∈ s, F a z) (∑ a ∈ s, gF a) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const z₀ (0 : ℝ)
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    convert hasGradientAt_add h1 h2 using 1
    · ext z; simp [Finset.sum_insert ha]
    · simp [Finset.sum_insert ha]

/-- Gradient of `mixedL1L2 G lam` at any point `z₀` where every group `g ∈ G` has nonzero
restriction `groupRestrict g z₀ ≠ 0`. -/
theorem hasGradientAt_mixedL1L2 {N : ℕ} (G : Finset (Finset (Fin N))) (lam : Finset (Fin N) → ℝ)
    {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : ∀ g ∈ G, groupRestrict g z₀ ≠ 0) :
    HasGradientAt (mixedL1L2 G lam)
      (∑ g ∈ G, (lam g / ‖groupRestrict g z₀‖) • groupRestrict g z₀) z₀ := by
  have heq : mixedL1L2 G lam = fun z ↦ ∑ g ∈ G, lam g * ‖groupRestrict g z‖ := rfl
  rw [heq]
  refine hasGradientAt_finset_sum G fun g hg ↦ ?_
  have h1 := hasGradientAt_const_mul (lam g)
    (hasGradientAt_comp_groupRestrict g (hasGradientAt_norm_of_ne_zero (hz₀ g hg)))
  convert h1 using 1
  ext i
  by_cases hi : i ∈ g <;> simp [groupRestrict_apply, hi, div_eq_mul_inv, mul_left_comm, mul_comm]

/-- Lipschitz bound for the gradient of `mixedL1L2 G lam` on a closed ball
`Metric.closedBall xStar r` on which every group norm is bounded below by `ρ > 0`. -/
theorem lipschitz_grad_mixedL1L2_on_closedBall {N : ℕ} (G : Finset (Finset (Fin N)))
    {lam : Finset (Fin N) → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g)
    {xStar : EuclideanSpace ℝ (Fin N)} {r ρ : ℝ} (hρ : 0 < ρ)
    (hnorm_ge : ∀ g ∈ G, ∀ w ∈ Metric.closedBall xStar r, ρ ≤ ‖groupRestrict g w‖)
    {u v : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ Metric.closedBall xStar r) (hv : v ∈ Metric.closedBall xStar r) :
    ‖(∑ g ∈ G, (lam g / ‖groupRestrict g u‖) • groupRestrict g u) -
        (∑ g ∈ G, (lam g / ‖groupRestrict g v‖) • groupRestrict g v)‖ ≤
      ((2 / ρ) * ∑ g ∈ G, lam g) * ‖u - v‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le G _).trans ?_
  calc ∑ g ∈ G, ‖(lam g / ‖groupRestrict g u‖) • groupRestrict g u -
          (lam g / ‖groupRestrict g v‖) • groupRestrict g v‖
      ≤ ∑ g ∈ G, lam g * ((2 / ρ) * ‖u - v‖) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hvec : (lam g / ‖groupRestrict g u‖) • groupRestrict g u -
            (lam g / ‖groupRestrict g v‖) • groupRestrict g v =
            lam g • ((1 / ‖groupRestrict g u‖) • groupRestrict g u -
              (1 / ‖groupRestrict g v‖) • groupRestrict g v) := by
          ext i; by_cases hi : i ∈ g <;> simp [groupRestrict_apply, hi, div_eq_mul_inv]; ring
        rw [hvec, norm_smul, Real.norm_of_nonneg (hlam g hg)]
        have hsub : ‖groupRestrict g u - groupRestrict g v‖ ≤ ‖u - v‖ := by
          rw [← groupRestrict_sub g u v]; exact norm_groupRestrict_le g (u - v)
        have hlip := (lipschitz_unit_radial_of_norm_ge hρ
          (hnorm_ge g hg u hu) (hnorm_ge g hg v hv)).trans
          (mul_le_mul_of_nonneg_left hsub (by positivity))
        exact mul_le_mul_of_nonneg_left hlip (hlam g hg)
    _ = ((2 / ρ) * ∑ g ∈ G, lam g) * ‖u - v‖ := by rw [← Finset.sum_mul]; ring

/-- Gradient of `groupMCP G beta lam` at any point `z₀` where every group `g ∈ G` has nonzero
restriction `groupRestrict g z₀ ≠ 0`. -/
theorem hasGradientAt_groupMCP {N : ℕ} (G : Finset (Finset (Fin N))) {beta : ℝ}
    (hbeta : 0 < beta) {lam : Finset (Fin N) → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g)
    {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : ∀ g ∈ G, groupRestrict g z₀ ≠ 0) :
    HasGradientAt (groupMCP G beta lam)
      (∑ g ∈ G, max 0 (lam g - ‖groupRestrict g z₀‖ / beta) •
        ((1 / ‖groupRestrict g z₀‖) • groupRestrict g z₀)) z₀ := by
  have heq : groupMCP G beta lam = fun z ↦ ∑ g ∈ G, mcp beta (lam g) ‖groupRestrict g z‖ := rfl
  rw [heq]
  refine hasGradientAt_finset_sum G fun g hg ↦ ?_
  have h1 := hasGradientAt_comp_groupRestrict g
    (hasGradientAt_mcp_norm_of_ne_zero hbeta (hlam g hg) (hz₀ g hg))
  convert h1 using 1
  ext i
  by_cases hi : i ∈ g <;> simp [groupRestrict_apply, hi]

/-- Lipschitz bound for the gradient of `groupMCP G beta lam` on a closed ball
`Metric.closedBall xStar r` on which every group norm is bounded below by `ρ > 0`. -/
theorem lipschitz_grad_groupMCP_on_closedBall {N : ℕ} (G : Finset (Finset (Fin N))) {beta : ℝ}
    (hbeta : 0 < beta) {lam : Finset (Fin N) → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g)
    {xStar : EuclideanSpace ℝ (Fin N)} {r ρ : ℝ} (hρ : 0 < ρ)
    (hnorm_ge : ∀ g ∈ G, ∀ w ∈ Metric.closedBall xStar r, ρ ≤ ‖groupRestrict g w‖)
    {u v : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ Metric.closedBall xStar r) (hv : v ∈ Metric.closedBall xStar r) :
    ‖(∑ g ∈ G, max 0 (lam g - ‖groupRestrict g u‖ / beta) •
          ((1 / ‖groupRestrict g u‖) • groupRestrict g u)) -
        (∑ g ∈ G, max 0 (lam g - ‖groupRestrict g v‖ / beta) •
          ((1 / ‖groupRestrict g v‖) • groupRestrict g v))‖ ≤
      (∑ g ∈ G, (2 * lam g / ρ + 1 / beta)) * ‖u - v‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le G _).trans ?_
  calc ∑ g ∈ G, ‖max 0 (lam g - ‖groupRestrict g u‖ / beta) •
          ((1 / ‖groupRestrict g u‖) • groupRestrict g u) -
          max 0 (lam g - ‖groupRestrict g v‖ / beta) •
          ((1 / ‖groupRestrict g v‖) • groupRestrict g v)‖
      ≤ ∑ g ∈ G, (2 * lam g / ρ + 1 / beta) * ‖u - v‖ := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hlip := lipschitz_mcp_norm_grad_of_norm_ge hbeta (hlam g hg) hρ
          (hnorm_ge g hg u hu) (hnorm_ge g hg v hv)
        have hsub : ‖groupRestrict g u - groupRestrict g v‖ ≤ ‖u - v‖ := by
          rw [← groupRestrict_sub g u v]; exact norm_groupRestrict_le g (u - v)
        have hcoeff : 0 ≤ 2 * lam g / ρ + 1 / beta := by
          have := hlam g hg; positivity
        exact hlip.trans (mul_le_mul_of_nonneg_left hsub hcoeff)
    _ = (∑ g ∈ G, (2 * lam g / ρ + 1 / beta)) * ‖u - v‖ := by rw [← Finset.sum_mul]

/-- Pythagorean squared-norm identity
`‖∑_{g ∈ G} z₁ g - ∑_{g ∈ G} z₂ g‖^2 = ∑_{g ∈ G} ‖z₁ g - z₂ g‖^2` for vectors supported on
pairwise disjoint groups `G`. -/
theorem norm_sum_groupRestrict_sub_sq {N : ℕ} (G : Finset (Finset (Fin N)))
    (hG : (G : Set (Finset (Fin N))).PairwiseDisjoint id)
    (z₁ z₂ : Finset (Fin N) → EuclideanSpace ℝ (Fin N))
    (hz₁ : ∀ g ∈ G, groupRestrict g (z₁ g) = z₁ g)
    (hz₂ : ∀ g ∈ G, groupRestrict g (z₂ g) = z₂ g) :
    ‖(∑ g ∈ G, z₁ g) - (∑ g ∈ G, z₂ g)‖ ^ 2 = ∑ g ∈ G, ‖z₁ g - z₂ g‖ ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have hsupp : ∀ g ∈ G, groupRestrict g (z₁ g - z₂ g) = z₁ g - z₂ g := fun g hg ↦ by
    rw [groupRestrict_sub g (z₁ g) (z₂ g), hz₁ g hg, hz₂ g hg]
  have horth : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ⟪z₁ g₁ - z₂ g₁, z₁ g₂ - z₂ g₂⟫_ℝ = 0 := by
    intro g₁ hg₁ g₂ hg₂ hne
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi₁ : i ∈ g₁
    · have hi₂ : i ∉ g₂ := Finset.disjoint_left.mp (hG hg₁ hg₂ hne) hi₁
      have hzero : (z₁ g₂ - z₂ g₂) i = 0 := by
        rw [← hsupp g₂ hg₂, groupRestrict_apply]; simp [hi₂]
      simp [hzero]
    · have hzero : (z₁ g₁ - z₂ g₁) i = 0 := by
        rw [← hsupp g₁ hg₁, groupRestrict_apply]; simp [hi₁]
      simp [hzero]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single g₁
    (fun g₂ hg₂ hne ↦ horth g₁ hg₁ g₂ hg₂ hne.symm) (fun h ↦ absurd hg₁ h),
    real_inner_self_eq_norm_sq]

end StructuredSmoothness

end Papers.arxiv_2102_03869
