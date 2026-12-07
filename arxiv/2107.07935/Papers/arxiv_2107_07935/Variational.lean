module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "A note on the parallel sum",
   arXiv:2107.07935, https://arxiv.org/abs/2107.07935, DOI:
   https://doi.org/10.1016/j.laa.2021.11.013. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07935.Defs

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import Mathlib.Analysis.Convex.Deriv

/-!
# Variational Principle and Quadratic Generator of Operator Inequalities

Formalization of the variational characterization of the Anderson–Duffin parallel sum and the
quadratic operator-inequality generator theorem from Frank Hansen, *"A note on the parallel sum"*
(`arXiv:2107.07935`, revised November 16, 2021 / `arXiv:2107.07935v3`, Sections 1 and 2):

1. **Quadratic-form directional derivative and variational objective**:
   the symmetric difference-quotient limit
   `ε⁻¹ * (re ⟪A (x + ε • ξ), x + ε • ξ⟫ - re ⟪A x, x⟫) → 2 * re ⟪A x, ξ⟫`, global convexity
   of `ξ ↦ variationalFunctional A B x ξ = re ⟪A ξ, ξ⟫ + re ⟪B (x - ξ), x - ξ⟫` for positive
   semidefinite `A, B`, its Fréchet and line derivatives, and the equivalence of stationarity
   with the linear equation `(A + B) ξ = B x`, yielding `ξ = (A + B)⁻¹ B x` and
   `x - ξ = (A + B)⁻¹ A x`.
2. **Anderson–Duffin variational principle**:
   convex minimization along lines `t ↦ ξ₀ + t • (y - ξ₀)` via right-derivative vanishing gives
   `re ⟪(A : B) x, x⟫ ≤ variationalFunctional A B x η` with minimum attained at `(A + B)⁻¹ B x`,
   together with `IsLeast`, `sInf`, and Euclidean matrix versions.
3. **Generator of operator inequalities and range characterization**:
   `parallelSum A B ≤ parallelSumGen A B C` for an arbitrary bounded operator (or matrix) `C`,
   the `(A + B)⁻¹/²`-congruence completion-of-squares identity
   `S (F(C) - H) S = (X - Y)† (X - Y) - S (H - A : B) S`, the exact solvability equivalence
   `parallelSum A B ≤ H ↔ ∃ C, parallelSumGen A B C = H` (both for general `H` and for strictly
   positive `H`), uniqueness of the positive-similar square root
   `R₀ = ((A + B)⁻¹ (H - A : B)) ^ (1 / 2)` solving `C = (A + B)⁻¹ B + R₀`, matrix
   counterparts via `Matrix.toEuclideanCLM`, and joint non-vacuity witnesses on non-commuting
   `2 × 2` matrices and infinite-dimensional `ℓ²(ℕ, ℂ)`.

## Main declarations

* `Papers.arxiv_2107_07935.tendsto_inv_mul_re_inner_add_smul_sub`,
  `Papers.arxiv_2107_07935.tendsto_inv_mul_re_inner_add_smul_sub_of_isSelfAdjoint`:
  quadratic-form directional difference-quotient limits for arbitrary and self-adjoint operators.
* `Papers.arxiv_2107_07935.convexOn_variationalFunctional`,
  `Papers.arxiv_2107_07935.hasFDerivAt_variationalFunctional`,
  `Papers.arxiv_2107_07935.hasDerivAt_variationalFunctional_line`,
  `Papers.arxiv_2107_07935.forall_re_inner_variational_eq_zero_iff`,
  `Papers.arxiv_2107_07935.sub_variational_eq_zero_iff`,
  `Papers.arxiv_2107_07935.add_apply_eq_iff_eq_ringInverse`,
  `Papers.arxiv_2107_07935.stationary_variationalFunctional_iff`,
  `Papers.arxiv_2107_07935.stationary_variationalFunctional_iff_of_isStrictlyPositive`,
  `Papers.arxiv_2107_07935.sub_ringInverse_apply_eq`: convexity, differentiability, and
  stationary point characterization for `variationalFunctional`.
* `Papers.arxiv_2107_07935.variationalFunctional_ringInverse_eq`,
  `Papers.arxiv_2107_07935.variationalFunctional_ringInverse_eq_right`,
  `Papers.arxiv_2107_07935.re_inner_parallelSum_le_variationalFunctional`,
  `Papers.arxiv_2107_07935.isLeast_variationalFunctional`,
  `Papers.arxiv_2107_07935.sInf_variationalFunctional_eq`,
  `Papers.arxiv_2107_07935.Matrices.re_inner_parallelSum_le_variational`,
  `Papers.arxiv_2107_07935.Matrices.isLeast_variational`: variational principle for the
  parallel sum.
* `Papers.arxiv_2107_07935.parallelSum_le_parallelSumGen`,
  `Papers.arxiv_2107_07935.Matrices.parallelSum_le_parallelSumGen`: quadratic
  operator-inequality generator bound `parallelSum A B ≤ parallelSumGen A B C` for arbitrary `C`.
* `Papers.arxiv_2107_07935.invSqrt_comp_parallelSumGen_sub_eq`,
  `Papers.arxiv_2107_07935.exists_unique_posSimilarSqrt_and_parallelSumGen_eq`,
  `Papers.arxiv_2107_07935.parallelSum_le_iff_exists_parallelSumGen_eq`,
  `Papers.arxiv_2107_07935.parallelSum_le_iff_exists_parallelSumGen_eq_of_isStrictlyPositive`,
  `Papers.arxiv_2107_07935.Matrices.parallelSum_le_iff_exists_parallelSumGen_eq`,
  `Papers.arxiv_2107_07935.Matrices.parallelSum_le_iff_exists_parallelSumGen_eq_of_posDef`:
  completion-of-squares identity, explicit positive-similar square-root solution, and range
  characterization.
* `Papers.arxiv_2107_07935.exists_parallelSumGen_witness_noncomm_finTwo`,
  `Papers.arxiv_2107_07935.exists_parallelSumGen_witness_l2`: joint intended-domain non-vacuity
  witnesses on non-commuting `2 × 2` matrices and `ℓ²(ℕ, ℂ)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.07935`, lines 79–261):
* `main.tex:100-110`: `Papers.arxiv_2107_07935.tendsto_inv_mul_re_inner_add_smul_sub`,
  `Papers.arxiv_2107_07935.tendsto_inv_mul_re_inner_add_smul_sub_of_isSelfAdjoint`.
* `\label{formula for xi}` (`main.tex:112-137`):
  `Papers.arxiv_2107_07935.convexOn_variationalFunctional`,
  `Papers.arxiv_2107_07935.hasFDerivAt_variationalFunctional`,
  `Papers.arxiv_2107_07935.hasDerivAt_variationalFunctional_line`,
  `Papers.arxiv_2107_07935.forall_re_inner_variational_eq_zero_iff`,
  `Papers.arxiv_2107_07935.sub_variational_eq_zero_iff`,
  `Papers.arxiv_2107_07935.add_apply_eq_iff_eq_ringInverse`,
  `Papers.arxiv_2107_07935.stationary_variationalFunctional_iff`,
  `Papers.arxiv_2107_07935.stationary_variationalFunctional_iff_of_isStrictlyPositive`,
  `Papers.arxiv_2107_07935.sub_ringInverse_apply_eq`.
* `\label{variational principle}` (`main.tex:85-87, 138-167`):
  `Papers.arxiv_2107_07935.variationalFunctional_ringInverse_eq`,
  `Papers.arxiv_2107_07935.variationalFunctional_ringInverse_eq_right`,
  `Papers.arxiv_2107_07935.re_inner_parallelSum_le_variationalFunctional`,
  `Papers.arxiv_2107_07935.isLeast_variationalFunctional`,
  `Papers.arxiv_2107_07935.sInf_variationalFunctional_eq`,
  `Papers.arxiv_2107_07935.Matrices.re_inner_parallelSum_le_variational`,
  `Papers.arxiv_2107_07935.Matrices.isLeast_variational`.
* `\label{generator of operator inequalities}` (`main.tex:168-189`):
  `Papers.arxiv_2107_07935.parallelSum_le_parallelSumGen`,
  `Papers.arxiv_2107_07935.Matrices.parallelSum_le_parallelSumGen`.
* Completion of squares and range characterization (`main.tex:89-95, 192-261`):
  `Papers.arxiv_2107_07935.invSqrt_comp_parallelSumGen_sub_eq`,
  `Papers.arxiv_2107_07935.exists_unique_posSimilarSqrt_and_parallelSumGen_eq`,
  `Papers.arxiv_2107_07935.parallelSum_le_iff_exists_parallelSumGen_eq`,
  `Papers.arxiv_2107_07935.parallelSum_le_iff_exists_parallelSumGen_eq_of_isStrictlyPositive`,
  `Papers.arxiv_2107_07935.Matrices.parallelSum_le_iff_exists_parallelSumGen_eq`,
  `Papers.arxiv_2107_07935.Matrices.parallelSum_le_iff_exists_parallelSumGen_eq_of_posDef`.

## Formalization Notes

Two statements in `main.tex` use unstated side conditions
formalized here (with counterexamples and formalization notes in `Counterexamples.lean` and
`README.md#formalization-notes`):
1. **Quadratic-form derivative (`main.tex:102`)**: the formula `2 * re ⟪A x, ξ⟫` leaves
   `IsSelfAdjoint A` tacit. For general `A`, the directional limit is
   `re ⟪(A + adjoint A) x, ξ⟫` (`tendsto_inv_mul_re_inner_add_smul_sub`); accordingly,
   `tendsto_inv_mul_re_inner_add_smul_sub_of_isSelfAdjoint` and
   `hasFDerivAt_variationalFunctional` assume `IsSelfAdjoint`.
2. **Similarity square-root uniqueness (`main.tex:250`)**: nonnegative (or positive) spectrum
   alone does not determine a unique square root of `(A + B)⁻¹ (H - A : B)` at the boundary case
   `H = A : B` (nonzero nilpotent operators have spectrum `{0} ⊆ [0, ∞)`). Uniqueness holds under
   the positive-similarity condition `0 ≤ CFC.sqrt (A + B) ∘L R ∘L invSqrt (A + B)` in
   `exists_unique_posSimilarSqrt_and_parallelSumGen_eq`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2107_07935

open ContinuousLinearMap

/-! ### Quadratic-Form Difference Quotient and Variational Calculus -/

section AlgebraicStationarity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Vanishing of the directional inner product `η ↦ 2 * re ⟪A ξ - B (x - ξ), η⟫` in all
directions `η` is equivalent to `A ξ - B (x - ξ) = 0`. -/
theorem forall_re_inner_variational_eq_zero_iff (A B : E →L[𝕜] E) (x ξ : E) :
    (∀ η : E, 2 * RCLike.re ⟪A ξ - B (x - ξ), η⟫_𝕜 = 0) ↔ A ξ - B (x - ξ) = 0 := by
  refine ⟨fun h ↦ ?_, fun h η ↦ by rw [h, inner_zero_left, map_zero, mul_zero]⟩
  have hv := h (A ξ - B (x - ξ))
  have hre : RCLike.re ⟪A ξ - B (x - ξ), A ξ - B (x - ξ)⟫_𝕜 = 0 := by linarith
  rw [← InnerProductSpace.norm_sq_eq_re_inner] at hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre)

/-- Algebraic equivalence `A ξ - B (x - ξ) = 0 ↔ (A + B) ξ = B x`. -/
theorem sub_variational_eq_zero_iff (A B : E →L[𝕜] E) (x ξ : E) :
    A ξ - B (x - ξ) = 0 ↔ (A + B) ξ = B x := by
  rw [map_sub, add_apply, sub_eq_zero]
  exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [← h]; abel⟩

/-- When `A + B` is invertible, `(A + B) ξ = B x` is equivalent to `ξ = (A + B)⁻¹ (B x)`. -/
theorem add_apply_eq_iff_eq_ringInverse {A B : E →L[𝕜] E} (hAB : IsUnit (A + B)) (x ξ : E) :
    (A + B) ξ = B x ↔ ξ = Ring.inverse (A + B) (B x) := by
  constructor
  · intro h
    calc ξ = (Ring.inverse (A + B) * (A + B)) ξ := by
          rw [Ring.inverse_mul_cancel _ hAB]; rfl
      _ = Ring.inverse (A + B) ((A + B) ξ) := rfl
      _ = Ring.inverse (A + B) (B x) := by rw [h]
  · intro h
    calc (A + B) ξ = (A + B) (Ring.inverse (A + B) (B x)) := by rw [h]
      _ = ((A + B) * Ring.inverse (A + B)) (B x) := rfl
      _ = B x := by rw [Ring.mul_inverse_cancel _ hAB]; rfl

/-- When `A + B` is invertible, stationarity of `variationalFunctional A B x` at `ξ` holds if and
only if `ξ = (A + B)⁻¹ (B x)`. -/
theorem stationary_variationalFunctional_iff {A B : E →L[𝕜] E} (hAB : IsUnit (A + B)) (x ξ : E) :
    (∀ η : E, 2 * RCLike.re ⟪A ξ - B (x - ξ), η⟫_𝕜 = 0) ↔ ξ = Ring.inverse (A + B) (B x) :=
  (forall_re_inner_variational_eq_zero_iff A B x ξ).trans
    ((sub_variational_eq_zero_iff A B x ξ).trans (add_apply_eq_iff_eq_ringInverse hAB x ξ))

/-- Complementary splitting identity `x - (A + B)⁻¹ (B x) = (A + B)⁻¹ (A x)` whenever
`A + B` is invertible. -/
theorem sub_ringInverse_apply_eq {A B : E →L[𝕜] E} (hAB : IsUnit (A + B)) (x : E) :
    x - Ring.inverse (A + B) (B x) = Ring.inverse (A + B) (A x) := by
  calc x - Ring.inverse (A + B) (B x)
      = (Ring.inverse (A + B) * (A + B)) x - Ring.inverse (A + B) (B x) := by
          rw [Ring.inverse_mul_cancel _ hAB]; rfl
    _ = Ring.inverse (A + B) (A x + B x) - Ring.inverse (A + B) (B x) := rfl
    _ = Ring.inverse (A + B) (A x) + Ring.inverse (A + B) (B x) - Ring.inverse (A + B) (B x) := by
          rw [map_add]
    _ = Ring.inverse (A + B) (A x) := add_sub_cancel_right _ _

/-- For strictly positive `A` and `B`, stationarity of `variationalFunctional A B x` at `ξ`
holds if and only if `ξ = (A + B)⁻¹ (B x)`. -/
theorem stationary_variationalFunctional_iff_of_isStrictlyPositive [CompleteSpace E]
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x ξ : E) :
    (∀ η : E, 2 * RCLike.re ⟪A ξ - B (x - ξ), η⟫_𝕜 = 0) ↔ ξ = Ring.inverse (A + B) (B x) :=
  stationary_variationalFunctional_iff (isStrictlyPositive_add hA hB).isUnit x ξ

end AlgebraicStationarity

section VariationalCalculus

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

private lemma re_inner_convexOn_of_nonneg {M : E →L[𝕜] E} (hM : 0 ≤ M) :
    ConvexOn ℝ Set.univ (fun y : E ↦ RCLike.re ⟪M y, y⟫_𝕜) := by
  have hMp := nonneg_iff_isPositive.mp hM
  have hsymm : ∀ u v : E, RCLike.re ⟪M v, u⟫_𝕜 = RCLike.re ⟪M u, v⟫_𝕜 := fun u v ↦ by
    have heq : ⟪M v, u⟫_𝕜 = ⟪v, M u⟫_𝕜 := hMp.isSymmetric v u
    rw [heq, inner_re_symm]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hsmul : ∀ (r : ℝ) (w : E), r • w = (r : 𝕜) • w := fun r w ↦
    RCLike.real_smul_eq_coe_smul r w
  have hexp : RCLike.re ⟪M (a • u + b • v), a • u + b • v⟫_𝕜 =
      a ^ 2 * RCLike.re ⟪M u, u⟫_𝕜 + 2 * a * b * RCLike.re ⟪M u, v⟫_𝕜 +
        b ^ 2 * RCLike.re ⟪M v, v⟫_𝕜 := by
    simp only [hsmul, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul, hsymm u v]
    ring
  have hdiff : RCLike.re ⟪M (u - v), u - v⟫_𝕜 =
      RCLike.re ⟪M u, u⟫_𝕜 - 2 * RCLike.re ⟪M u, v⟫_𝕜 + RCLike.re ⟪M v, v⟫_𝕜 := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hsymm u v]
    ring
  have hnonneg : 0 ≤ a * b * RCLike.re ⟪M (u - v), u - v⟫_𝕜 :=
    mul_nonneg (mul_nonneg ha hb) (hMp.re_inner_nonneg_left (u - v))
  have hb_eq : b = 1 - a := by linarith
  have hid : a * RCLike.re ⟪M u, u⟫_𝕜 + b * RCLike.re ⟪M v, v⟫_𝕜 -
      RCLike.re ⟪M (a • u + b • v), a • u + b • v⟫_𝕜 =
      a * b * RCLike.re ⟪M (u - v), u - v⟫_𝕜 := by
    rw [hexp, hdiff, hb_eq]
    ring
  rw [smul_eq_mul, smul_eq_mul]
  linarith

/-- Global convexity of Hansen's variational functional
`ξ ↦ re ⟪A ξ, ξ⟫ + re ⟪B (x - ξ), x - ξ⟫` for positive semidefinite `A` and `B`. -/
theorem convexOn_variationalFunctional {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : E) :
    ConvexOn ℝ Set.univ (variationalFunctional A B x) := by
  have hfun : variationalFunctional A B x =
      fun ξ ↦ RCLike.re ⟪A ξ, ξ⟫_𝕜 + RCLike.re ⟪B (x - ξ), x - ξ⟫_𝕜 :=
    funext (variationalFunctional_def A B x)
  rw [hfun]
  refine (re_inner_convexOn_of_nonneg hA).add ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hsub : x - (a • u + b • v) = a • (x - u) + b • (x - v) := by
    calc x - (a • u + b • v) = (a + b) • x - (a • u + b • v) := by rw [hab, one_smul]
      _ = a • (x - u) + b • (x - v) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub]
  exact (re_inner_convexOn_of_nonneg hB).2 (mem_univ (x - u)) (mem_univ (x - v)) ha hb hab

variable [CompleteSpace E]

/-- Unrestricted directional difference-quotient limit of `y ↦ re ⟪A y, y⟫` for an arbitrary
(possibly non-self-adjoint) bounded operator `A`:
`ε⁻¹ * (re ⟪A (x + ε • ξ), x + ε • ξ⟫ - re ⟪A x, x⟫) → re ⟪(A + adjoint A) x, ξ⟫` as
`ε → 0`, `ε ≠ 0`. -/
theorem tendsto_inv_mul_re_inner_add_smul_sub (A : E →L[𝕜] E) (x ξ : E) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        ε⁻¹ * (RCLike.re ⟪A (x + ε • ξ), x + ε • ξ⟫_𝕜 - RCLike.re ⟪A x, x⟫_𝕜))
      (nhdsWithin 0 {0}ᶜ) (nhds (RCLike.re ⟪(A + adjoint A) x, ξ⟫_𝕜)) := by
  have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • ξ) ξ 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
  have hcomp := (hasFDerivAt_re_inner_self A (x + (0 : ℝ) • ξ)).comp_hasDerivAt 0 hline
  have hderiv :
      HasDerivAt (fun ε : ℝ ↦ RCLike.re ⟪A (x + ε • ξ), x + ε • ξ⟫_𝕜)
        (RCLike.re ⟪(A + adjoint A) x, ξ⟫_𝕜) 0 := by
    refine hcomp.congr_deriv ?_
    simp only [zero_smul, add_zero, comp_apply, RCLike.reCLM_apply, coe_restrictScalars',
      add_apply]
    rfl
  simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using hderiv.tendsto_slope_zero

/-- Symmetric difference-quotient limit of the quadratic form `y ↦ re ⟪A y, y⟫` for a
self-adjoint bounded operator `A`:
`ε⁻¹ * (re ⟪A (x + ε • ξ), x + ε • ξ⟫ - re ⟪A x, x⟫) → 2 * re ⟪A x, ξ⟫` as `ε → 0`, `ε ≠ 0`. -/
theorem tendsto_inv_mul_re_inner_add_smul_sub_of_isSelfAdjoint {A : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (x ξ : E) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        ε⁻¹ * (RCLike.re ⟪A (x + ε • ξ), x + ε • ξ⟫_𝕜 - RCLike.re ⟪A x, x⟫_𝕜))
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * RCLike.re ⟪A x, ξ⟫_𝕜)) := by
  simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using
    (hasDerivAt_re_inner_add_smul_of_isSelfAdjoint hA x ξ).tendsto_slope_zero

/-- Exact real Fréchet derivative of `variationalFunctional A B x` at `ξ` for self-adjoint
`A, B`: `η ↦ 2 * re ⟪A ξ - B (x - ξ), η⟫`. -/
theorem hasFDerivAt_variationalFunctional {A B : E →L[𝕜] E} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (x ξ : E) :
    HasFDerivAt (variationalFunctional A B x)
      ((2 : ℝ) • (RCLike.reCLM.comp ((innerSL 𝕜 (A ξ - B (x - ξ))).restrictScalars ℝ))) ξ := by
  have hfun : variationalFunctional A B x =
      fun y ↦ RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B (x - y), x - y⟫_𝕜 :=
    funext (variationalFunctional_def A B x)
  rw [hfun]
  have h1 := hasFDerivAt_re_inner_self_of_isSelfAdjoint hA ξ
  have hsub : HasFDerivAt (fun y : E ↦ x - y) (-(ContinuousLinearMap.id ℝ E)) ξ :=
    ((hasFDerivAt_const (𝕜 := ℝ) x ξ).sub (hasFDerivAt_id (𝕜 := ℝ) ξ)).congr_fderiv
      (zero_sub _)
  have h2 := (hasFDerivAt_re_inner_self_of_isSelfAdjoint hB (x - ξ)).comp ξ hsub
  refine (h1.add h2).congr_fderiv ?_
  ext η
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, RCLike.reCLM_apply,
    coe_restrictScalars', neg_apply, id_apply]
  have heval : RCLike.re ((innerSL 𝕜 (A ξ - B (x - ξ))) η) =
      RCLike.re ⟪A ξ, η⟫_𝕜 - RCLike.re ⟪B (x - ξ), η⟫_𝕜 := by
    change RCLike.re ⟪A ξ - B (x - ξ), η⟫_𝕜 = _
    rw [inner_sub_left, sub_eq_add_neg, map_add, map_neg, ← sub_eq_add_neg]
  change 2 * RCLike.re ⟪A ξ, η⟫_𝕜 + 2 * RCLike.re ⟪B (x - ξ), -η⟫_𝕜 =
    2 * RCLike.re ((innerSL 𝕜 (A ξ - B (x - ξ))) η)
  rw [inner_neg_right, map_neg, heval]
  ring

/-- Directional derivative of `variationalFunctional A B x` along the line `t ↦ ξ₀ + t • (y - ξ₀)`
at `t = 0` for self-adjoint `A, B`. -/
theorem hasDerivAt_variationalFunctional_line {A B : E →L[𝕜] E} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (x ξ₀ y : E) :
    HasDerivAt (fun t : ℝ ↦ variationalFunctional A B x (ξ₀ + t • (y - ξ₀)))
      (2 * RCLike.re ⟪A ξ₀ - B (x - ξ₀), y - ξ₀⟫_𝕜) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ ξ₀ + t • (y - ξ₀)) (y - ξ₀) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - ξ₀)).const_add ξ₀
  have hcomp :=
    (hasFDerivAt_variationalFunctional hA hB x (ξ₀ + (0 : ℝ) • (y - ξ₀))).comp_hasDerivAt 0 hline
  change HasDerivAt (fun t : ℝ ↦ variationalFunctional A B x (ξ₀ + t • (y - ξ₀))) _ 0 at hcomp
  refine hcomp.congr_deriv ?_
  simp only [zero_smul, add_zero, smul_apply, smul_eq_mul, comp_apply, RCLike.reCLM_apply,
    coe_restrictScalars']
  rfl

end VariationalCalculus

/-! ### Anderson–Duffin Variational Principle via Convexity -/

section VariationalPrinciple

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Evaluation of `variationalFunctional A B x` at the stationary point `(A + B)⁻¹ (B x)` equals
`re ⟪(A : B) x, x⟫` for strictly positive `A, B`. -/
theorem variationalFunctional_ringInverse_eq {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    variationalFunctional A B x (Ring.inverse (A + B) (B x)) =
      RCLike.re ⟪ContinuousLinearMap.parallelSum A B x, x⟫_𝕜 := by
  have hAB : IsUnit (A + B) := (isStrictlyPositive_add hA hB).isUnit
  obtain ⟨-, heq⟩ := re_inner_parallelSum_eq_add hA hB x
  rw [variationalFunctional_def, sub_ringInverse_apply_eq hAB x,
    inner_re_symm (A (Ring.inverse (A + B) (B x))),
    inner_re_symm (B (Ring.inverse (A + B) (A x))), ← heq, inner_re_symm]

/-- Variant of `variationalFunctional_ringInverse_eq` with `x` on the left of the inner product. -/
theorem variationalFunctional_ringInverse_eq_right {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    variationalFunctional A B x (Ring.inverse (A + B) (B x)) =
      RCLike.re ⟪x, ContinuousLinearMap.parallelSum A B x⟫_𝕜 := by
  rw [variationalFunctional_ringInverse_eq hA hB x, inner_re_symm]

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Anderson–Duffin variational inequality proved via convex minimization along lines:
for strictly positive `A, B` and any `x, η : E`,
`re ⟪(A : B) x, x⟫ ≤ variationalFunctional A B x η`. -/
theorem re_inner_parallelSum_le_variationalFunctional {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x η : E) :
    RCLike.re ⟪ContinuousLinearMap.parallelSum A B x, x⟫_𝕜 ≤ variationalFunctional A B x η := by
  let ξ₀ : E := Ring.inverse (A + B) (B x)
  let g : ℝ → ℝ := fun t ↦ variationalFunctional A B x (ξ₀ + t • (η - ξ₀))
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    dsimp only [g]
    have haff : ξ₀ + (a • s + b • t) • (η - ξ₀) =
        a • (ξ₀ + s • (η - ξ₀)) + b • (ξ₀ + t • (η - ξ₀)) := by
      rw [smul_eq_mul, smul_eq_mul, add_smul, smul_add, smul_add, smul_smul, smul_smul]
      calc ξ₀ + ((a * s) • (η - ξ₀) + (b * t) • (η - ξ₀))
          = (a + b) • ξ₀ + ((a * s) • (η - ξ₀) + (b * t) • (η - ξ₀)) := by rw [hab, one_smul]
        _ = (a • ξ₀ + (a * s) • (η - ξ₀)) + (b • ξ₀ + (b * t) • (η - ξ₀)) := by
              rw [add_smul]; abel
    rw [haff]
    exact (convexOn_variationalFunctional hA.nonneg hB.nonneg x).2 (mem_univ _) (mem_univ _)
      ha hb hab
  have hstat : 2 * RCLike.re ⟪A ξ₀ - B (x - ξ₀), η - ξ₀⟫_𝕜 = 0 :=
    (stationary_variationalFunctional_iff_of_isStrictlyPositive hA hB x ξ₀).mpr rfl (η - ξ₀)
  have hderiv : HasDerivAt g 0 0 := by
    have hd := hasDerivAt_variationalFunctional_line hA.isSelfAdjoint hB.isSelfAdjoint x ξ₀ η
    rwa [hstat] at hd
  have hright : derivWithin g (Ioi 0) 0 = 0 :=
    hderiv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hmin : IsMinOn g Set.univ 0 := hg_conv.isMinOn_of_rightDeriv_eq_zero (by simp) hright
  have hg01 : g 0 ≤ g 1 := hmin (mem_univ 1)
  have hg0 : g 0 = RCLike.re ⟪ContinuousLinearMap.parallelSum A B x, x⟫_𝕜 := by
    simp only [g, zero_smul, add_zero]
    exact variationalFunctional_ringInverse_eq hA hB x
  have hg1 : g 1 = variationalFunctional A B x η := by
    simp only [g, one_smul, add_sub_cancel]
  linarith

/-- `IsLeast` formulation of the variational principle for `variationalFunctional A B x`. -/
theorem isLeast_variationalFunctional {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    IsLeast (Set.range (variationalFunctional A B x))
      (RCLike.re ⟪ContinuousLinearMap.parallelSum A B x, x⟫_𝕜) :=
  ⟨⟨Ring.inverse (A + B) (B x), variationalFunctional_ringInverse_eq hA hB x⟩,
    fun _ ⟨η, hη⟩ ↦ hη ▸ re_inner_parallelSum_le_variationalFunctional hA hB x η⟩

/-- Guarded `sInf` variational formula `sInf (Set.range (variationalFunctional A B x)) =`
`re ⟪(A : B) x, x⟫`. -/
theorem sInf_variationalFunctional_eq {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    sInf (Set.range (variationalFunctional A B x)) =
      RCLike.re ⟪ContinuousLinearMap.parallelSum A B x, x⟫_𝕜 :=
  (isLeast_variationalFunctional hA hB x).csInf_eq

end VariationalPrinciple

/-! ### Quadratic Generator Inequalities and Range Characterization -/

section GeneratorTheorems

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Generator of operator inequalities**: for strictly positive `A, B` and an arbitrary
bounded operator `C`, `parallelSum A B ≤ parallelSumGen A B C`. -/
theorem parallelSum_le_parallelSumGen {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (C : E →L[𝕜] E) :
    ContinuousLinearMap.parallelSum A B ≤ parallelSumGen A B C := by
  have hAsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA.nonneg).isSelfAdjoint
  have hBsa : IsSelfAdjoint B := (nonneg_iff_isPositive.mp hB.nonneg).isSelfAdjoint
  rw [ContinuousLinearMap.le_def, isPositive_def']
  refine ⟨(isSelfAdjoint_parallelSumGen hAsa hBsa C).sub (isSelfAdjoint_parallelSum hA hB),
    fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg,
    inner_re_symm x (parallelSumGen A B C x), re_inner_parallelSumGen_apply_eq,
    inner_re_symm (A (C x)) (C x), inner_re_symm (B (x - C x)) (x - C x)]
  exact re_inner_parallelSum_le_add hA hB x (C x) (x - C x) (add_sub_cancel (C x) x)

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Completion-of-squares congruence identity: with `S = invSqrt (A + B)`,
`X = CFC.sqrt (A + B) ∘L C ∘L S`, and `Y = S ∘L B ∘L S`, `S ∘L (parallelSumGen A B C - H) ∘L S`
equals `adjoint (X - Y) ∘L (X - Y) - S ∘L (H - parallelSum A B) ∘L S`. -/
theorem invSqrt_comp_parallelSumGen_sub_eq {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (C H : E →L[𝕜] E) :
    let S : E →L[𝕜] E := invSqrt (A + B)
    let X : E →L[𝕜] E := CFC.sqrt (A + B) ∘L C ∘L S
    let Y : E →L[𝕜] E := S ∘L B ∘L S
    S ∘L (parallelSumGen A B C - H) ∘L S =
      adjoint (X - Y) ∘L (X - Y) -
        S ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L S := by
  intro S X Y
  have hAB : IsStrictlyPositive (A + B) := isStrictlyPositive_add hA hB
  have hS_adj : adjoint S = S := adjoint_invSqrt (A + B)
  have hT_adj : adjoint (CFC.sqrt (A + B)) = CFC.sqrt (A + B) := adjoint_cfcSqrt (A + B)
  have hB_adj : adjoint B = B := hB.isSelfAdjoint.adjoint_eq
  have hX_adj : adjoint X = S ∘L adjoint C ∘L CFC.sqrt (A + B) := by
    dsimp only [X]
    rw [adjoint_comp, adjoint_comp, hS_adj, hT_adj, comp_assoc]
  have hY_adj : adjoint Y = Y := by
    dsimp only [Y]
    rw [adjoint_comp, adjoint_comp, hS_adj, hB_adj, comp_assoc]
  have hXX : adjoint X ∘L X = S ∘L adjoint C ∘L (A + B) ∘L C ∘L S := by
    calc adjoint X ∘L X
        = S ∘L adjoint C ∘L (CFC.sqrt (A + B) ∘L CFC.sqrt (A + B)) ∘L C ∘L S := by
            rw [hX_adj]; simp only [X, comp_assoc]
      _ = S ∘L adjoint C ∘L (A + B) ∘L C ∘L S := by rw [cfcSqrt_comp_cfcSqrt hAB.nonneg]
  have hXY : adjoint X ∘L Y = S ∘L adjoint C ∘L B ∘L S := by
    calc adjoint X ∘L Y
        = S * adjoint C * (CFC.sqrt (A + B) * S) * B * S := by
            rw [hX_adj]; simp only [Y, ← mul_def, mul_assoc]
      _ = S ∘L adjoint C ∘L B ∘L S := by
            rw [show CFC.sqrt (A + B) * S = 1 from cfcSqrt_comp_invSqrt hAB, mul_one]
            simp only [← mul_def, mul_assoc]
  have hYX : adjoint Y ∘L X = S ∘L B ∘L C ∘L S := by
    calc adjoint Y ∘L X
        = S * B * (S * CFC.sqrt (A + B)) * C * S := by
            rw [hY_adj]; simp only [X, Y, ← mul_def, mul_assoc]
      _ = S ∘L B ∘L C ∘L S := by
            rw [show S * CFC.sqrt (A + B) = 1 from invSqrt_comp_cfcSqrt hAB, mul_one]
            simp only [← mul_def, mul_assoc]
  have hYY : adjoint Y ∘L Y = S ∘L (B ∘L Ring.inverse (A + B) ∘L B) ∘L S := by
    calc adjoint Y ∘L Y
        = S ∘L B ∘L (S ∘L S) ∘L B ∘L S := by rw [hY_adj]; simp only [Y, comp_assoc]
      _ = S ∘L (B ∘L Ring.inverse (A + B) ∘L B) ∘L S := by
            rw [invSqrt_comp_invSqrt_eq_inv hAB]; simp only [comp_assoc]
  have hpar : ContinuousLinearMap.parallelSum A B = B - B ∘L Ring.inverse (A + B) ∘L B := by
    rw [parallelSum_comm hA hB, parallelSum_eq_sub hB hA, add_comm B A]
  have hrhs : adjoint (X - Y) ∘L (X - Y) =
      adjoint X ∘L X - adjoint X ∘L Y - adjoint Y ∘L X + adjoint Y ∘L Y := by
    rw [map_sub]
    simp only [← mul_def]
    noncomm_ring
  rw [hrhs, hXX, hXY, hYX, hYY, parallelSumGen_eq_expand, hpar]
  simp only [← mul_def]
  noncomm_ring

private lemma invSqrt_comp_sub_parallelSum_nonneg {A B H : E →L[𝕜] E}
    (hle : ContinuousLinearMap.parallelSum A B ≤ H) :
    0 ≤ invSqrt (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L invSqrt (A + B) := by
  have h0 : 0 ≤ H - ContinuousLinearMap.parallelSum A B := sub_nonneg.mpr hle
  have hconj := conj_le_conj_of_le h0 (invSqrt (A + B))
  rw [adjoint_invSqrt] at hconj
  simpa only [comp_zero, zero_comp] using hconj

private lemma parallelSumGen_ringInverse_add_posSimilarSqrt_eq {A B H : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    (hquad : 0 ≤
      invSqrt (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L invSqrt (A + B)) :
    let R₀ : E →L[𝕜] E :=
      invSqrt (A + B) ∘L
        ((CFC.sqrt (A + B) ∘L
            (Ring.inverse (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B)) ∘L
          invSqrt (A + B)) ^ (1 / 2 : ℝ)) ∘L
        CFC.sqrt (A + B)
    parallelSumGen A B (Ring.inverse (A + B) ∘L B + R₀) = H := by
  intro R₀
  have hAB : IsStrictlyPositive (A + B) := isStrictlyPositive_add hA hB
  set S : E →L[𝕜] E := invSqrt (A + B)
  set T : E →L[𝕜] E := CFC.sqrt (A + B)
  have hSS : Ring.inverse (A + B) = S ∘L S := (invSqrt_comp_invSqrt_eq_inv hAB).symm
  have hTS : T ∘L S = 1 := cfcSqrt_comp_invSqrt hAB
  have hST : S ∘L T = 1 := invSqrt_comp_cfcSqrt hAB
  set Q : E →L[𝕜] E :=
    (T ∘L (Ring.inverse (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B)) ∘L S) ^
      (1 / 2 : ℝ)
  set C : E →L[𝕜] E := Ring.inverse (A + B) ∘L B + R₀
  have hconj_eq :
      T ∘L (Ring.inverse (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B)) ∘L S =
        S ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L S := by
    calc T * (Ring.inverse (A + B) * (H - ContinuousLinearMap.parallelSum A B)) * S
        = (T * S) * (S * (H - ContinuousLinearMap.parallelSum A B) * S) := by
            rw [hSS]; simp only [← mul_def, mul_assoc]
      _ = S ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L S := by
            rw [show T * S = 1 from hTS, one_mul]; rfl
  have hQ_eq : Q = CFC.sqrt (S ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L S) := by
    dsimp only [Q]
    rw [hconj_eq, ← CFC.sqrt_eq_rpow]
  have hX : T ∘L C ∘L S = S ∘L B ∘L S + Q := by
    have h1 : T ∘L (Ring.inverse (A + B) ∘L B) ∘L S = S ∘L B ∘L S := by
      calc T * (Ring.inverse (A + B) * B) * S
          = (T * S) * (S * B * S) := by rw [hSS]; simp only [← mul_def, mul_assoc]
        _ = S ∘L B ∘L S := by rw [show T * S = 1 from hTS, one_mul]; rfl
    have h2 : T ∘L R₀ ∘L S = Q := by
      calc T * (S * Q * T) * S
          = (T * S) * Q * (T * S) := by simp only [mul_assoc]
        _ = Q := by rw [show T * S = 1 from hTS, one_mul, mul_one]
    change T ∘L ((Ring.inverse (A + B) ∘L B + R₀) ∘L S) = _
    rw [add_comp, comp_add, h1, h2]
  have hbridge := invSqrt_comp_parallelSumGen_sub_eq hA hB C H
  dsimp only at hbridge
  rw [hX, add_sub_cancel_left] at hbridge
  have hQadj : adjoint Q = Q := by rw [hQ_eq, adjoint_cfcSqrt]
  have hQQ : adjoint Q ∘L Q = S ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L S := by
    rw [hQadj, hQ_eq, cfcSqrt_comp_cfcSqrt hquad]
  rw [hQQ, sub_self] at hbridge
  have hzero : parallelSumGen A B C - H = 0 := by
    calc parallelSumGen A B C - H
        = (T * S) * (parallelSumGen A B C - H) * (S * T) := by
            rw [show T * S = 1 from hTS, show S * T = 1 from hST, one_mul, mul_one]
      _ = T ∘L (S ∘L (parallelSumGen A B C - H) ∘L S) ∘L T := by
            simp only [← mul_def, mul_assoc]
      _ = 0 := by rw [hbridge, zero_comp, comp_zero]
  exact sub_eq_zero.mp hzero

/-- Explicit existence and uniqueness of the positive-similar square-root solution
`C = (A + B)⁻¹ B + R₀` for `parallelSumGen A B C = H` when `A, B, H` are strictly positive and
`parallelSum A B ≤ H`. -/
theorem exists_unique_posSimilarSqrt_and_parallelSumGen_eq {A B H : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hH : IsStrictlyPositive H)
    (hle : ContinuousLinearMap.parallelSum A B ≤ H) :
    let R₀ : E →L[𝕜] E :=
      invSqrt (A + B) ∘L
        ((CFC.sqrt (A + B) ∘L
            (Ring.inverse (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B)) ∘L
          invSqrt (A + B)) ^ (1 / 2 : ℝ)) ∘L
        CFC.sqrt (A + B)
    R₀ ∘L R₀ = Ring.inverse (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B) ∧
      0 ≤ CFC.sqrt (A + B) ∘L R₀ ∘L invSqrt (A + B) ∧
      spectrum ℝ R₀ ⊆ Set.Ici 0 ∧
      (∀ R : E →L[𝕜] E,
        R ∘L R = Ring.inverse (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B) →
        0 ≤ CFC.sqrt (A + B) ∘L R ∘L invSqrt (A + B) → R = R₀) ∧
      parallelSumGen A B (Ring.inverse (A + B) ∘L B + R₀) = H := by
  intro R₀
  have hAB : IsStrictlyPositive (A + B) := isStrictlyPositive_add hA hB
  set T : E →L[𝕜] E := CFC.sqrt (A + B)
  set S : E →L[𝕜] E := invSqrt (A + B)
  set Y : E →L[𝕜] E := Ring.inverse (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B)
  have hT_unit : IsUnit T := isUnit_cfcSqrt hAB
  have hT_inv : Ring.inverse T = S := (invSqrt_eq_ringInverse_cfcSqrt hAB).symm
  have hS_adj : adjoint S = S := adjoint_invSqrt (A + B)
  have hSS : Ring.inverse (A + B) = S ∘L S := (invSqrt_comp_invSqrt_eq_inv hAB).symm
  have hTS : T ∘L S = 1 := cfcSqrt_comp_invSqrt hAB
  have hdiff_sa : IsSelfAdjoint (H - ContinuousLinearMap.parallelSum A B) :=
    hH.isSelfAdjoint.sub (isSelfAdjoint_parallelSum hA hB)
  have hquad_sa : IsSelfAdjoint (S ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L S) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, hS_adj, hdiff_sa.adjoint_eq, comp_assoc]
  have hquad : 0 ≤ S ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L S := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hquad_sa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, inner_re_symm, comp_apply, comp_apply, ← hS_adj,
      adjoint_inner_right, hS_adj, sub_apply, inner_sub_right, map_sub, sub_nonneg]
    exact re_inner_right_le_of_le hle (S x)
  have hTYT : 0 ≤ T ∘L Y ∘L Ring.inverse T := by
    have hconj : T ∘L Y ∘L Ring.inverse T =
        S ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L S := by
      rw [hT_inv]
      calc T * (Ring.inverse (A + B) * (H - ContinuousLinearMap.parallelSum A B)) * S
          = (T * S) * (S * (H - ContinuousLinearMap.parallelSum A B) * S) := by
              rw [hSS]; simp only [← mul_def, mul_assoc]
        _ = S ∘L (H - ContinuousLinearMap.parallelSum A B) ∘L S := by
              rw [show T * S = 1 from hTS, one_mul]; rfl
    exact hconj ▸ hquad
  have hsq := sq_ringInverse_comp_rpow_half_comp hT_unit hTYT
  dsimp only at hsq
  rw [hT_inv] at hsq
  refine ⟨hsq.2.1, hsq.1, hsq.2.2, ?_,
    parallelSumGen_ringInverse_add_posSimilarSqrt_eq hA hB hquad⟩
  intro R hRR hRconj
  have hR_eq := eq_ringInverse_comp_rpow_half_comp_of_sq_eq hT_unit hRR (by rwa [hT_inv])
  rwa [hT_inv] at hR_eq

/-- **Range characterization of the quadratic operator-inequality generator**:
for strictly positive `A, B` and any bounded operator `H`, `parallelSum A B ≤ H` holds if and
only if there exists `C` with `parallelSumGen A B C = H`. -/
theorem parallelSum_le_iff_exists_parallelSumGen_eq {A B H : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    ContinuousLinearMap.parallelSum A B ≤ H ↔ ∃ C : E →L[𝕜] E, parallelSumGen A B C = H :=
  ⟨fun hle ↦
      ⟨_, parallelSumGen_ringInverse_add_posSimilarSqrt_eq hA hB
        (invSqrt_comp_sub_parallelSum_nonneg hle)⟩,
    fun ⟨C, hC⟩ ↦ hC ▸ parallelSum_le_parallelSumGen hA hB C⟩

/-- Strictly positive `H` formulation of the quadratic operator-inequality generator range
characterization: for strictly positive `A, B, H`, `parallelSum A B ≤ H` if and only if
`∃ C, parallelSumGen A B C = H`. -/
theorem parallelSum_le_iff_exists_parallelSumGen_eq_of_isStrictlyPositive {A B H : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hH : IsStrictlyPositive H) :
    ContinuousLinearMap.parallelSum A B ≤ H ↔ ∃ C : E →L[𝕜] E, parallelSumGen A B C = H := by
  constructor
  · intro hle
    exact ⟨_, (exists_unique_posSimilarSqrt_and_parallelSumGen_eq hA hB hH hle).2.2.2.2⟩
  · rintro ⟨C, hC⟩
    rw [ContinuousLinearMap.le_def, isPositive_def']
    refine ⟨hH.isSelfAdjoint.sub (isSelfAdjoint_parallelSum hA hB), fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg,
      ← hC, inner_re_symm x (parallelSumGen A B C x), re_inner_parallelSumGen_apply_eq,
      inner_re_symm (A (C x)) (C x), inner_re_symm (B (x - C x)) (x - C x)]
    exact re_inner_parallelSum_le_add hA hB x (C x) (x - C x) (add_sub_cancel (C x) x)

end GeneratorTheorems

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-commuting `2 × 2` joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` satisfying all
hypotheses and conclusions of the generator characterization simultaneously. -/
theorem exists_parallelSumGen_witness_noncomm_finTwo :
    ∃ A B H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ IsStrictlyPositive H ∧
        A ∘L B ≠ B ∘L A ∧ ContinuousLinearMap.parallelSum A B ≤ H ∧
        ∃ C, parallelSumGen A B C = H := by
  obtain ⟨A, B, hA, hB, hnc, -, h2le, -⟩ := exists_parallelSum_noncomm_finTwo
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • (A + B)
  have hH : IsStrictlyPositive H :=
    isStrictlyPositive_real_smul (by norm_num) (isStrictlyPositive_add hA hB)
  have hle : ContinuousLinearMap.parallelSum A B ≤ H := by
    have hs := real_smul_le_real_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) h2le
    rwa [smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at hs
  exact ⟨A, B, H, hA, hB, hH, hnc, hle,
    (parallelSum_le_iff_exists_parallelSumGen_eq_of_isStrictlyPositive hA hB hH).mp hle⟩

/-- Infinite-dimensional joint non-vacuity witness on `ℓ²(ℕ, ℂ)` (`1 + D`, `2 • 1 + D`, and
`(1 / 4) • (A + B)`) satisfying all hypotheses and conclusions of the generator characterization
simultaneously. -/
theorem exists_parallelSumGen_witness_l2 :
    ∃ A B H : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ IsStrictlyPositive H ∧
        A ≠ B ∧ ContinuousLinearMap.parallelSum A B ≤ H ∧
        ∃ C, parallelSumGen A B C = H := by
  obtain ⟨A, B, hA, hB, hne, -, -, h2le, -⟩ := exists_l2_parallelSum_witness
  let H : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := (1 / 4 : ℝ) • (A + B)
  have hH : IsStrictlyPositive H :=
    isStrictlyPositive_real_smul (by norm_num) (isStrictlyPositive_add hA hB)
  have hle : ContinuousLinearMap.parallelSum A B ≤ H := by
    have hs := real_smul_le_real_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) h2le
    rwa [smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at hs
  exact ⟨A, B, H, hA, hB, hH, hne, hle,
    (parallelSum_le_iff_exists_parallelSumGen_eq_of_isStrictlyPositive hA hB hH).mp hle⟩

end NonVacuityWitnesses

/-! ### Matrix Variational Principle, Generator Inequality, and Range Characterization -/

namespace Matrices

open Matrix

section MatrixVariational

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Matrix Anderson–Duffin variational inequality on `EuclideanSpace 𝕜 n`:
`re ⟪(A : B) x, x⟫ ≤ re ⟪A η, η⟫ + re ⟪B (x - η), x - η⟫`. -/
theorem re_inner_parallelSum_le_variational {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (x η : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪(Matrix.parallelSum A B).toEuclideanLin x, x⟫_𝕜 ≤
      RCLike.re ⟪A.toEuclideanLin η, η⟫_𝕜 +
        RCLike.re ⟪B.toEuclideanLin (x - η), x - η⟫_𝕜 := by
  have hAe := (toEuclideanCLM_isStrictlyPositive_iff A).mpr hA
  have hBe := (toEuclideanCLM_isStrictlyPositive_iff B).mpr hB
  have hvar :=
    Papers.arxiv_2107_07935.re_inner_parallelSum_le_variationalFunctional hAe hBe x η
  rw [Papers.arxiv_2107_07935.variationalFunctional_def, ← toEuclideanCLM_parallelSum A B]
    at hvar
  simpa only [toEuclideanCLM_apply] using hvar

/-- `IsLeast` formulation of the matrix variational principle on `EuclideanSpace 𝕜 n`. -/
theorem isLeast_variational {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (x : EuclideanSpace 𝕜 n) :
    IsLeast
      (Set.range fun η : EuclideanSpace 𝕜 n ↦
        RCLike.re ⟪A.toEuclideanLin η, η⟫_𝕜 + RCLike.re ⟪B.toEuclideanLin (x - η), x - η⟫_𝕜)
      (RCLike.re ⟪(Matrix.parallelSum A B).toEuclideanLin x, x⟫_𝕜) := by
  have hAe := (toEuclideanCLM_isStrictlyPositive_iff A).mpr hA
  have hBe := (toEuclideanCLM_isStrictlyPositive_iff B).mpr hB
  obtain ⟨⟨η₀, hη₀⟩, -⟩ :=
    Papers.arxiv_2107_07935.isLeast_variationalFunctional hAe hBe x
  refine ⟨⟨η₀, ?_⟩, ?_⟩
  · have h0 := hη₀
    rw [Papers.arxiv_2107_07935.variationalFunctional_def, ← toEuclideanCLM_parallelSum A B]
      at h0
    simpa only [toEuclideanCLM_apply] using h0
  · rintro _ ⟨η, rfl⟩
    exact re_inner_parallelSum_le_variational hA hB x η

/-- **Matrix generator of operator inequalities**: for positive definite matrices `A, B` and an
arbitrary square matrix `C`, `Matrix.parallelSum A B ≤ Matrices.parallelSumGen A B C`. -/
theorem parallelSum_le_parallelSumGen {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (C : Matrix n n 𝕜) : Matrix.parallelSum A B ≤ Matrices.parallelSumGen A B C := by
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_parallelSum, toEuclideanCLM_parallelSumGen]
  exact Papers.arxiv_2107_07935.parallelSum_le_parallelSumGen
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB) (toEuclideanCLM (𝕜 := 𝕜) C)

/-- **Matrix range characterization**: for positive definite matrices `A, B` and an arbitrary
matrix `H`, `Matrix.parallelSum A B ≤ H ↔ ∃ C, Matrices.parallelSumGen A B C = H`. -/
theorem parallelSum_le_iff_exists_parallelSumGen_eq {A B H : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.parallelSum A B ≤ H ↔ ∃ C : Matrix n n 𝕜, Matrices.parallelSumGen A B C = H := by
  constructor
  · intro hle
    have hAe := (toEuclideanCLM_isStrictlyPositive_iff A).mpr hA
    have hBe := (toEuclideanCLM_isStrictlyPositive_iff B).mpr hB
    have hle' : ContinuousLinearMap.parallelSum (toEuclideanCLM (𝕜 := 𝕜) A)
        (toEuclideanCLM (𝕜 := 𝕜) B) ≤ toEuclideanCLM (𝕜 := 𝕜) H := by
      rw [← toEuclideanCLM_parallelSum, toEuclideanCLM_le_iff]
      exact hle
    obtain ⟨C_op, hC_op⟩ :=
      (Papers.arxiv_2107_07935.parallelSum_le_iff_exists_parallelSumGen_eq hAe hBe).mp hle'
    refine ⟨(toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm C_op, ?_⟩
    refine EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := 𝕜)) ?_
    rw [toEuclideanCLM_parallelSumGen, StarAlgEquiv.apply_symm_apply]
    exact hC_op
  · rintro ⟨C, rfl⟩
    exact Matrices.parallelSum_le_parallelSumGen hA hB C

/-- Positive-definite `H` version of the matrix generator range characterization: for positive
definite `A, B, H`, `Matrix.parallelSum A B ≤ H ↔ ∃ C, Matrices.parallelSumGen A B C = H`. -/
theorem parallelSum_le_iff_exists_parallelSumGen_eq_of_posDef {A B H : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (hH : H.PosDef) :
    Matrix.parallelSum A B ≤ H ↔ ∃ C : Matrix n n 𝕜, Matrices.parallelSumGen A B C = H := by
  have hAe := (toEuclideanCLM_isStrictlyPositive_iff A).mpr hA
  have hBe := (toEuclideanCLM_isStrictlyPositive_iff B).mpr hB
  have hHe := (toEuclideanCLM_isStrictlyPositive_iff H).mpr hH
  rw [← toEuclideanCLM_le_iff (Matrix.parallelSum A B) H, toEuclideanCLM_parallelSum,
    Papers.arxiv_2107_07935.parallelSum_le_iff_exists_parallelSumGen_eq_of_isStrictlyPositive
      hAe hBe hHe]
  constructor
  · rintro ⟨C_op, hC_op⟩
    refine ⟨(toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm C_op, ?_⟩
    refine EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := 𝕜)) ?_
    rw [toEuclideanCLM_parallelSumGen, StarAlgEquiv.apply_symm_apply]
    exact hC_op
  · rintro ⟨C, hC⟩
    refine ⟨toEuclideanCLM (𝕜 := 𝕜) C, ?_⟩
    rw [← toEuclideanCLM_parallelSumGen, hC]

end MatrixVariational

end Matrices

end Papers.arxiv_2107_07935
