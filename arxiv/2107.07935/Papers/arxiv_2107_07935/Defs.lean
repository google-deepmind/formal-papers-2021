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

public import PaperLib.Analysis.InnerProductSpace.ParallelSum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shared Definitions and Calculus Rules for Hansen's Parallel-Sum Inequalities

Foundational operator and matrix definitions, algebraic expansions, matrix-to-operator transfer
identities, and Fréchet differentiation rules for quadratic forms supporting the formalization of
Frank Hansen, *"A note on the parallel sum"* (`arXiv:2107.07935`, revised November 16, 2021 /
`arXiv:2107.07935v3`):

1. **Quadratic generator operator `parallelSumGen`**:
   `F(C) = C† ∘L A ∘L C + (1 - C†) ∘L B ∘L (1 - C)` on bounded Hilbert-space operators
   (`Papers.arxiv_2107_07935.parallelSumGen`) and square matrices
   (`Papers.arxiv_2107_07935.Matrices.parallelSumGen`).
2. **Harmonic and power means (`harmonicMean`, `powerMean`)**:
   `H_2(A, B) = 2 (A : B)` and `M_p(A, B) = ((A ^ p + B ^ p) / 2) ^ p⁻¹` on bounded Hilbert-space
   operators and matrices, together with positivity, symmetry, self-evaluation, and
   `Matrix.toEuclideanCLM` intertwining lemmas.
3. **Variational objective & quadratic-form Fréchet derivatives**:
   `Papers.arxiv_2107_07935.variationalFunctional A B x ξ = re ⟪A ξ, ξ⟫ + re ⟪B (x - ξ), x - ξ⟫`
   and exact real Fréchet derivatives of `y ↦ re ⟪A y, y⟫`, both in full generality
   (`re ⟪(A + A†) x, ξ⟫`) and for self-adjoint `A` (`2 * re ⟪A x, ξ⟫`).

## Main declarations

* `Papers.arxiv_2107_07935.parallelSumGen`, `Papers.arxiv_2107_07935.parallelSumGen_def`,
  `Papers.arxiv_2107_07935.parallelSumGen_eq_adjoint_one_sub`,
  `Papers.arxiv_2107_07935.parallelSumGen_eq_expand`,
  `Papers.arxiv_2107_07935.isSelfAdjoint_parallelSumGen`,
  `Papers.arxiv_2107_07935.parallelSumGen_nonneg`,
  `Papers.arxiv_2107_07935.re_inner_parallelSumGen_eq`,
  `Papers.arxiv_2107_07935.Matrices.parallelSumGen`,
  `Papers.arxiv_2107_07935.Matrices.toEuclideanCLM_parallelSumGen`.
* `Papers.arxiv_2107_07935.harmonicMean`, `Papers.arxiv_2107_07935.harmonicMean_eq_two_smul`,
  `Papers.arxiv_2107_07935.harmonicMean_eq_ringInverse_half_add`,
  `Papers.arxiv_2107_07935.harmonicMean_comm`,
  `Papers.arxiv_2107_07935.isStrictlyPositive_harmonicMean`,
  `Papers.arxiv_2107_07935.harmonicMean_self`, `Papers.arxiv_2107_07935.harmonicMean_mono`,
  `Papers.arxiv_2107_07935.Matrices.harmonicMean`,
  `Papers.arxiv_2107_07935.Matrices.toEuclideanCLM_harmonicMean`.
* `Papers.arxiv_2107_07935.powerMean`, `Papers.arxiv_2107_07935.powerMean_one`,
  `Papers.arxiv_2107_07935.powerMean_half`, `Papers.arxiv_2107_07935.powerMean_self`,
  `Papers.arxiv_2107_07935.isStrictlyPositive_powerMean`,
  `Papers.arxiv_2107_07935.Matrices.powerMean`,
  `Papers.arxiv_2107_07935.Matrices.toEuclideanCLM_powerMean`.
* `Papers.arxiv_2107_07935.hasFDerivAt_re_inner_self`,
  `Papers.arxiv_2107_07935.hasFDerivAt_re_inner_self_of_isSelfAdjoint`,
  `Papers.arxiv_2107_07935.hasDerivAt_re_inner_add_smul_of_isSelfAdjoint`,
  `Papers.arxiv_2107_07935.variationalFunctional`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.07935`):
* `main.tex:94, 194`: `Papers.arxiv_2107_07935.parallelSumGen`,
  `Papers.arxiv_2107_07935.Matrices.parallelSumGen`.
* `main.tex:100-110`: `Papers.arxiv_2107_07935.hasFDerivAt_re_inner_self`,
  `Papers.arxiv_2107_07935.hasFDerivAt_re_inner_self_of_isSelfAdjoint`,
  `Papers.arxiv_2107_07935.hasDerivAt_re_inner_add_smul_of_isSelfAdjoint`.
* `main.tex:113-115`: `Papers.arxiv_2107_07935.variationalFunctional`.
* `main.tex:162, 345-367`: `Papers.arxiv_2107_07935.harmonicMean`,
  `Papers.arxiv_2107_07935.Matrices.harmonicMean`.
* `\label{definition of the power mean}` (`main.tex:374-377`, Eq. (7)):
  `Papers.arxiv_2107_07935.powerMean`, `Papers.arxiv_2107_07935.Matrices.powerMean`.

## Formalization Notes

* **Quadratic-form derivative (`main.tex:102`)**: the displayed formula `2 * re ⟪A x, ξ⟫` leaves
  `IsSelfAdjoint A` tacit. The unrestricted derivative in `hasFDerivAt_re_inner_self` is
  `re ⟪(A + adjoint A) x, ξ⟫`, and `hasFDerivAt_re_inner_self_of_isSelfAdjoint` /
  `hasDerivAt_re_inner_add_smul_of_isSelfAdjoint` supply the self-adjoint specialization
  (contrasted without self-adjointness by `skewFinTwo_fderiv_ne_two_re_inner` in
  `Counterexamples.lean` and documented in `README.md#formalization-notes`).
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2107_07935

open ContinuousLinearMap

/-! ### Quadratic Generator `F(C) = C† A C + (1 - C†) B (1 - C)` -/

section ParallelSumGen

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The quadratic operator-inequality generator
`F(C) = C† ∘L A ∘L C + (1 - C†) ∘L B ∘L (1 - C)`. -/
def parallelSumGen (A B C : E →L[𝕜] E) : E →L[𝕜] E :=
  adjoint C ∘L A ∘L C + (1 - adjoint C) ∘L B ∘L (1 - C)

/-- Definitional expansion of `parallelSumGen`. -/
lemma parallelSumGen_def (A B C : E →L[𝕜] E) :
    parallelSumGen A B C = adjoint C ∘L A ∘L C + (1 - adjoint C) ∘L B ∘L (1 - C) := rfl

/-- Variant of `parallelSumGen_def` writing `1 - adjoint C` as `adjoint (1 - C)`. -/
theorem parallelSumGen_eq_adjoint_one_sub (A B C : E →L[𝕜] E) :
    parallelSumGen A B C = adjoint C ∘L A ∘L C + adjoint (1 - C) ∘L B ∘L (1 - C) := by
  rw [parallelSumGen_def, map_sub, adjoint_one]

/-- Algebraic expansion `F(C) = C† (A + B) C + B - C† B - B C`. -/
theorem parallelSumGen_eq_expand (A B C : E →L[𝕜] E) :
    parallelSumGen A B C =
      adjoint C ∘L (A + B) ∘L C + B - adjoint C ∘L B - B ∘L C := by
  rw [parallelSumGen_def]
  change adjoint C * (A * C) + (1 - adjoint C) * (B * (1 - C)) =
    adjoint C * ((A + B) * C) + B - adjoint C * B - B * C
  noncomm_ring

@[simp, grind =]
theorem parallelSumGen_zero_args (C : E →L[𝕜] E) :
    parallelSumGen (0 : E →L[𝕜] E) 0 C = 0 := by
  simp [parallelSumGen_def]

@[simp, grind =]
theorem parallelSumGen_zero (A B : E →L[𝕜] E) :
    parallelSumGen A B (0 : E →L[𝕜] E) = B := by
  rw [parallelSumGen_def, map_zero, zero_comp, sub_zero, zero_add]
  change (1 : E →L[𝕜] E) * B * 1 = B
  rw [one_mul, mul_one]

@[simp, grind =]
theorem parallelSumGen_one (A B : E →L[𝕜] E) :
    parallelSumGen A B (1 : E →L[𝕜] E) = A := by
  rw [parallelSumGen_def, adjoint_one, sub_self, comp_zero, zero_comp, add_zero]
  change (1 : E →L[𝕜] E) * A * 1 = A
  rw [one_mul, mul_one]

@[simp, grind =]
theorem parallelSumGen_one_sub (A B C : E →L[𝕜] E) :
    parallelSumGen A B (1 - C) = parallelSumGen B A C := by
  rw [parallelSumGen_def, parallelSumGen_def, map_sub, adjoint_one, sub_sub_cancel,
    sub_sub_cancel, add_comm]

/-- Self-adjointness of `parallelSumGen A B C` whenever `A` and `B` are self-adjoint. -/
theorem isSelfAdjoint_parallelSumGen {A B : E →L[𝕜] E} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (C : E →L[𝕜] E) :
    IsSelfAdjoint (parallelSumGen A B C) := by
  rw [parallelSumGen_eq_adjoint_one_sub, isSelfAdjoint_iff']
  simp only [map_add, adjoint_comp, adjoint_adjoint, hA.adjoint_eq, hB.adjoint_eq, comp_assoc]

private lemma nonneg_adjoint_comp_self {M T : E →L[𝕜] E} (hM : 0 ≤ M) :
    0 ≤ adjoint T ∘L M ∘L T := by
  have hMp := nonneg_iff_isPositive.mp hM
  have hsa : IsSelfAdjoint (adjoint T ∘L M ∘L T) := by
    rw [isSelfAdjoint_iff']
    simp only [adjoint_comp, adjoint_adjoint, hMp.isSelfAdjoint.adjoint_eq, comp_assoc]
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨hsa, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, inner_re_symm, comp_apply, comp_apply, adjoint_inner_right]
  exact hMp.re_inner_nonneg_right (T x)

/-- Positive semidefiniteness of `parallelSumGen A B C` when `0 ≤ A` and `0 ≤ B`. -/
theorem parallelSumGen_nonneg {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (C : E →L[𝕜] E) : 0 ≤ parallelSumGen A B C := by
  rw [parallelSumGen_eq_adjoint_one_sub]
  exact add_nonneg (nonneg_adjoint_comp_self hA) (nonneg_adjoint_comp_self hB)

/-- Quadratic form identity for `parallelSumGen A B C` with vector on the left. -/
@[simp, grind =]
theorem re_inner_parallelSumGen_eq (A B C : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪x, parallelSumGen A B C x⟫_𝕜 =
      RCLike.re ⟪C x, A (C x)⟫_𝕜 + RCLike.re ⟪x - C x, B (x - C x)⟫_𝕜 := by
  rw [parallelSumGen_eq_adjoint_one_sub, add_apply, inner_add_right, map_add]
  simp only [comp_apply, adjoint_inner_right, sub_apply, one_apply_eq_self]

/-- Quadratic form identity for `parallelSumGen A B C` with operator on the left. -/
theorem re_inner_parallelSumGen_apply_eq (A B C : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪parallelSumGen A B C x, x⟫_𝕜 =
      RCLike.re ⟪A (C x), C x⟫_𝕜 + RCLike.re ⟪B (x - C x), x - C x⟫_𝕜 := by
  rw [inner_re_symm, re_inner_parallelSumGen_eq, inner_re_symm (A (C x)),
    inner_re_symm (B (x - C x))]

end ParallelSumGen

/-! ### Operator Harmonic Mean `H_2(A, B) = 2 (A : B)` -/

section HarmonicMean

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The operator harmonic mean `H_2(A, B) = 2 (A : B)` of two bounded operators. -/
def harmonicMean (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  ((2 : ℝ) : 𝕜) • ContinuousLinearMap.parallelSum A B

/-- Definitional expansion of `harmonicMean`. -/
lemma harmonicMean_def (A B : E →L[𝕜] E) :
    harmonicMean A B = ((2 : ℝ) : 𝕜) • ContinuousLinearMap.parallelSum A B := rfl

@[simp, grind =]
theorem harmonicMean_zero_left (B : E →L[𝕜] E) :
    harmonicMean (0 : E →L[𝕜] E) B = 0 := by
  simp [harmonicMean_def]

@[simp, grind =]
theorem harmonicMean_zero_right (A : E →L[𝕜] E) :
    harmonicMean A (0 : E →L[𝕜] E) = 0 := by
  simp [harmonicMean_def]

/-- Commutativity of `harmonicMean` on strictly positive operators. -/
theorem harmonicMean_comm [CompleteSpace E] {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean A B = harmonicMean B A := by
  rw [harmonicMean_def, parallelSum_comm hA hB, harmonicMean_def]

section HarmonicMeanAlgebra

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Over a real-compatible operator algebra, `harmonicMean A B = (2 : ℝ) • parallelSum A B`. -/
@[simp]
theorem harmonicMean_eq_two_smul (A B : E →L[𝕜] E) :
    harmonicMean A B = (2 : ℝ) • ContinuousLinearMap.parallelSum A B := by
  rw [harmonicMean_def, ← real_smul_eq_coe_smul]

/-- Real homogeneity of the harmonic mean: `H_2(c • A, c • B) = c • H_2(A, B)`. -/
theorem harmonicMean_real_smul (c : ℝ) (A B : E →L[𝕜] E) :
    harmonicMean (c • A) (c • B) = c • harmonicMean A B := by
  rw [harmonicMean_eq_two_smul, harmonicMean_eq_two_smul, parallelSum_real_smul, smul_comm]

variable [CompleteSpace E]

/-- Reciprocal representation `H_2(A, B) = ((A⁻¹ + B⁻¹) / 2)⁻¹` for strictly positive `A, B`. -/
theorem harmonicMean_eq_ringInverse_half_add {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean A B = Ring.inverse ((1 / 2 : ℝ) • (Ring.inverse A + Ring.inverse B)) := by
  rw [harmonicMean_eq_two_smul, parallelSum_eq_ringInverse_add hA hB]
  have hhalf : Ring.inverse ((1 / 2 : ℝ) • (Ring.inverse A + Ring.inverse B)) =
      (2 : ℝ) • Ring.inverse (Ring.inverse A + Ring.inverse B) := by
    let T := Ring.inverse A + Ring.inverse B
    have hT : IsUnit T := (isStrictlyPositive_ringInverse_add_ringInverse hA hB).isUnit
    let u : (E →L[𝕜] E)ˣ :=
      { val := (1 / 2 : ℝ) • T
        inv := (2 : ℝ) • Ring.inverse T
        val_inv := by
          rw [real_smul_eq_coe_smul, real_smul_eq_coe_smul, smul_mul_smul_comm,
            ← RCLike.ofReal_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, RCLike.ofReal_one,
            one_smul, Ring.mul_inverse_cancel T hT]
        inv_val := by
          rw [real_smul_eq_coe_smul, real_smul_eq_coe_smul, smul_mul_smul_comm,
            ← RCLike.ofReal_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, RCLike.ofReal_one,
            one_smul, Ring.inverse_mul_cancel T hT] }
    exact Ring.inverse_unit u
  exact hhalf.symm

/-- Strict positivity of `harmonicMean A B` for strictly positive `A, B`. -/
theorem isStrictlyPositive_harmonicMean {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive (harmonicMean A B) := by
  rw [harmonicMean_eq_two_smul]
  exact isStrictlyPositive_real_smul (by norm_num) (isStrictlyPositive_parallelSum hA hB)

/-- Positive semidefiniteness of `harmonicMean A B` for strictly positive `A, B`. -/
theorem harmonicMean_nonneg {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    0 ≤ harmonicMean A B :=
  (isStrictlyPositive_harmonicMean hA hB).nonneg

/-- Self-adjointness of `harmonicMean A B` for strictly positive `A, B`. -/
theorem isSelfAdjoint_harmonicMean {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    IsSelfAdjoint (harmonicMean A B) :=
  (isStrictlyPositive_harmonicMean hA hB).isSelfAdjoint

/-- Self-idempotence of `harmonicMean`: `H_2(A, A) = A` for strictly positive `A`. -/
theorem harmonicMean_self {A : E →L[𝕜] E} (hA : IsStrictlyPositive A) :
    harmonicMean A A = A := by
  rw [harmonicMean_eq_two_smul, parallelSum_self hA, smul_smul]
  norm_num

/-- Loewner monotonicity of `harmonicMean` on strictly positive operators. -/
theorem harmonicMean_mono {A₁ A₂ B₁ B₂ : E →L[𝕜] E}
    (hA₁ : IsStrictlyPositive A₁) (hB₁ : IsStrictlyPositive B₁)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    harmonicMean A₁ B₁ ≤ harmonicMean A₂ B₂ := by
  rw [harmonicMean_eq_two_smul, harmonicMean_eq_two_smul]
  exact real_smul_le_real_smul (by norm_num) (parallelSum_mono hA₁ hB₁ hA hB)

/-- Harmonic–arithmetic mean inequality `H_2(A, B) ≤ (A + B) / 2`. -/
theorem harmonicMean_le_arithmeticMean {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean A B ≤ (1 / 2 : ℝ) • (A + B) := by
  rw [harmonicMean_eq_two_smul]
  exact two_smul_parallelSum_le_half_smul_add hA hB

end HarmonicMeanAlgebra

end HarmonicMean

/-! ### Operator Power Mean `M_p(A, B) = ((A ^ p + B ^ p) / 2) ^ p⁻¹` -/

section PowerMean

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- The operator power mean `M_p(A, B) = ((A ^ p + B ^ p) / 2) ^ p⁻¹`. Intended primarily for
strictly positive or positive semidefinite operators with `p > 0` (since `0⁻¹ = 0` in `ℝ`). -/
def powerMean (A B : E →L[𝕜] E) (p : ℝ) : E →L[𝕜] E :=
  ((1 / 2 : ℝ) • (A ^ p + B ^ p)) ^ p⁻¹

/-- Definitional expansion of `powerMean`. -/
lemma powerMean_def (A B : E →L[𝕜] E) (p : ℝ) :
    powerMean A B p = ((1 / 2 : ℝ) • (A ^ p + B ^ p)) ^ p⁻¹ := rfl

/-- Symmetry of the operator power mean: `M_p(A, B) = M_p(B, A)`. -/
theorem powerMean_comm (A B : E →L[𝕜] E) (p : ℝ) :
    powerMean A B p = powerMean B A p := by
  rw [powerMean_def, add_comm, powerMean_def]

/-- Positive semidefiniteness of `powerMean A B p` for all `A, B` and `p : ℝ`. -/
@[simp]
theorem powerMean_nonneg (A B : E →L[𝕜] E) (p : ℝ) :
    0 ≤ powerMean A B p :=
  CFC.rpow_nonneg

/-- Strict positivity of `powerMean A B p` for strictly positive `A, B` and `p : ℝ`. -/
theorem isStrictlyPositive_powerMean {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (p : ℝ) :
    IsStrictlyPositive (powerMean A B p) := by
  rw [powerMean_def]
  have hsum : IsStrictlyPositive ((1 / 2 : ℝ) • (A ^ p + B ^ p)) :=
    isStrictlyPositive_real_smul (by norm_num)
      (isStrictlyPositive_add (IsStrictlyPositive.rpow A p hA) (IsStrictlyPositive.rpow B p hB))
  exact IsStrictlyPositive.rpow ((1 / 2 : ℝ) • (A ^ p + B ^ p)) p⁻¹ hsum

/-- At `p = 1`, `powerMean A B 1` equals the arithmetic mean `(A + B) / 2` for `0 ≤ A, B`. -/
theorem powerMean_one {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    powerMean A B 1 = (1 / 2 : ℝ) • (A + B) := by
  rw [powerMean_def, inv_one, CFC.rpow_one A hA, CFC.rpow_one B hB,
    CFC.rpow_one _ (real_smul_nonneg_of_nonneg (by norm_num) (add_nonneg hA hB))]

/-- At `p = 1 / 2`, `powerMean A B (1 / 2)` is the square of `(A ^ (1 / 2) + B ^ (1 / 2)) / 2`. -/
theorem powerMean_half (A B : E →L[𝕜] E) :
    powerMean A B (1 / 2) =
      ((1 / 2 : ℝ) • (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ))) ^ (2 : ℝ) := by
  rw [powerMean_def]
  norm_num

/-- Composition form of `powerMean A B (1 / 2)` as the square of
`((1 / 2 : ℝ) • (A ^ (1 / 2) + B ^ (1 / 2)))`. -/
theorem powerMean_half_eq_comp (A B : E →L[𝕜] E) :
    powerMean A B (1 / 2) =
      ((1 / 2 : ℝ) • (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ))) ∘L
        ((1 / 2 : ℝ) • (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ))) := by
  have hhalf : 0 ≤ (1 / 2 : ℝ) • (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ)) :=
    real_smul_nonneg_of_nonneg (by norm_num) (add_nonneg CFC.rpow_nonneg CFC.rpow_nonneg)
  rw [powerMean_half]
  change ((1 / 2 : ℝ) • (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ))) ^ ((2 : ℕ) : ℝ) =
    ((1 / 2 : ℝ) • (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ))) *
      ((1 / 2 : ℝ) • (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ)))
  rw [CFC.rpow_natCast _ 2 hhalf, sq]

/-- Idempotence `powerMean A A p = A` for `0 ≤ A` and `0 < p`. -/
theorem powerMean_self {A : E →L[𝕜] E} (hA : 0 ≤ A) {p : ℝ} (hp : 0 < p) :
    powerMean A A p = A := by
  have hsum : (1 / 2 : ℝ) • (A ^ p + A ^ p) = A ^ p := by
    rw [← two_smul ℝ (A ^ p), smul_smul]
    norm_num
  rw [powerMean_def, hsum, CFC.rpow_rpow_of_exponent_nonneg A p p⁻¹ hp.le (inv_pos.mpr hp).le hA,
    mul_inv_cancel₀ hp.ne', CFC.rpow_one A hA]

/-- Idempotence `powerMean A A p = A` for strictly positive `A` and any `p ≠ 0`. -/
theorem powerMean_self_of_isStrictlyPositive {A : E →L[𝕜] E} (hA : IsStrictlyPositive A)
    {p : ℝ} (hp : p ≠ 0) :
    powerMean A A p = A := by
  have hsum : (1 / 2 : ℝ) • (A ^ p + A ^ p) = A ^ p := by
    rw [← two_smul ℝ (A ^ p), smul_smul]
    norm_num
  rw [powerMean_def, hsum, CFC.rpow_rpow_inv A p hp hA]

end PowerMean

/-! ### Variational Objective and Quadratic-Form Fréchet Derivatives -/

section VariationalFunctional

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Hansen's variational objective `f(ξ) = re ⟪A ξ, ξ⟫ + re ⟪B (x - ξ), x - ξ⟫` for fixed
operators `A, B` and target vector `x`. -/
def variationalFunctional (A B : E →L[𝕜] E) (x ξ : E) : ℝ :=
  RCLike.re ⟪A ξ, ξ⟫_𝕜 + RCLike.re ⟪B (x - ξ), x - ξ⟫_𝕜

/-- Definitional expansion of `variationalFunctional`. -/
lemma variationalFunctional_def (A B : E →L[𝕜] E) (x ξ : E) :
    variationalFunctional A B x ξ = RCLike.re ⟪A ξ, ξ⟫_𝕜 + RCLike.re ⟪B (x - ξ), x - ξ⟫_𝕜 := rfl

end VariationalFunctional

section QuadraticCalculus

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- Exact Fréchet derivative of the real quadratic form `y ↦ re ⟪A y, y⟫` for an arbitrary
bounded linear operator `A` on a Hilbert space over `RCLike 𝕜`:
`D_x (y ↦ re ⟪A y, y⟫) ξ = re ⟪(A + A†) x, ξ⟫`. -/
theorem hasFDerivAt_re_inner_self (A : E →L[𝕜] E) (x : E) :
    HasFDerivAt (fun y : E ↦ RCLike.re ⟪A y, y⟫_𝕜)
      (RCLike.reCLM.comp ((innerSL 𝕜 (A x + adjoint A x)).restrictScalars ℝ)) x := by
  have h1 := RCLike.reCLM.hasFDerivAt.comp x
    ((A.restrictScalars ℝ).hasFDerivAt.inner 𝕜 (hasFDerivAt_id x))
  refine h1.congr_fderiv ?_
  ext ξ
  simp only [comp_apply, RCLike.reCLM_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    coe_restrictScalars', id_apply]
  have heval : (innerSL 𝕜 (A x + adjoint A x)) ξ = ⟪A x, ξ⟫_𝕜 + ⟪adjoint A x, ξ⟫_𝕜 := by
    change ⟪A x + adjoint A x, ξ⟫_𝕜 = _
    exact inner_add_left _ _ _
  rw [heval, map_add, map_add]
  change RCLike.re ⟪A x, ξ⟫_𝕜 + RCLike.re ⟪A ξ, x⟫_𝕜 =
    RCLike.re ⟪A x, ξ⟫_𝕜 + RCLike.re ⟪adjoint A x, ξ⟫_𝕜
  rw [adjoint_inner_left, inner_re_symm (x := A ξ) (y := x)]

/-- Fréchet derivative of `y ↦ re ⟪A y, y⟫` for a self-adjoint operator `A`:
`D_x (y ↦ re ⟪A y, y⟫) ξ = 2 * re ⟪A x, ξ⟫`. -/
theorem hasFDerivAt_re_inner_self_of_isSelfAdjoint {A : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (x : E) :
    HasFDerivAt (fun y : E ↦ RCLike.re ⟪A y, y⟫_𝕜)
      ((2 : ℝ) • (RCLike.reCLM.comp ((innerSL 𝕜 (A x)).restrictScalars ℝ))) x := by
  have h := hasFDerivAt_re_inner_self A x
  have hadj : adjoint A = A := hA.adjoint_eq
  refine h.congr_fderiv ?_
  ext ξ
  simp [hadj, two_smul]

/-- Directional derivative along `ε ↦ x + ε • ξ` at `ε = 0` for self-adjoint `A`:
`d/dε|_{ε=0} re ⟪A (x + ε • ξ), x + ε • ξ⟫ = 2 * re ⟪A x, ξ⟫`. -/
theorem hasDerivAt_re_inner_add_smul_of_isSelfAdjoint {A : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (x ξ : E) :
    HasDerivAt (fun ε : ℝ ↦ RCLike.re ⟪A (x + ε • ξ), x + ε • ξ⟫_𝕜)
      (2 * RCLike.re ⟪A x, ξ⟫_𝕜) 0 := by
  have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • ξ) ξ 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
  have hcomp := (hasFDerivAt_re_inner_self_of_isSelfAdjoint hA (x + (0 : ℝ) • ξ)).comp_hasDerivAt
    0 hline
  change HasDerivAt (fun ε : ℝ ↦ RCLike.re ⟪A (x + ε • ξ), x + ε • ξ⟫_𝕜) _ 0 at hcomp
  refine hcomp.congr_deriv ?_
  simp only [zero_smul, add_zero, smul_apply, smul_eq_mul, comp_apply, RCLike.reCLM_apply,
    coe_restrictScalars']
  rfl

end QuadraticCalculus

/-! ### Matrix Counterparts and `toEuclideanCLM` Bridges -/

namespace Matrices

open Matrix

section MatrixDefs

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- Matrix quadratic inequality generator `F(C) = Cᴴ A C + (1 - Cᴴ) B (1 - C)`. -/
def parallelSumGen [Ring R] [StarRing R] (A B C : Matrix n n R) : Matrix n n R :=
  Cᴴ * A * C + (1 - Cᴴ) * B * (1 - C)

/-- Definitional expansion of `Matrices.parallelSumGen`. -/
lemma parallelSumGen_def [Ring R] [StarRing R] (A B C : Matrix n n R) :
    Matrices.parallelSumGen A B C = Cᴴ * A * C + (1 - Cᴴ) * B * (1 - C) := rfl

@[simp, grind =]
lemma parallelSumGen_zero [Ring R] [StarRing R] (A B : Matrix n n R) :
    Matrices.parallelSumGen A B (0 : Matrix n n R) = B := by
  simp [parallelSumGen_def]

@[simp, grind =]
lemma parallelSumGen_one [Ring R] [StarRing R] (A B : Matrix n n R) :
    Matrices.parallelSumGen A B (1 : Matrix n n R) = A := by
  simp [parallelSumGen_def]

/-- Matrix harmonic mean `H_2(A, B) = 2 (A : B)`. -/
def harmonicMean {𝕜 : Type*} [RCLike 𝕜] (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (2 : ℝ) • Matrix.parallelSum A B

/-- Definitional expansion of `Matrices.harmonicMean`. -/
lemma harmonicMean_def {𝕜 : Type*} [RCLike 𝕜] (A B : Matrix n n 𝕜) :
    Matrices.harmonicMean A B = (2 : ℝ) • Matrix.parallelSum A B := rfl

@[simp, grind =]
theorem harmonicMean_zero_left {𝕜 : Type*} [RCLike 𝕜] (B : Matrix n n 𝕜) :
    Matrices.harmonicMean (0 : Matrix n n 𝕜) B = 0 := by
  simp [harmonicMean_def]

@[simp, grind =]
theorem harmonicMean_zero_right {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) :
    Matrices.harmonicMean A (0 : Matrix n n 𝕜) = 0 := by
  simp [harmonicMean_def]

/-- Matrix power mean `M_p(A, B) = ((A ^ p + B ^ p) / 2) ^ p⁻¹` via CFC powers. -/
def powerMean {𝕜 : Type*} [RCLike 𝕜] (A B : Matrix n n 𝕜) (p : ℝ) : Matrix n n 𝕜 :=
  ((1 / 2 : ℝ) • (A ^ p + B ^ p)) ^ p⁻¹

/-- Definitional expansion of `Matrices.powerMean`. -/
lemma powerMean_def {𝕜 : Type*} [RCLike 𝕜] (A B : Matrix n n 𝕜) (p : ℝ) :
    Matrices.powerMean A B p = ((1 / 2 : ℝ) • (A ^ p + B ^ p)) ^ p⁻¹ := rfl

end MatrixDefs

section EuclideanBridge

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `Matrix.toEuclideanCLM` intertwines `Matrices.parallelSumGen` with operator
`parallelSumGen`. -/
@[simp]
theorem toEuclideanCLM_parallelSumGen (A B C : Matrix n n 𝕜) :
    toEuclideanCLM (𝕜 := 𝕜) (Matrices.parallelSumGen A B C) =
      Papers.arxiv_2107_07935.parallelSumGen (toEuclideanCLM (𝕜 := 𝕜) A)
        (toEuclideanCLM (𝕜 := 𝕜) B) (toEuclideanCLM (𝕜 := 𝕜) C) := by
  have hadj : ∀ M : Matrix n n 𝕜,
      ContinuousLinearMap.adjoint (toEuclideanCLM (𝕜 := 𝕜) M) = toEuclideanCLM (𝕜 := 𝕜) Mᴴ :=
    fun M ↦ (map_star (toEuclideanCLM (n := n) (𝕜 := 𝕜)) M).symm
  rw [Matrices.parallelSumGen_def, Papers.arxiv_2107_07935.parallelSumGen_def]
  simp only [map_add, map_sub, map_one, map_mul, ← hadj]
  rfl

/-- `Matrix.toEuclideanCLM` intertwines `Matrices.harmonicMean` with operator `harmonicMean`. -/
@[simp]
theorem toEuclideanCLM_harmonicMean (A B : Matrix n n 𝕜) :
    toEuclideanCLM (𝕜 := 𝕜) (Matrices.harmonicMean A B) =
      Papers.arxiv_2107_07935.harmonicMean
        (toEuclideanCLM (𝕜 := 𝕜) A) (toEuclideanCLM (𝕜 := 𝕜) B) := by
  let e : Matrix n n 𝕜 ≃⋆ₐ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).restrictScalars ℝ
  rw [Matrices.harmonicMean_def, Papers.arxiv_2107_07935.harmonicMean_eq_two_smul]
  change e ((2 : ℝ) • Matrix.parallelSum A B) =
    (2 : ℝ) • ContinuousLinearMap.parallelSum (e A) (e B)
  rw [map_smul]
  exact congrArg ((2 : ℝ) • ·) (toEuclideanCLM_parallelSum A B)

/-- `Matrix.toEuclideanCLM` intertwines `Matrices.powerMean` on positive definite matrices. -/
theorem toEuclideanCLM_powerMean {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (p : ℝ) :
    toEuclideanCLM (𝕜 := 𝕜) (Matrices.powerMean A B p) =
      Papers.arxiv_2107_07935.powerMean
        (toEuclideanCLM (𝕜 := 𝕜) A) (toEuclideanCLM (𝕜 := 𝕜) B) p := by
  let e : Matrix n n 𝕜 ≃⋆ₐ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).restrictScalars ℝ
  have hAp : (A ^ p).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow A p hA.isStrictlyPositive)
  have hBp : (B ^ p).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow B p hB.isStrictlyPositive)
  have hsum : ((1 / 2 : ℝ) • (A ^ p + B ^ p)).PosDef := (hAp.add hBp).smul (by norm_num)
  rw [Matrices.powerMean_def, Papers.arxiv_2107_07935.powerMean_def,
    ← toEuclideanCLM_rpow hsum p⁻¹]
  change e (((1 / 2 : ℝ) • (A ^ p + B ^ p))) ^ p⁻¹ =
    ((1 / 2 : ℝ) • (toEuclideanCLM (𝕜 := 𝕜) A ^ p + toEuclideanCLM (𝕜 := 𝕜) B ^ p)) ^ p⁻¹
  rw [map_smul, map_add, toEuclideanCLM_rpow hA p, toEuclideanCLM_rpow hB p]
  rfl

end EuclideanBridge

section MatrixMeanProps

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Commutativity of `Matrices.harmonicMean` on positive definite matrices. -/
theorem harmonicMean_comm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    Matrices.harmonicMean A B = Matrices.harmonicMean B A := by
  rw [Matrices.harmonicMean_def, hA.parallelSum_comm hB, Matrices.harmonicMean_def]

/-- `Matrices.harmonicMean A B` is positive definite for positive definite `A, B`. -/
theorem posDef_harmonicMean {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrices.harmonicMean A B).PosDef := by
  rw [Matrices.harmonicMean_def]
  exact (hA.posDef_parallelSum hB).smul (by norm_num)

/-- Self-idempotence `Matrices.harmonicMean A A = A` for positive definite `A`. -/
theorem harmonicMean_self {A : Matrix n n 𝕜} (hA : A.PosDef) :
    Matrices.harmonicMean A A = A := by
  rw [Matrices.harmonicMean_def, hA.parallelSum_self, smul_smul]
  norm_num

/-- `Matrices.powerMean A B p` is positive definite for positive definite `A, B`. -/
theorem posDef_powerMean {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (p : ℝ) :
    (Matrices.powerMean A B p).PosDef := by
  rw [Matrices.powerMean_def]
  have hAp : (A ^ p).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow A p hA.isStrictlyPositive)
  have hBp : (B ^ p).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow B p hB.isStrictlyPositive)
  have hsum : ((1 / 2 : ℝ) • (A ^ p + B ^ p)).PosDef := (hAp.add hBp).smul (by norm_num)
  exact Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.rpow ((1 / 2 : ℝ) • (A ^ p + B ^ p)) p⁻¹ hsum.isStrictlyPositive)

end MatrixMeanProps

end Matrices

end Papers.arxiv_2107_07935
