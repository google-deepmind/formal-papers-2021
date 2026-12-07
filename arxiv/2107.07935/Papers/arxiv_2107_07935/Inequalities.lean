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

import Papers.arxiv_2107_07935.Variational

/-!
# Generated Parallel-Sum Operator Inequalities

Formalization of the parallel-sum operator and matrix inequalities generated from the quadratic
generator `F(C) = C† A C + (1 - C†) B (1 - C)` in Frank Hansen, *"A note on the parallel sum"*
(`arXiv:2107.07935`, revised November 16, 2021 / `arXiv:2107.07935v3`, Section 3, lines 263–343):

1. **Scalar-multiple and stationary generator identities (`main.tex:265-289`)**:
   `parallelSum A B ≤ l ^ 2 • A + (1 - l) ^ 2 • B` for arbitrary real scalars `l` (specializing
   to `parallelSum A B ≤ (1 / 4 : ℝ) • (A + B)` at `l = 1 / 2`), together with the complementary
   splitting `1 - (A + B)⁻¹ B = (A + B)⁻¹ A` and attainment `F((A + B)⁻¹ B) = A : B`.
2. **Generated operator inequalities (`main.tex:292-343`)**:
   * Theorem 3.1(i): orthogonal projection bound `A : B ≤ P A P + (1 - P) B (1 - P)` for any
     `IsStarProjection P` (and `U.starProjection`), reducing at `A = B` to
     `(1 / 2 : ℝ) • A ≤ P A P + (1 - P) A (1 - P)`.
   * Theorem 3.1(ii): inverse-sum conjugate bound `A : B ≤ (A + B)⁻¹ (B A B + A B A) (A + B)⁻¹`,
     reducing to equality `(1 / 2 : ℝ) • A` at `A = B`.
   * Theorem 3.1(iii): arbitrary real-power generator inequality
     `A : B ≤ (A ^ p : B ^ p) (A ^ (2p - 1) : B ^ (2p - 1))⁻¹ (A ^ p : B ^ p)` for all `p : ℝ`,
     reducing to equality `A : B` at `p = 1` and `(1 / 2 : ℝ) • A` at `A = B`.

## Main declarations

* `Papers.arxiv_2107_07935.one_sub_ringInverse_add_comp_right`,
  `Papers.arxiv_2107_07935.parallelSumGen_ringInverse_add_comp_right`,
  `Papers.arxiv_2107_07935.parallelSumGen_real_smul_one`,
  `Papers.arxiv_2107_07935.parallelSum_le_sq_smul_add_one_sub_sq_smul`,
  `Papers.arxiv_2107_07935.parallelSum_le_quarter_smul_add`,
  `Papers.arxiv_2107_07935.Matrices.one_sub_add_inv_mul_right`,
  `Papers.arxiv_2107_07935.Matrices.parallelSumGen_add_inv_mul_right`,
  `Papers.arxiv_2107_07935.Matrices.parallelSum_le_sq_smul_add_one_sub_sq_smul`,
  `Papers.arxiv_2107_07935.Matrices.parallelSum_le_quarter_smul_add`.
* `Papers.arxiv_2107_07935.parallelSum_le_starProjection`,
  `Papers.arxiv_2107_07935.parallelSum_le_submodule_starProjection`,
  `Papers.arxiv_2107_07935.half_smul_le_starProjection`,
  `Papers.arxiv_2107_07935.parallelSum_le_ringInverse_add_comp`,
  `Papers.arxiv_2107_07935.ringInverse_add_comp_self`,
  `Papers.arxiv_2107_07935.parallelSum_le_parallelSum_rpow_comp`,
  `Papers.arxiv_2107_07935.parallelSum_rpow_comp_one`,
  `Papers.arxiv_2107_07935.parallelSum_rpow_comp_self`,
  and `Papers.arxiv_2107_07935.Matrices` counterparts.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.07935`, lines 263–343):
* `main.tex:265-289`: `Papers.arxiv_2107_07935.parallelSumGen_real_smul_one`,
  `Papers.arxiv_2107_07935.parallelSum_le_sq_smul_add_one_sub_sq_smul`,
  `Papers.arxiv_2107_07935.parallelSum_le_quarter_smul_add`,
  `Papers.arxiv_2107_07935.one_sub_ringInverse_add_comp_right`,
  `Papers.arxiv_2107_07935.parallelSumGen_ringInverse_add_comp_right`,
  and `Papers.arxiv_2107_07935.Matrices` counterparts.
* `\label{new operator inequalities}` (`main.tex:292-343`):
  * `(i)`: `Papers.arxiv_2107_07935.parallelSum_le_starProjection`,
    `Papers.arxiv_2107_07935.parallelSum_le_submodule_starProjection`,
    `Papers.arxiv_2107_07935.half_smul_le_starProjection`,
    `Papers.arxiv_2107_07935.Matrices.parallelSum_le_starProjection`,
    `Papers.arxiv_2107_07935.Matrices.half_smul_le_starProjection`.
  * `(ii)`: `Papers.arxiv_2107_07935.parallelSum_le_ringInverse_add_comp`,
    `Papers.arxiv_2107_07935.ringInverse_add_comp_self`,
    `Papers.arxiv_2107_07935.Matrices.parallelSum_le_add_inv_mul`,
    `Papers.arxiv_2107_07935.Matrices.add_inv_mul_self`.
  * `(iii)`: `Papers.arxiv_2107_07935.parallelSum_le_parallelSum_rpow_comp`,
    `Papers.arxiv_2107_07935.parallelSum_rpow_comp_one`,
    `Papers.arxiv_2107_07935.parallelSum_rpow_comp_self`,
    `Papers.arxiv_2107_07935.Matrices.parallelSum_le_parallelSum_rpow_mul`,
    `Papers.arxiv_2107_07935.Matrices.parallelSum_rpow_mul_one`,
    `Papers.arxiv_2107_07935.Matrices.parallelSum_rpow_mul_self`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2107_07935

open ContinuousLinearMap

/-! ### Stationary Splitting, Projection, and Inverse-Sum Inequalities -/

section RingInverseSplit

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Complementary splitting identity `1 - (A + B)⁻¹ ∘L B = (A + B)⁻¹ ∘L A` whenever `A + B` is
invertible. -/
theorem one_sub_ringInverse_add_comp_right {A B : E →L[𝕜] E} (hAB : IsUnit (A + B)) :
    1 - Ring.inverse (A + B) ∘L B = Ring.inverse (A + B) ∘L A := by
  calc (1 : E →L[𝕜] E) - Ring.inverse (A + B) ∘L B
      = Ring.inverse (A + B) * (A + B) - Ring.inverse (A + B) * B := by
          rw [Ring.inverse_mul_cancel _ hAB]; rfl
    _ = Ring.inverse (A + B) * A := by noncomm_ring
    _ = Ring.inverse (A + B) ∘L A := rfl

end RingInverseSplit

section BasicOperatorInequalities

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma isSelfAdjoint_of_isStrictlyPositive {T : E →L[𝕜] E} (hT : IsStrictlyPositive T) :
    IsSelfAdjoint T :=
  (nonneg_iff_isPositive.mp hT.nonneg).isSelfAdjoint

/-- Evaluating the quadratic generator at `C = (A + B)⁻¹ ∘L B` recovers `parallelSum A B` for
strictly positive `A, B`. -/
theorem parallelSumGen_ringInverse_add_comp_right {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    parallelSumGen A B (Ring.inverse (A + B) ∘L B) = ContinuousLinearMap.parallelSum A B := by
  have hAB : IsUnit (A + B) := (isStrictlyPositive_add hA hB).isUnit
  have hAsa : IsSelfAdjoint A := isSelfAdjoint_of_isStrictlyPositive hA
  have hBsa : IsSelfAdjoint B := isSelfAdjoint_of_isStrictlyPositive hB
  have hinv_sa : IsSelfAdjoint (Ring.inverse (A + B)) :=
    (isSelfAdjoint_of_isStrictlyPositive (isStrictlyPositive_add hA hB)).ringInverse
  have hC : 1 - Ring.inverse (A + B) ∘L B = Ring.inverse (A + B) ∘L A :=
    one_sub_ringInverse_add_comp_right hAB
  have hadjC : adjoint (Ring.inverse (A + B) ∘L B) = B ∘L Ring.inverse (A + B) := by
    rw [adjoint_comp, hBsa.adjoint_eq, hinv_sa.adjoint_eq]
  have hadj1C : adjoint (Ring.inverse (A + B) ∘L A) = A ∘L Ring.inverse (A + B) := by
    rw [adjoint_comp, hAsa.adjoint_eq, hinv_sa.adjoint_eq]
  have hBA : B ∘L Ring.inverse (A + B) ∘L A = ContinuousLinearMap.parallelSum A B := by
    rw [parallelSum_comm hA hB, parallelSum_def, add_comm B A]
  rw [parallelSumGen_eq_adjoint_one_sub, hC, hadjC, hadj1C]
  calc (B ∘L Ring.inverse (A + B)) ∘L A ∘L (Ring.inverse (A + B) ∘L B) +
        (A ∘L Ring.inverse (A + B)) ∘L B ∘L (Ring.inverse (A + B) ∘L A)
      = (B ∘L Ring.inverse (A + B) ∘L A) ∘L (Ring.inverse (A + B) ∘L B) +
          (A ∘L Ring.inverse (A + B) ∘L B) ∘L (Ring.inverse (A + B) ∘L A) := by
          simp only [comp_assoc]
    _ = ContinuousLinearMap.parallelSum A B ∘L (Ring.inverse (A + B) ∘L B) +
          ContinuousLinearMap.parallelSum A B ∘L (Ring.inverse (A + B) ∘L A) := by
          rw [hBA, ← parallelSum_def]
    _ = ContinuousLinearMap.parallelSum A B * (Ring.inverse (A + B) * (B + A)) := by
          change ContinuousLinearMap.parallelSum A B * (Ring.inverse (A + B) * B) +
              ContinuousLinearMap.parallelSum A B * (Ring.inverse (A + B) * A) = _
          noncomm_ring
    _ = ContinuousLinearMap.parallelSum A B := by
          rw [add_comm B A, Ring.inverse_mul_cancel _ hAB, mul_one]

/-- Orthogonal projection bound: for strictly positive `A, B` and any orthogonal projection
`P` (`IsStarProjection P`), `parallelSum A B ≤ P ∘L A ∘L P + (1 - P) ∘L B ∘L (1 - P)`. -/
theorem parallelSum_le_starProjection {A B P : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hP : IsStarProjection P) :
    ContinuousLinearMap.parallelSum A B ≤ P ∘L A ∘L P + (1 - P) ∘L B ∘L (1 - P) := by
  have h := parallelSum_le_parallelSumGen hA hB P
  rwa [parallelSumGen_def, hP.isSelfAdjoint.adjoint_eq] at h

/-- Submodule orthogonal projection bound: for strictly positive `A, B` and a subspace `U` with
orthogonal projection, `parallelSum A B ≤ U.starProjection ∘L A ∘L U.starProjection +`
`(1 - U.starProjection) ∘L B ∘L (1 - U.starProjection)`. -/
theorem parallelSum_le_submodule_starProjection {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    {U : Submodule 𝕜 E} [U.HasOrthogonalProjection] :
    ContinuousLinearMap.parallelSum A B ≤
      U.starProjection ∘L A ∘L U.starProjection +
        (1 - U.starProjection) ∘L B ∘L (1 - U.starProjection) :=
  parallelSum_le_starProjection hA hB isStarProjection_starProjection

/-- Inverse-sum conjugate bound: for strictly positive `A, B`,
`parallelSum A B ≤ (A + B)⁻¹ ∘L (B ∘L A ∘L B + A ∘L B ∘L A) ∘L (A + B)⁻¹`. -/
theorem parallelSum_le_ringInverse_add_comp {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    ContinuousLinearMap.parallelSum A B ≤
      Ring.inverse (A + B) ∘L (B ∘L A ∘L B + A ∘L B ∘L A) ∘L Ring.inverse (A + B) := by
  have hAB : IsUnit (A + B) := (isStrictlyPositive_add hA hB).isUnit
  have hAsa : IsSelfAdjoint A := isSelfAdjoint_of_isStrictlyPositive hA
  have hBsa : IsSelfAdjoint B := isSelfAdjoint_of_isStrictlyPositive hB
  have hinv_sa : IsSelfAdjoint (Ring.inverse (A + B)) :=
    (isSelfAdjoint_of_isStrictlyPositive (isStrictlyPositive_add hA hB)).ringInverse
  let C : E →L[𝕜] E := B ∘L Ring.inverse (A + B)
  have h1C : 1 - C = A ∘L Ring.inverse (A + B) := by
    calc (1 : E →L[𝕜] E) - B ∘L Ring.inverse (A + B)
        = (A + B) * Ring.inverse (A + B) - B * Ring.inverse (A + B) := by
            rw [Ring.mul_inverse_cancel _ hAB]; rfl
      _ = A ∘L Ring.inverse (A + B) := by noncomm_ring
  have hadjC : adjoint C = Ring.inverse (A + B) ∘L B := by
    dsimp only [C]
    rw [adjoint_comp, hinv_sa.adjoint_eq, hBsa.adjoint_eq]
  have hadj1C : adjoint (1 - C) = Ring.inverse (A + B) ∘L A := by
    rw [h1C, adjoint_comp, hinv_sa.adjoint_eq, hAsa.adjoint_eq]
  have hgen : parallelSumGen A B C =
      Ring.inverse (A + B) ∘L (B ∘L A ∘L B + A ∘L B ∘L A) ∘L Ring.inverse (A + B) := by
    rw [parallelSumGen_eq_adjoint_one_sub, hadjC, hadj1C, h1C]
    change (Ring.inverse (A + B) * B) * (A * (B * Ring.inverse (A + B))) +
        (Ring.inverse (A + B) * A) * (B * (A * Ring.inverse (A + B))) =
      Ring.inverse (A + B) * ((B * A * B + A * B * A) * Ring.inverse (A + B))
    noncomm_ring
  exact hgen ▸ parallelSum_le_parallelSumGen hA hB C

end BasicOperatorInequalities

/-! ### Real-Scalar Bounds and Arbitrary Real-Power Generator Inequalities -/

section RealAlgebraHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma ringInverse_real_smul_unit {c : ℝ} (hc : c ≠ 0) {T : E →L[𝕜] E} (hT : IsUnit T) :
    Ring.inverse (c • T) = c⁻¹ • Ring.inverse T := by
  rw [real_smul_eq_coe_smul, real_smul_eq_coe_smul]
  let u : (E →L[𝕜] E)ˣ :=
    { val := (c : 𝕜) • T
      inv := ((c⁻¹ : ℝ) : 𝕜) • Ring.inverse T
      val_inv := by
        rw [smul_mul_smul_comm, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc, RCLike.ofReal_one,
          one_smul, Ring.mul_inverse_cancel T hT]
      inv_val := by
        rw [smul_mul_smul_comm, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc, RCLike.ofReal_one,
          one_smul, Ring.inverse_mul_cancel T hT] }
  exact Ring.inverse_unit u

omit [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma real_smul_comp_assoc_three (a b c : ℝ) (X Y Z : E →L[𝕜] E) :
    (a • X) ∘L (b • Y) ∘L (c • Z) = (a * b * c) • (X ∘L Y ∘L Z) := by
  change (a • X) * ((b • Y) * (c • Z)) = (a * b * c) • (X * (Y * Z))
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

end RealAlgebraHelpers

section RealAlgebraInequalities

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma adjoint_real_smul_one (l : ℝ) :
    adjoint (l • (1 : E →L[𝕜] E)) = l • (1 : E →L[𝕜] E) := by
  rw [real_smul_eq_coe_smul, map_smulₛₗ, RCLike.conj_ofReal, adjoint_one]

/-- Evaluation of `parallelSumGen` on a real scalar multiple `l • 1` of the identity for an
arbitrary real scalar `l`: `parallelSumGen A B (l • 1) = (l ^ 2) • A + ((1 - l) ^ 2) • B`. -/
theorem parallelSumGen_real_smul_one (A B : E →L[𝕜] E) (l : ℝ) :
    parallelSumGen A B (l • (1 : E →L[𝕜] E)) = (l ^ 2) • A + ((1 - l) ^ 2) • B := by
  have hsub : (1 : E →L[𝕜] E) - l • (1 : E →L[𝕜] E) = (1 - l) • (1 : E →L[𝕜] E) := by
    rw [sub_smul, one_smul]
  have hterm : ∀ (c : ℝ) (M : E →L[𝕜] E),
      (c • (1 : E →L[𝕜] E)) ∘L M ∘L (c • (1 : E →L[𝕜] E)) = (c ^ 2) • M := fun c M ↦ by
    have hmul : (1 : E →L[𝕜] E) ∘L M ∘L 1 = M := by
      change (1 : E →L[𝕜] E) * (M * 1) = M
      rw [mul_one, one_mul]
    simpa only [one_smul, mul_one, ← sq, hmul] using
      real_smul_comp_assoc_three c 1 c (1 : E →L[𝕜] E) M 1
  rw [parallelSumGen_def, adjoint_real_smul_one, hsub, hterm l A, hterm (1 - l) B]

/-- Scalar-multiple generator bound for arbitrary `l : ℝ`:
`parallelSum A B ≤ (l ^ 2) • A + ((1 - l) ^ 2) • B`. -/
theorem parallelSum_le_sq_smul_add_one_sub_sq_smul {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (l : ℝ) :
    ContinuousLinearMap.parallelSum A B ≤ (l ^ 2) • A + ((1 - l) ^ 2) • B := by
  rw [← parallelSumGen_real_smul_one A B l]
  exact parallelSum_le_parallelSumGen hA hB (l • (1 : E →L[𝕜] E))

/-- Quarter-sum upper bound `parallelSum A B ≤ (1 / 4 : ℝ) • (A + B)` for strictly positive
`A, B`. -/
theorem parallelSum_le_quarter_smul_add {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    ContinuousLinearMap.parallelSum A B ≤ (1 / 4 : ℝ) • (A + B) := by
  have h := parallelSum_le_sq_smul_add_one_sub_sq_smul hA hB (1 / 2)
  have h14 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  have h12 : (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
  rwa [h14, h12, ← smul_add] at h

/-- Self-projection reduction (`A = B`) of the orthogonal projection inequality:
`(1 / 2 : ℝ) • A ≤ P ∘L A ∘L P + (1 - P) ∘L A ∘L (1 - P)` for any `IsStarProjection P`. -/
theorem half_smul_le_starProjection {A P : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hP : IsStarProjection P) :
    (1 / 2 : ℝ) • A ≤ P ∘L A ∘L P + (1 - P) ∘L A ∘L (1 - P) :=
  parallelSum_self hA ▸ parallelSum_le_starProjection hA hA hP

omit [CompleteSpace E] in
/-- Self-equality reduction (`A = B`) of the inverse-sum conjugate bound:
`(A + A)⁻¹ ∘L (A ∘L A ∘L A + A ∘L A ∘L A) ∘L (A + A)⁻¹ = (1 / 2 : ℝ) • A`. -/
theorem ringInverse_add_comp_self {A : E →L[𝕜] E} (hA : IsStrictlyPositive A) :
    Ring.inverse (A + A) ∘L (A ∘L A ∘L A + A ∘L A ∘L A) ∘L Ring.inverse (A + A) =
      (1 / 2 : ℝ) • A := by
  have h2A : A + A = (2 : ℝ) • A := (two_smul ℝ A).symm
  have h2AAA : A ∘L A ∘L A + A ∘L A ∘L A = (2 : ℝ) • (A ∘L A ∘L A) :=
    (two_smul ℝ (A ∘L A ∘L A)).symm
  have hinv : Ring.inverse ((2 : ℝ) • A) = (1 / 2 : ℝ) • Ring.inverse A := by
    simpa only [one_div] using ringInverse_real_smul_unit (by norm_num : (2 : ℝ) ≠ 0) hA.isUnit
  rw [h2A, h2AAA, hinv, real_smul_comp_assoc_three,
    show (1 / 2 : ℝ) * 2 * (1 / 2) = 1 / 2 by norm_num]
  congr 1
  change Ring.inverse A * ((A * A * A) * Ring.inverse A) = A
  calc Ring.inverse A * ((A * A * A) * Ring.inverse A)
      = (Ring.inverse A * A) * A * (A * Ring.inverse A) := by simp only [mul_assoc]
    _ = A := by
        rw [Ring.inverse_mul_cancel A hA.isUnit, Ring.mul_inverse_cancel A hA.isUnit,
          one_mul, mul_one]

private lemma rpow_comp_rpow_sub_comp_rpow {A : E →L[𝕜] E} (hA : IsStrictlyPositive A) (p : ℝ) :
    (A ^ p) ∘L (A ^ (1 - 2 * p)) ∘L (A ^ p) = A := by
  change (A ^ p) * ((A ^ (1 - 2 * p)) * (A ^ p)) = A
  rw [← CFC.rpow_add hA.isUnit, ← CFC.rpow_add hA.isUnit,
    show p + (1 - 2 * p + p) = (1 : ℝ) by ring, CFC.rpow_one A hA.nonneg]

/-- Arbitrary real-power generator inequality: for strictly positive `A, B` and any `p : ℝ`,
`parallelSum A B ≤ parallelSum (A ^ p) (B ^ p) ∘L`
`Ring.inverse (parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) ∘L parallelSum (A ^ p) (B ^ p)`. -/
theorem parallelSum_le_parallelSum_rpow_comp {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (p : ℝ) :
    ContinuousLinearMap.parallelSum A B ≤
      ContinuousLinearMap.parallelSum (A ^ p) (B ^ p) ∘L
        Ring.inverse (ContinuousLinearMap.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) ∘L
        ContinuousLinearMap.parallelSum (A ^ p) (B ^ p) := by
  have hAp : IsStrictlyPositive (A ^ p) := IsStrictlyPositive.rpow A p hA
  have hBp : IsStrictlyPositive (B ^ p) := IsStrictlyPositive.rpow B p hB
  have hA2 : IsStrictlyPositive (A ^ (2 * p - 1)) := IsStrictlyPositive.rpow A (2 * p - 1) hA
  have hB2 : IsStrictlyPositive (B ^ (2 * p - 1)) := IsStrictlyPositive.rpow B (2 * p - 1) hB
  have hsum_sp : IsStrictlyPositive (A ^ p + B ^ p) := isStrictlyPositive_add hAp hBp
  let P : E →L[𝕜] E := ContinuousLinearMap.parallelSum (A ^ p) (B ^ p)
  let C : E →L[𝕜] E := Ring.inverse (A ^ p + B ^ p) ∘L (B ^ p)
  have h1C : 1 - C = Ring.inverse (A ^ p + B ^ p) ∘L (A ^ p) :=
    one_sub_ringInverse_add_comp_right hsum_sp.isUnit
  have hadjC : adjoint C = (B ^ p) ∘L Ring.inverse (A ^ p + B ^ p) := by
    dsimp only [C]
    rw [adjoint_comp, hBp.isSelfAdjoint.adjoint_eq, hsum_sp.ringInverse.isSelfAdjoint.adjoint_eq]
  have hadj1C : adjoint (1 - C) = (A ^ p) ∘L Ring.inverse (A ^ p + B ^ p) := by
    rw [h1C, adjoint_comp, hAp.isSelfAdjoint.adjoint_eq,
      hsum_sp.ringInverse.isSelfAdjoint.adjoint_eq]
  have hP1 : (A ^ p) ∘L Ring.inverse (A ^ p + B ^ p) ∘L (B ^ p) = P := (parallelSum_def _ _).symm
  have hP2 : (B ^ p) ∘L Ring.inverse (A ^ p + B ^ p) ∘L (A ^ p) = P := by
    rw [add_comm (A ^ p) (B ^ p), ← parallelSum_def, parallelSum_comm hBp hAp]
  have hmid : A ^ (1 - 2 * p) + B ^ (1 - 2 * p) =
      Ring.inverse (ContinuousLinearMap.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) := by
    have hinvA : Ring.inverse (A ^ (2 * p - 1)) = A ^ (1 - 2 * p) := by
      rw [CFC.inverse_rpow A (2 * p - 1) hA, neg_sub]
    have hinvB : Ring.inverse (B ^ (2 * p - 1)) = B ^ (1 - 2 * p) := by
      rw [CFC.inverse_rpow B (2 * p - 1) hB, neg_sub]
    rw [parallelSum_eq_ringInverse_add hA2 hB2,
      Ring.inverse_inverse (isStrictlyPositive_ringInverse_add_ringInverse hA2 hB2).isUnit,
      hinvA, hinvB]
  have hA_fac : A = (A ^ p) ∘L (A ^ (1 - 2 * p)) ∘L (A ^ p) :=
    (rpow_comp_rpow_sub_comp_rpow hA p).symm
  have hB_fac : B = (B ^ p) ∘L (B ^ (1 - 2 * p)) ∘L (B ^ p) :=
    (rpow_comp_rpow_sub_comp_rpow hB p).symm
  have hT1 : ((B ^ p) ∘L Ring.inverse (A ^ p + B ^ p)) ∘L A ∘L
      (Ring.inverse (A ^ p + B ^ p) ∘L (B ^ p)) = P ∘L (A ^ (1 - 2 * p)) ∘L P := by
    calc ((B ^ p) ∘L Ring.inverse (A ^ p + B ^ p)) ∘L A ∘L
            (Ring.inverse (A ^ p + B ^ p) ∘L (B ^ p))
        = ((B ^ p) ∘L Ring.inverse (A ^ p + B ^ p)) ∘L
            ((A ^ p) ∘L (A ^ (1 - 2 * p)) ∘L (A ^ p)) ∘L
            (Ring.inverse (A ^ p + B ^ p) ∘L (B ^ p)) :=
            congrArg (fun M ↦ ((B ^ p) ∘L Ring.inverse (A ^ p + B ^ p)) ∘L M ∘L
              (Ring.inverse (A ^ p + B ^ p) ∘L (B ^ p))) hA_fac
      _ = ((B ^ p) ∘L Ring.inverse (A ^ p + B ^ p) ∘L (A ^ p)) ∘L (A ^ (1 - 2 * p)) ∘L
            ((A ^ p) ∘L Ring.inverse (A ^ p + B ^ p) ∘L (B ^ p)) := by simp only [comp_assoc]
      _ = P ∘L (A ^ (1 - 2 * p)) ∘L P := by rw [hP1, hP2]
  have hT2 : ((A ^ p) ∘L Ring.inverse (A ^ p + B ^ p)) ∘L B ∘L
      (Ring.inverse (A ^ p + B ^ p) ∘L (A ^ p)) = P ∘L (B ^ (1 - 2 * p)) ∘L P := by
    calc ((A ^ p) ∘L Ring.inverse (A ^ p + B ^ p)) ∘L B ∘L
            (Ring.inverse (A ^ p + B ^ p) ∘L (A ^ p))
        = ((A ^ p) ∘L Ring.inverse (A ^ p + B ^ p)) ∘L
            ((B ^ p) ∘L (B ^ (1 - 2 * p)) ∘L (B ^ p)) ∘L
            (Ring.inverse (A ^ p + B ^ p) ∘L (A ^ p)) :=
            congrArg (fun M ↦ ((A ^ p) ∘L Ring.inverse (A ^ p + B ^ p)) ∘L M ∘L
              (Ring.inverse (A ^ p + B ^ p) ∘L (A ^ p))) hB_fac
      _ = ((A ^ p) ∘L Ring.inverse (A ^ p + B ^ p) ∘L (B ^ p)) ∘L (B ^ (1 - 2 * p)) ∘L
            ((B ^ p) ∘L Ring.inverse (A ^ p + B ^ p) ∘L (A ^ p)) := by simp only [comp_assoc]
      _ = P ∘L (B ^ (1 - 2 * p)) ∘L P := by rw [hP1, hP2]
  have hgen : parallelSumGen A B C =
      P ∘L Ring.inverse (ContinuousLinearMap.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) ∘L
        P := by
    rw [parallelSumGen_eq_adjoint_one_sub, hadjC, hadj1C, h1C, hT1, hT2]
    calc P ∘L (A ^ (1 - 2 * p)) ∘L P + P ∘L (B ^ (1 - 2 * p)) ∘L P
        = P ∘L (A ^ (1 - 2 * p) + B ^ (1 - 2 * p)) ∘L P := by
            change P * ((A ^ (1 - 2 * p)) * P) + P * ((B ^ (1 - 2 * p)) * P) =
              P * ((A ^ (1 - 2 * p) + B ^ (1 - 2 * p)) * P)
            noncomm_ring
      _ = P ∘L
            Ring.inverse
              (ContinuousLinearMap.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) ∘L P := by
            rw [hmid]
  exact hgen ▸ parallelSum_le_parallelSumGen hA hB C

/-- At `p = 1`, the right-hand side of `parallelSum_le_parallelSum_rpow_comp` reduces to
`parallelSum A B`. -/
theorem parallelSum_rpow_comp_one {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    ContinuousLinearMap.parallelSum (A ^ (1 : ℝ)) (B ^ (1 : ℝ)) ∘L
        Ring.inverse
          (ContinuousLinearMap.parallelSum (A ^ (2 * (1 : ℝ) - 1)) (B ^ (2 * (1 : ℝ) - 1))) ∘L
        ContinuousLinearMap.parallelSum (A ^ (1 : ℝ)) (B ^ (1 : ℝ)) =
      ContinuousLinearMap.parallelSum A B := by
  have hexp : 2 * (1 : ℝ) - 1 = 1 := by norm_num
  rw [hexp, CFC.rpow_one A hA.nonneg, CFC.rpow_one B hB.nonneg]
  change (ContinuousLinearMap.parallelSum A B *
      Ring.inverse (ContinuousLinearMap.parallelSum A B)) *
    ContinuousLinearMap.parallelSum A B = ContinuousLinearMap.parallelSum A B
  rw [Ring.mul_inverse_cancel _ (isStrictlyPositive_parallelSum hA hB).isUnit, one_mul]

/-- Self-equality reduction (`A = B`) of `parallelSum_le_parallelSum_rpow_comp` for arbitrary
`p : ℝ`: the right-hand side simplifies to `(1 / 2 : ℝ) • A`. -/
theorem parallelSum_rpow_comp_self {A : E →L[𝕜] E} (hA : IsStrictlyPositive A) (p : ℝ) :
    ContinuousLinearMap.parallelSum (A ^ p) (A ^ p) ∘L
        Ring.inverse (ContinuousLinearMap.parallelSum (A ^ (2 * p - 1)) (A ^ (2 * p - 1))) ∘L
        ContinuousLinearMap.parallelSum (A ^ p) (A ^ p) =
      (1 / 2 : ℝ) • A := by
  have hAp : IsStrictlyPositive (A ^ p) := IsStrictlyPositive.rpow A p hA
  have hA2 : IsStrictlyPositive (A ^ (2 * p - 1)) := IsStrictlyPositive.rpow A (2 * p - 1) hA
  have hinv : Ring.inverse ((1 / 2 : ℝ) • A ^ (2 * p - 1)) = (2 : ℝ) • A ^ (1 - 2 * p) := by
    rw [ringInverse_real_smul_unit (by norm_num : (1 / 2 : ℝ) ≠ 0) hA2.isUnit,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, CFC.inverse_rpow A (2 * p - 1) hA, neg_sub]
  rw [parallelSum_self hAp, parallelSum_self hA2, hinv, real_smul_comp_assoc_three,
    show (1 / 2 : ℝ) * 2 * (1 / 2) = 1 / 2 by norm_num, rpow_comp_rpow_sub_comp_rpow hA p]

end RealAlgebraInequalities

/-! ### Matrix Counterparts via `Matrix.toEuclideanCLM` -/

namespace Matrices

open Matrix

section MatrixInequalities

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Complementary matrix splitting identity `1 - (A + B)⁻¹ * B = (A + B)⁻¹ * A` for positive
definite matrices `A, B`. -/
theorem one_sub_add_inv_mul_right {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    1 - (A + B)⁻¹ * B = (A + B)⁻¹ * A := by
  refine EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := 𝕜)) ?_
  rw [map_sub, map_one, map_mul, map_mul, ← toEuclideanCLM_ringInverse, map_add]
  have hAB : IsUnit (toEuclideanCLM (𝕜 := 𝕜) A + toEuclideanCLM (𝕜 := 𝕜) B) :=
    (ContinuousLinearMap.isStrictlyPositive_add
      ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
      ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)).isUnit
  exact Papers.arxiv_2107_07935.one_sub_ringInverse_add_comp_right hAB

/-- Evaluating `Matrices.parallelSumGen` at `C = (A + B)⁻¹ * B` recovers
`Matrix.parallelSum A B`. -/
theorem parallelSumGen_add_inv_mul_right {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrices.parallelSumGen A B ((A + B)⁻¹ * B) = Matrix.parallelSum A B := by
  refine EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := 𝕜)) ?_
  rw [toEuclideanCLM_parallelSumGen, toEuclideanCLM_parallelSum, map_mul,
    ← toEuclideanCLM_ringInverse, map_add]
  exact Papers.arxiv_2107_07935.parallelSumGen_ringInverse_add_comp_right
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)

/-- Scalar-multiple matrix generator bound for arbitrary `l : ℝ`:
`Matrix.parallelSum A B ≤ (l ^ 2) • A + ((1 - l) ^ 2) • B`. -/
theorem parallelSum_le_sq_smul_add_one_sub_sq_smul {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (l : ℝ) :
    Matrix.parallelSum A B ≤ (l ^ 2) • A + ((1 - l) ^ 2) • B := by
  let e : Matrix n n 𝕜 ≃⋆ₐ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).restrictScalars ℝ
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_parallelSum]
  change ContinuousLinearMap.parallelSum (e A) (e B) ≤ e ((l ^ 2) • A + ((1 - l) ^ 2) • B)
  rw [map_add, map_smul, map_smul]
  exact Papers.arxiv_2107_07935.parallelSum_le_sq_smul_add_one_sub_sq_smul
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB) l

/-- Quarter-sum upper bound `Matrix.parallelSum A B ≤ (1 / 4 : ℝ) • (A + B)` for positive
definite `A, B`. -/
theorem parallelSum_le_quarter_smul_add {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.parallelSum A B ≤ (1 / 4 : ℝ) • (A + B) := by
  have h := Matrices.parallelSum_le_sq_smul_add_one_sub_sq_smul hA hB (1 / 2)
  have h14 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  have h12 : (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
  rwa [h14, h12, ← smul_add] at h

/-- Orthogonal projection bound for positive definite matrices and any orthogonal projection `P`
(`IsStarProjection P`): `Matrix.parallelSum A B ≤ P * A * P + (1 - P) * B * (1 - P)`. -/
theorem parallelSum_le_starProjection {A B P : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (hP : IsStarProjection P) :
    Matrix.parallelSum A B ≤ P * A * P + (1 - P) * B * (1 - P) := by
  have h := Matrices.parallelSum_le_parallelSumGen hA hB P
  rwa [Matrices.parallelSumGen_def, show Pᴴ = star P from rfl, hP.isSelfAdjoint.star_eq] at h

/-- Self-projection reduction (`A = B`) of the matrix orthogonal projection inequality:
`(1 / 2 : ℝ) • A ≤ P * A * P + (1 - P) * A * (1 - P)`. -/
theorem half_smul_le_starProjection {A P : Matrix n n 𝕜}
    (hA : A.PosDef) (hP : IsStarProjection P) :
    (1 / 2 : ℝ) • A ≤ P * A * P + (1 - P) * A * (1 - P) :=
  hA.parallelSum_self ▸ Matrices.parallelSum_le_starProjection hA hA hP

/-- Inverse-sum conjugate bound for positive definite matrices:
`Matrix.parallelSum A B ≤ (A + B)⁻¹ * (B * A * B + A * B * A) * (A + B)⁻¹`. -/
theorem parallelSum_le_add_inv_mul {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.parallelSum A B ≤ (A + B)⁻¹ * (B * A * B + A * B * A) * (A + B)⁻¹ := by
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_parallelSum, map_mul, map_mul,
    ← toEuclideanCLM_ringInverse, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
  exact Papers.arxiv_2107_07935.parallelSum_le_ringInverse_add_comp
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)

/-- Self-equality reduction (`A = B`) of the matrix inverse-sum conjugate bound:
`(A + A)⁻¹ * (A * A * A + A * A * A) * (A + A)⁻¹ = (1 / 2 : ℝ) • A`. -/
theorem add_inv_mul_self {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (A + A)⁻¹ * (A * A * A + A * A * A) * (A + A)⁻¹ = (1 / 2 : ℝ) • A := by
  let e : Matrix n n 𝕜 ≃⋆ₐ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).restrictScalars ℝ
  refine EquivLike.injective e ?_
  change e ((A + A)⁻¹ * (A * A * A + A * A * A) * (A + A)⁻¹) = e ((1 / 2 : ℝ) • A)
  rw [map_mul, map_mul, map_smul]
  have hinv : e (A + A)⁻¹ = Ring.inverse (e A + e A) := by
    change toEuclideanCLM (𝕜 := 𝕜) (A + A)⁻¹ = _
    rw [← toEuclideanCLM_ringInverse, map_add]
    rfl
  rw [hinv, map_add, map_mul, map_mul]
  exact Papers.arxiv_2107_07935.ringInverse_add_comp_self
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)

/-- Arbitrary real-power generator inequality for positive definite matrices and any `p : ℝ`:
`Matrix.parallelSum A B ≤ Matrix.parallelSum (A ^ p) (B ^ p) *`
`(Matrix.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1)))⁻¹ *`
`Matrix.parallelSum (A ^ p) (B ^ p)`. -/
theorem parallelSum_le_parallelSum_rpow_mul {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (p : ℝ) :
    Matrix.parallelSum A B ≤
      Matrix.parallelSum (A ^ p) (B ^ p) *
        (Matrix.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1)))⁻¹ *
        Matrix.parallelSum (A ^ p) (B ^ p) := by
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_parallelSum, map_mul, map_mul,
    toEuclideanCLM_parallelSum, ← toEuclideanCLM_ringInverse, toEuclideanCLM_parallelSum,
    ← toEuclideanCLM_rpow hA p, ← toEuclideanCLM_rpow hB p,
    ← toEuclideanCLM_rpow hA (2 * p - 1), ← toEuclideanCLM_rpow hB (2 * p - 1)]
  exact Papers.arxiv_2107_07935.parallelSum_le_parallelSum_rpow_comp
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB) p

/-- At `p = 1`, the right-hand side of `Matrices.parallelSum_le_parallelSum_rpow_mul` reduces to
`Matrix.parallelSum A B`. -/
theorem parallelSum_rpow_mul_one {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.parallelSum (A ^ (1 : ℝ)) (B ^ (1 : ℝ)) *
        (Matrix.parallelSum (A ^ (2 * (1 : ℝ) - 1)) (B ^ (2 * (1 : ℝ) - 1)))⁻¹ *
        Matrix.parallelSum (A ^ (1 : ℝ)) (B ^ (1 : ℝ)) =
      Matrix.parallelSum A B := by
  have hexp : 2 * (1 : ℝ) - 1 = 1 := by norm_num
  rw [hexp, CFC.rpow_one A hA.posSemidef.nonneg, CFC.rpow_one B hB.posSemidef.nonneg]
  refine EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := 𝕜)) ?_
  rw [map_mul, map_mul, ← toEuclideanCLM_ringInverse, toEuclideanCLM_parallelSum]
  change (ContinuousLinearMap.parallelSum (toEuclideanCLM (𝕜 := 𝕜) A)
        (toEuclideanCLM (𝕜 := 𝕜) B) *
      Ring.inverse (ContinuousLinearMap.parallelSum (toEuclideanCLM (𝕜 := 𝕜) A)
        (toEuclideanCLM (𝕜 := 𝕜) B))) *
      ContinuousLinearMap.parallelSum (toEuclideanCLM (𝕜 := 𝕜) A)
        (toEuclideanCLM (𝕜 := 𝕜) B) =
    ContinuousLinearMap.parallelSum (toEuclideanCLM (𝕜 := 𝕜) A) (toEuclideanCLM (𝕜 := 𝕜) B)
  rw [Ring.mul_inverse_cancel _ (ContinuousLinearMap.isStrictlyPositive_parallelSum
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)).isUnit, one_mul]

/-- Self-equality reduction (`A = B`) of `Matrices.parallelSum_le_parallelSum_rpow_mul` for
arbitrary `p : ℝ`: the right-hand side equals `(1 / 2 : ℝ) • A`. -/
theorem parallelSum_rpow_mul_self {A : Matrix n n 𝕜} (hA : A.PosDef) (p : ℝ) :
    Matrix.parallelSum (A ^ p) (A ^ p) *
        (Matrix.parallelSum (A ^ (2 * p - 1)) (A ^ (2 * p - 1)))⁻¹ *
        Matrix.parallelSum (A ^ p) (A ^ p) =
      (1 / 2 : ℝ) • A := by
  let e : Matrix n n 𝕜 ≃⋆ₐ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).restrictScalars ℝ
  refine EquivLike.injective e ?_
  change e (Matrix.parallelSum (A ^ p) (A ^ p) *
      (Matrix.parallelSum (A ^ (2 * p - 1)) (A ^ (2 * p - 1)))⁻¹ *
      Matrix.parallelSum (A ^ p) (A ^ p)) = e ((1 / 2 : ℝ) • A)
  rw [map_mul, map_mul, map_smul]
  change toEuclideanCLM (𝕜 := 𝕜) (Matrix.parallelSum (A ^ p) (A ^ p)) *
      toEuclideanCLM (𝕜 := 𝕜) (Matrix.parallelSum (A ^ (2 * p - 1)) (A ^ (2 * p - 1)))⁻¹ *
      toEuclideanCLM (𝕜 := 𝕜) (Matrix.parallelSum (A ^ p) (A ^ p)) =
    (1 / 2 : ℝ) • toEuclideanCLM (𝕜 := 𝕜) A
  rw [toEuclideanCLM_parallelSum, ← toEuclideanCLM_ringInverse, toEuclideanCLM_parallelSum,
    ← toEuclideanCLM_rpow hA p, ← toEuclideanCLM_rpow hA (2 * p - 1)]
  exact Papers.arxiv_2107_07935.parallelSum_rpow_comp_self
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA) p

end MatrixInequalities

end Matrices

end Papers.arxiv_2107_07935
