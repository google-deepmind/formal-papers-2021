module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoqi Yang, Navjot Singh, Cao Xiao, Cheng
   Qian, Edgar Solomonik, Jimeng Sun, "MTC: Multiresolution Tensor Completion from Partial and
   Coarse Observations", arXiv:2106.07135 (v1), https://arxiv.org/abs/2106.07135. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07135.CoupledProblem

import Mathlib.Algebra.Order.Star.Real

/-!
# Coupled-ALS Normal Equations, EM Descent, and Implicit Sparse MTTKRP

This module formalizes the Coupled-ALS normal equations, global least-squares optimality
conditions, sweep monotonicity, EM majorization descent, and implicit sparse MTTKRP identities
for multiresolution tensor completion (`arXiv:2106.07135v2`).

## Main declarations

* `Papers.arxiv_2106_07135.cpLoss`,
  `Papers.arxiv_2106_07135.cpLoss_eq_sq_frobenius_unfold1`,
  `Papers.arxiv_2106_07135.cpLoss_sub_of_normalEq_U`,
  `Papers.arxiv_2106_07135.isGlobalMin_cpLoss_U_iff`: standard CP-ALS loss, Khatri–Rao
  matricized reformulation, Pythagorean excess, and global-optimality equivalence.
* `Papers.arxiv_2106_07135.stackedUnweightedU`,
  `Papers.arxiv_2106_07135.stackedWeightedU`, `Papers.arxiv_2106_07135.stackedRhsU`,
  `Papers.arxiv_2106_07135.jointGramU`, `Papers.arxiv_2106_07135.jointRhsU`,
  `Papers.arxiv_2106_07135.jointGramV`, `Papers.arxiv_2106_07135.jointRhsV`,
  `Papers.arxiv_2106_07135.jointGramW`, `Papers.arxiv_2106_07135.jointRhsW`,
  `Papers.arxiv_2106_07135.jointGramQ₁`, `Papers.arxiv_2106_07135.jointGramQ₁_def`,
  `Papers.arxiv_2106_07135.jointRhsQ₁`,
  `Papers.arxiv_2106_07135.stacked_normalEq_iff_jointNormalEq_U`: stacked block linear systems,
  joint Gram and MTTKRP right-hand sides, and equivalence with joint normal equations.
* `Papers.arxiv_2106_07135.isGlobalMin_coupledLoss_U_iff`,
  `Papers.arxiv_2106_07135.isGlobalMin_coupledLoss_V_iff`,
  `Papers.arxiv_2106_07135.isGlobalMin_coupledLoss_W_iff`,
  `Papers.arxiv_2106_07135.isGlobalMin_coupledLoss_Q₁_iff`,
  `Papers.arxiv_2106_07135.coupledLoss_nonincrease_sweep`,
  `Papers.arxiv_2106_07135.originalProblemLoss_le_of_coupledLoss_interimTensor_le`: exact
  Pythagorean excess formulas, global optimality equivalences for `U`, `V`, `W`, `Q₁`, sweep
  monotonicity, and EM majorization descent on `originalProblemLoss`.
* `Papers.arxiv_2106_07135.implicit_mttkrp_mode1`,
  `Papers.arxiv_2106_07135.implicit_mttkrp_mode2`,
  `Papers.arxiv_2106_07135.implicit_mttkrp_mode3`: implicit sparse MTTKRP identities along
  all three modes.
* `Papers.arxiv_2106_07135.jointGramU_eq_gram_sum`,
  `Papers.arxiv_2106_07135.isSymm_jointGramU`,
  `Papers.arxiv_2106_07135.posSemidef_jointGramU`,
  `Papers.arxiv_2106_07135.posDef_jointGramU_of_khatriRao_injective`,
  `Papers.arxiv_2106_07135.posDef_jointGramU_add_smul_one`,
  `Papers.arxiv_2106_07135.posSemidef_jointGramV`,
  `Papers.arxiv_2106_07135.posDef_jointGramV_of_khatriRao_injective`,
  `Papers.arxiv_2106_07135.posDef_jointGramV_add_smul_one`,
  `Papers.arxiv_2106_07135.posSemidef_jointGramW`,
  `Papers.arxiv_2106_07135.posDef_jointGramW_of_khatriRao_injective`,
  `Papers.arxiv_2106_07135.posDef_jointGramW_add_smul_one`,
  `Papers.arxiv_2106_07135.posSemidef_jointGramQ₁`,
  `Papers.arxiv_2106_07135.posDef_jointGramQ₁_of_khatriRao_injective`,
  `Papers.arxiv_2106_07135.posDef_jointGramQ₁_add_smul_one`: symmetry, positive semidefiniteness,
  and `ε`-regularized positive definiteness of all four Coupled-ALS joint Gram matrices.

## Source correspondence

Corresponds to the compiled LaTeX source of `arXiv:2106.07135v2`:
* `multigrid.tex` §5.1.1 Eqs. (22)–(23): `cpLoss`, `cpLoss_eq_sq_frobenius_unfold1`,
  `cpLoss_sub_of_normalEq_U`, `isGlobalMin_cpLoss_U_iff`.
* `multigrid.tex` §5.1.2 & §5.2.1–§5.2.2 Eqs. (24)–(27) (``):
  `stackedUnweightedU`, `stackedWeightedU`, `stackedRhsU`, `jointGramU`, `jointRhsU`,
  `jointGramV`, `jointRhsV`, `jointGramW`, `jointRhsW`, `jointGramQ₁`, `jointRhsQ₁`,
  `transpose_stackedUnweightedU_mul_stackedWeightedU`,
  `transpose_stackedUnweightedU_mul_stackedRhsU`, `stacked_normalEq_iff_jointNormalEq_U`,
  `coupledLoss_sub_of_jointNormalEq_U`, `isGlobalMin_coupledLoss_U_iff`,
  `coupledLoss_sub_of_jointNormalEq_V`, `isGlobalMin_coupledLoss_V_iff`,
  `coupledLoss_sub_of_jointNormalEq_W`, `isGlobalMin_coupledLoss_W_iff`,
  `coupledLoss_sub_of_jointNormalEq_Q₁`, `isGlobalMin_coupledLoss_Q₁_iff`,
  `coupledLoss_nonincrease_sweep`, `originalProblemLoss_le_of_coupledLoss_interimTensor_le`.
* `multigrid.tex` §5.2.2 Eq. (28) (``):
  `implicit_mttkrp_mode1`, `implicit_mttkrp_mode2`, `implicit_mttkrp_mode3`.
* `multigrid.tex` §5.2.3 & `appendix.tex` §B (``): `jointGramU_eq_gram_sum`,
  `isSymm_jointGramU`, `posSemidef_jointGramU`, `posDef_jointGramU_of_khatriRao_injective`,
  `posDef_jointGramU_add_smul_one`, `jointGramV_eq_gram_sum`, `isSymm_jointGramV`,
  `posSemidef_jointGramV`, `posDef_jointGramV_of_khatriRao_injective`,
  `posDef_jointGramV_add_smul_one`, `jointGramW_eq_gram_sum`, `isSymm_jointGramW`,
  `posSemidef_jointGramW`, `posDef_jointGramW_of_khatriRao_injective`,
  `posDef_jointGramW_add_smul_one`, `jointGramQ₁_eq_gram`, `isSymm_jointGramQ₁`,
  `posSemidef_jointGramQ₁`, `posDef_jointGramQ₁_of_khatriRao_injective`,
  `posDef_jointGramQ₁_add_smul_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_07135

open scoped InnerProductSpace Matrix

/-! ### 1. Standard CP-ALS normal equations and least-squares optimality -/

section WeightedLeastSquaresHelpers
open scoped Matrix.Norms.Frobenius

private lemma frobenius_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma sq_frobenius_mul_sub_expansion {m : Type*} [Fintype m] {n R : ℕ}
    (K : Matrix m (Fin R) ℝ) (Y : Matrix m (Fin n) ℝ)
    (Z Zhat : Matrix (Fin R) (Fin n) ℝ) :
    ‖K * Z - Y‖ ^ 2 =
      ‖K * Zhat - Y‖ ^ 2 + 2 * ⟪Z - Zhat, (Kᵀ * K) * Zhat - Kᵀ * Y⟫_ℝ +
        ‖K * (Z - Zhat)‖ ^ 2 := by
  have hsplit : K * Z - Y = (K * Zhat - Y) + K * (Z - Zhat) := by
    rw [Matrix.mul_sub]; abel
  rw [hsplit, norm_add_sq_real]
  have hcross : ⟪K * Zhat - Y, K * (Z - Zhat)⟫_ℝ =
      ⟪Z - Zhat, (Kᵀ * K) * Zhat - Kᵀ * Y⟫_ℝ := by
    rw [real_inner_comm, frobenius_inner_eq_trace_transpose_mul,
      frobenius_inner_eq_trace_transpose_mul]
    congr 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hcross]

private lemma frobenius_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobenius_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, real_inner_comm]

private lemma sq_frobenius_weighted1_expansion {m : Type*} [Fintype m] {n R : ℕ} (a : ℝ)
    (K : Matrix m (Fin R) ℝ) (Y : Matrix m (Fin n) ℝ)
    (Z Zhat : Matrix (Fin R) (Fin n) ℝ) :
    a * ‖K * Z - Y‖ ^ 2 =
      a * ‖K * Zhat - Y‖ ^ 2 + 2 * ⟪Z - Zhat, a • ((Kᵀ * K) * Zhat - Kᵀ * Y)⟫_ℝ +
        a * ‖K * (Z - Zhat)‖ ^ 2 := by
  rw [frobenius_inner_smul_right, sq_frobenius_mul_sub_expansion K Y Z Zhat]; ring

private lemma sq_frobenius_weighted1_eq_add {m : Type*} [Fintype m] {n R : ℕ} (a : ℝ)
    (K : Matrix m (Fin R) ℝ) (Y : Matrix m (Fin n) ℝ) {Zhat : Matrix (Fin R) (Fin n) ℝ}
    (hEq : (Kᵀ * K) * Zhat = Kᵀ * Y) (Z : Matrix (Fin R) (Fin n) ℝ) :
    a * ‖K * Z - Y‖ ^ 2 - a * ‖K * Zhat - Y‖ ^ 2 = a * ‖K * (Z - Zhat)‖ ^ 2 := by
  rw [sq_frobenius_weighted1_expansion a K Y Z Zhat, hEq, sub_self, smul_zero, inner_zero_right]
  ring

private lemma sq_frobenius_weighted2_expansion {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {n R : ℕ} (a₁ a₂ : ℝ)
    (K₁ : Matrix m₁ (Fin R) ℝ) (Y₁ : Matrix m₁ (Fin n) ℝ)
    (K₂ : Matrix m₂ (Fin R) ℝ) (Y₂ : Matrix m₂ (Fin n) ℝ)
    (Z Zhat : Matrix (Fin R) (Fin n) ℝ) :
    (a₁ * ‖K₁ * Z - Y₁‖ ^ 2 + a₂ * ‖K₂ * Z - Y₂‖ ^ 2) =
      (a₁ * ‖K₁ * Zhat - Y₁‖ ^ 2 + a₂ * ‖K₂ * Zhat - Y₂‖ ^ 2) +
        2 * ⟪Z - Zhat,
          (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂)) * Zhat -
            (a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂))⟫_ℝ +
        (a₁ * ‖K₁ * (Z - Zhat)‖ ^ 2 + a₂ * ‖K₂ * (Z - Zhat)‖ ^ 2) := by
  have h1 := sq_frobenius_weighted1_expansion a₁ K₁ Y₁ Z Zhat
  have h2 := sq_frobenius_weighted1_expansion a₂ K₂ Y₂ Z Zhat
  have hlin : a₁ • ((K₁ᵀ * K₁) * Zhat - K₁ᵀ * Y₁) + a₂ • ((K₂ᵀ * K₂) * Zhat - K₂ᵀ * Y₂) =
      (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂)) * Zhat - (a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂)) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, smul_sub, smul_sub]
    abel
  rw [h1, h2, ← hlin, inner_add_right]
  ring

private lemma sq_frobenius_weighted3_expansion {m₁ m₂ m₃ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype m₃] {n R : ℕ} (a₁ a₂ a₃ : ℝ)
    (K₁ : Matrix m₁ (Fin R) ℝ) (Y₁ : Matrix m₁ (Fin n) ℝ)
    (K₂ : Matrix m₂ (Fin R) ℝ) (Y₂ : Matrix m₂ (Fin n) ℝ)
    (K₃ : Matrix m₃ (Fin R) ℝ) (Y₃ : Matrix m₃ (Fin n) ℝ)
    (Z Zhat : Matrix (Fin R) (Fin n) ℝ) :
    (a₁ * ‖K₁ * Z - Y₁‖ ^ 2 + a₂ * ‖K₂ * Z - Y₂‖ ^ 2 + a₃ * ‖K₃ * Z - Y₃‖ ^ 2) =
      (a₁ * ‖K₁ * Zhat - Y₁‖ ^ 2 + a₂ * ‖K₂ * Zhat - Y₂‖ ^ 2 + a₃ * ‖K₃ * Zhat - Y₃‖ ^ 2) +
        2 * ⟪Z - Zhat,
          (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂) + a₃ • (K₃ᵀ * K₃)) * Zhat -
            (a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂) + a₃ • (K₃ᵀ * Y₃))⟫_ℝ +
        (a₁ * ‖K₁ * (Z - Zhat)‖ ^ 2 + a₂ * ‖K₂ * (Z - Zhat)‖ ^ 2 +
          a₃ * ‖K₃ * (Z - Zhat)‖ ^ 2) := by
  have h1 := sq_frobenius_weighted1_expansion a₁ K₁ Y₁ Z Zhat
  have h2 := sq_frobenius_weighted1_expansion a₂ K₂ Y₂ Z Zhat
  have h3 := sq_frobenius_weighted1_expansion a₃ K₃ Y₃ Z Zhat
  have hlin : a₁ • ((K₁ᵀ * K₁) * Zhat - K₁ᵀ * Y₁) + a₂ • ((K₂ᵀ * K₂) * Zhat - K₂ᵀ * Y₂) +
      a₃ • ((K₃ᵀ * K₃) * Zhat - K₃ᵀ * Y₃) =
      (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂) + a₃ • (K₃ᵀ * K₃)) * Zhat -
        (a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂) + a₃ • (K₃ᵀ * Y₃)) := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, smul_sub, smul_sub, smul_sub]
    abel
  rw [h1, h2, h3, ← hlin, inner_add_right, inner_add_right]
  ring

private lemma globalMin_grad_eq_zero_of_quadratic {R n : ℕ} (f : Matrix (Fin R) (Fin n) ℝ → ℝ)
    (Zhat Rmat : Matrix (Fin R) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hmin : ∀ Z, f Zhat ≤ f Z)
    (hexp : ∀ t : ℝ, f (Zhat - t • Rmat) = f Zhat - 2 * t * ‖Rmat‖ ^ 2 + t ^ 2 * C) :
    Rmat = 0 := by
  by_contra hR
  have hRnorm : 0 < ‖Rmat‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
  let t : ℝ := ‖Rmat‖ ^ 2 / (C + 1)
  have ht_pos : 0 < t := div_pos hRnorm (by linarith)
  have hdiv : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htC : t * C < ‖Rmat‖ ^ 2 := by
    calc t * C = ‖Rmat‖ ^ 2 * (C / (C + 1)) := by dsimp only [t]; ring
      _ < ‖Rmat‖ ^ 2 := mul_lt_of_lt_one_right hRnorm hdiv
  have hneg : f (Zhat - t • Rmat) < f Zhat := by
    rw [hexp t]
    have hprod : 0 < t * (2 * ‖Rmat‖ ^ 2 - t * C) := mul_pos ht_pos (by linarith)
    linarith
  linarith [hmin (Zhat - t • Rmat)]

private lemma isGlobalMin_weighted1_iff {m : Type*} [Fintype m] {n R : ℕ} {a : ℝ} (ha : 0 < a)
    (K : Matrix m (Fin R) ℝ) (Y : Matrix m (Fin n) ℝ) (Zhat : Matrix (Fin R) (Fin n) ℝ) :
    (∀ Z, a * ‖K * Zhat - Y‖ ^ 2 ≤ a * ‖K * Z - Y‖ ^ 2) ↔ (Kᵀ * K) * Zhat = Kᵀ * Y := by
  constructor
  · intro hmin
    let Rmat := a • ((Kᵀ * K) * Zhat - Kᵀ * Y)
    let C := a * ‖K * Rmat‖ ^ 2
    have hC : 0 ≤ C := mul_nonneg ha.le (sq_nonneg _)
    have hR0 : Rmat = 0 := globalMin_grad_eq_zero_of_quadratic
      (fun Z ↦ a * ‖K * Z - Y‖ ^ 2) Zhat Rmat hC hmin fun t ↦ by
      have h := sq_frobenius_weighted1_expansion a K Y (Zhat - t • Rmat) Zhat
      have hinner : ⟪Zhat - t • Rmat - Zhat, Rmat⟫_ℝ = -(t * ‖Rmat‖ ^ 2) := by
        rw [sub_sub_cancel_left, inner_neg_left, frobenius_inner_smul_left,
          real_inner_self_eq_norm_sq]
      have hnormK : ‖K * (Zhat - t • Rmat - Zhat)‖ ^ 2 = t ^ 2 * ‖K * Rmat‖ ^ 2 := by
        rw [sub_sub_cancel_left, Matrix.mul_neg, Matrix.mul_smul, norm_neg, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
      rw [show a • ((Kᵀ * K) * Zhat - Kᵀ * Y) = Rmat from rfl, hinner, hnormK] at h
      exact h.trans (by dsimp only [C]; ring)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hR0).resolve_left ha.ne')
  · intro hEq Z
    have hsub := sq_frobenius_weighted1_eq_add a K Y hEq Z
    have hnn : 0 ≤ a * ‖K * (Z - Zhat)‖ ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    linarith

private lemma isGlobalMin_weighted2_iff {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] {n R : ℕ}
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (K₁ : Matrix m₁ (Fin R) ℝ) (Y₁ : Matrix m₁ (Fin n) ℝ)
    (K₂ : Matrix m₂ (Fin R) ℝ) (Y₂ : Matrix m₂ (Fin n) ℝ)
    (Zhat : Matrix (Fin R) (Fin n) ℝ) :
    (∀ Z, a₁ * ‖K₁ * Zhat - Y₁‖ ^ 2 + a₂ * ‖K₂ * Zhat - Y₂‖ ^ 2 ≤
        a₁ * ‖K₁ * Z - Y₁‖ ^ 2 + a₂ * ‖K₂ * Z - Y₂‖ ^ 2) ↔
      (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂)) * Zhat = a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂) := by
  constructor
  · intro hmin
    let Rmat := (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂)) * Zhat - (a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂))
    let C := a₁ * ‖K₁ * Rmat‖ ^ 2 + a₂ * ‖K₂ * Rmat‖ ^ 2
    have hC : 0 ≤ C := add_nonneg (mul_nonneg ha₁ (sq_nonneg _)) (mul_nonneg ha₂ (sq_nonneg _))
    refine sub_eq_zero.mp (globalMin_grad_eq_zero_of_quadratic
      (fun Z ↦ a₁ * ‖K₁ * Z - Y₁‖ ^ 2 + a₂ * ‖K₂ * Z - Y₂‖ ^ 2) Zhat Rmat hC hmin fun t ↦ ?_)
    have h := sq_frobenius_weighted2_expansion a₁ a₂ K₁ Y₁ K₂ Y₂ (Zhat - t • Rmat) Zhat
    have hinner : ⟪Zhat - t • Rmat - Zhat, Rmat⟫_ℝ = -(t * ‖Rmat‖ ^ 2) := by
      rw [sub_sub_cancel_left, inner_neg_left, frobenius_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hnorm1 : ‖K₁ * (Zhat - t • Rmat - Zhat)‖ ^ 2 = t ^ 2 * ‖K₁ * Rmat‖ ^ 2 := by
      rw [sub_sub_cancel_left, Matrix.mul_neg, Matrix.mul_smul, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm2 : ‖K₂ * (Zhat - t • Rmat - Zhat)‖ ^ 2 = t ^ 2 * ‖K₂ * Rmat‖ ^ 2 := by
      rw [sub_sub_cancel_left, Matrix.mul_neg, Matrix.mul_smul, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂)) * Zhat - (a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂)) =
        Rmat from rfl, hinner, hnorm1, hnorm2] at h
    exact h.trans (by dsimp only [C]; ring)
  · intro hEq Z
    have h := sq_frobenius_weighted2_expansion a₁ a₂ K₁ Y₁ K₂ Y₂ Z Zhat
    rw [hEq, sub_self, inner_zero_right, mul_zero, add_zero] at h
    have hnn : 0 ≤ a₁ * ‖K₁ * (Z - Zhat)‖ ^ 2 + a₂ * ‖K₂ * (Z - Zhat)‖ ^ 2 :=
      add_nonneg (mul_nonneg ha₁ (sq_nonneg _)) (mul_nonneg ha₂ (sq_nonneg _))
    linarith

private lemma isGlobalMin_weighted3_iff {m₁ m₂ m₃ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype m₃] {n R : ℕ} {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (K₁ : Matrix m₁ (Fin R) ℝ) (Y₁ : Matrix m₁ (Fin n) ℝ)
    (K₂ : Matrix m₂ (Fin R) ℝ) (Y₂ : Matrix m₂ (Fin n) ℝ)
    (K₃ : Matrix m₃ (Fin R) ℝ) (Y₃ : Matrix m₃ (Fin n) ℝ)
    (Zhat : Matrix (Fin R) (Fin n) ℝ) :
    (∀ Z, a₁ * ‖K₁ * Zhat - Y₁‖ ^ 2 + a₂ * ‖K₂ * Zhat - Y₂‖ ^ 2 + a₃ * ‖K₃ * Zhat - Y₃‖ ^ 2 ≤
        a₁ * ‖K₁ * Z - Y₁‖ ^ 2 + a₂ * ‖K₂ * Z - Y₂‖ ^ 2 + a₃ * ‖K₃ * Z - Y₃‖ ^ 2) ↔
      (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂) + a₃ • (K₃ᵀ * K₃)) * Zhat =
        a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂) + a₃ • (K₃ᵀ * Y₃) := by
  constructor
  · intro hmin
    let Rmat := (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂) + a₃ • (K₃ᵀ * K₃)) * Zhat -
      (a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂) + a₃ • (K₃ᵀ * Y₃))
    let C := a₁ * ‖K₁ * Rmat‖ ^ 2 + a₂ * ‖K₂ * Rmat‖ ^ 2 + a₃ * ‖K₃ * Rmat‖ ^ 2
    have hC : 0 ≤ C := add_nonneg
      (add_nonneg (mul_nonneg ha₁ (sq_nonneg _)) (mul_nonneg ha₂ (sq_nonneg _)))
      (mul_nonneg ha₃ (sq_nonneg _))
    refine sub_eq_zero.mp (globalMin_grad_eq_zero_of_quadratic
      (fun Z ↦ a₁ * ‖K₁ * Z - Y₁‖ ^ 2 + a₂ * ‖K₂ * Z - Y₂‖ ^ 2 + a₃ * ‖K₃ * Z - Y₃‖ ^ 2)
      Zhat Rmat hC hmin fun t ↦ ?_)
    have h := sq_frobenius_weighted3_expansion a₁ a₂ a₃ K₁ Y₁ K₂ Y₂ K₃ Y₃ (Zhat - t • Rmat) Zhat
    have hinner : ⟪Zhat - t • Rmat - Zhat, Rmat⟫_ℝ = -(t * ‖Rmat‖ ^ 2) := by
      rw [sub_sub_cancel_left, inner_neg_left, frobenius_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hnorm1 : ‖K₁ * (Zhat - t • Rmat - Zhat)‖ ^ 2 = t ^ 2 * ‖K₁ * Rmat‖ ^ 2 := by
      rw [sub_sub_cancel_left, Matrix.mul_neg, Matrix.mul_smul, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm2 : ‖K₂ * (Zhat - t • Rmat - Zhat)‖ ^ 2 = t ^ 2 * ‖K₂ * Rmat‖ ^ 2 := by
      rw [sub_sub_cancel_left, Matrix.mul_neg, Matrix.mul_smul, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm3 : ‖K₃ * (Zhat - t • Rmat - Zhat)‖ ^ 2 = t ^ 2 * ‖K₃ * Rmat‖ ^ 2 := by
      rw [sub_sub_cancel_left, Matrix.mul_neg, Matrix.mul_smul, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show (a₁ • (K₁ᵀ * K₁) + a₂ • (K₂ᵀ * K₂) + a₃ • (K₃ᵀ * K₃)) * Zhat -
        (a₁ • (K₁ᵀ * Y₁) + a₂ • (K₂ᵀ * Y₂) + a₃ • (K₃ᵀ * Y₃)) = Rmat from rfl,
      hinner, hnorm1, hnorm2, hnorm3] at h
    exact h.trans (by dsimp only [C]; ring)
  · intro hEq Z
    have h := sq_frobenius_weighted3_expansion a₁ a₂ a₃ K₁ Y₁ K₂ Y₂ K₃ Y₃ Z Zhat
    rw [hEq, sub_self, inner_zero_right, mul_zero, add_zero] at h
    have hnn : 0 ≤ a₁ * ‖K₁ * (Z - Zhat)‖ ^ 2 + a₂ * ‖K₂ * (Z - Zhat)‖ ^ 2 +
        a₃ * ‖K₃ * (Z - Zhat)‖ ^ 2 := add_nonneg
      (add_nonneg (mul_nonneg ha₁ (sq_nonneg _)) (mul_nonneg ha₂ (sq_nonneg _)))
      (mul_nonneg ha₃ (sq_nonneg _))
    linarith

end WeightedLeastSquaresHelpers

section StandardCPALS
open scoped Matrix.Norms.Frobenius
variable {I₁ I₂ I₃ R : ℕ}

/-- Standard three-mode CP approximation loss `‖X - kruskal U V W‖_F²`. -/
noncomputable def cpLoss (X : Tensor3 I₁ I₂ I₃) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) : ℝ :=
  (Matrix.frobeniusNorm (X - kruskal U V W)) ^ 2

/-- Definitional expansion of `cpLoss`. -/
theorem cpLoss_def (X : Tensor3 I₁ I₂ I₃) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    cpLoss X U V W = (Matrix.frobeniusNorm (X - kruskal U V W)) ^ 2 := rfl

private lemma sq_frobeniusNorm_sub_kruskal_eq_unfold1 (X : Tensor3 I₁ I₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (Matrix.frobeniusNorm (X - kruskal U V W)) ^ 2 =
      ‖khatriRao V W * Uᵀ - (unfold1 X)ᵀ‖ ^ 2 := by
  rw [← sq_frobenius_norm_transpose_unfold1 (X - kruskal U V W), unfold1_sub,
    Matrix.transpose_sub, transpose_unfold1_kruskal, norm_sub_rev]

private lemma sq_frobeniusNorm_sub_kruskal_eq_unfold2 (X : Tensor3 I₁ I₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (Matrix.frobeniusNorm (X - kruskal U V W)) ^ 2 =
      ‖khatriRao U W * Vᵀ - (unfold2 X)ᵀ‖ ^ 2 := by
  rw [← sq_frobenius_norm_transpose_unfold2 (X - kruskal U V W), unfold2_sub,
    Matrix.transpose_sub, transpose_unfold2_kruskal, norm_sub_rev]

private lemma sq_frobeniusNorm_sub_kruskal_eq_unfold3 (X : Tensor3 I₁ I₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (Matrix.frobeniusNorm (X - kruskal U V W)) ^ 2 =
      ‖khatriRao U V * Wᵀ - (unfold3 X)ᵀ‖ ^ 2 := by
  rw [← sq_frobenius_norm_transpose_unfold3 (X - kruskal U V W), unfold3_sub,
    Matrix.transpose_sub, transpose_unfold3_kruskal, norm_sub_rev]

/-- Mode-1 Khatri–Rao matricized reformulation of the standard CP-ALS loss. -/
theorem cpLoss_eq_sq_frobenius_unfold1 (X : Tensor3 I₁ I₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) :
    cpLoss X U V W = ‖khatriRao V W * Uᵀ - (unfold1 X)ᵀ‖ ^ 2 :=
  sq_frobeniusNorm_sub_kruskal_eq_unfold1 X U V W

/-- Exact Pythagorean quadratic excess for the mode-1 CP-ALS normal equations. -/
theorem cpLoss_sub_of_normalEq_U (X : Tensor3 I₁ I₂ I₃) (Uhat : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (hEq : ((Vᵀ * V) ⊙ (Wᵀ * W)) * Uhatᵀ = (khatriRao V W)ᵀ * (unfold1 X)ᵀ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) :
    cpLoss X U V W - cpLoss X Uhat V W = ‖khatriRao V W * (Uᵀ - Uhatᵀ)‖ ^ 2 := by
  simp only [cpLoss_eq_sq_frobenius_unfold1]
  have h := sq_frobenius_weighted1_eq_add (1 : ℝ) (khatriRao V W) (unfold1 X)ᵀ
    (by rwa [transpose_khatriRao_mul_self]) Uᵀ
  simpa using h

/-- Global mode-1 optimality of `Uhat` in `cpLoss` is equivalent to the CP-ALS normal equations.
-/
theorem isGlobalMin_cpLoss_U_iff (X : Tensor3 I₁ I₂ I₃) (Uhat : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (∀ U, cpLoss X Uhat V W ≤ cpLoss X U V W) ↔
      ((Vᵀ * V) ⊙ (Wᵀ * W)) * Uhatᵀ = (khatriRao V W)ᵀ * (unfold1 X)ᵀ := by
  simp_rw [cpLoss_eq_sq_frobenius_unfold1]
  have h := (isGlobalMin_weighted1_iff zero_lt_one (khatriRao V W) (unfold1 X)ᵀ Uhatᵀ).trans
    (by rw [transpose_khatriRao_mul_self])
  refine ⟨fun hmin ↦ h.mp fun Z ↦ by
    simpa only [one_mul, Matrix.transpose_transpose] using hmin Zᵀ, fun hEq U ↦ ?_⟩
  have := h.mpr hEq Uᵀ
  linarith

end StandardCPALS

/-! ### 2. Coupled-ALS stacked linear systems and joint normal equations -/

section CoupledALSNormalEqs
open scoped Matrix.Norms.Frobenius
variable {I₁ I₂ I₃ J₁ J₂ R : ℕ}

/-- Unweighted stacked Khatri–Rao coefficient matrix `[V ⊙ W ; Q₂ ⊙ W]` for updating `U`. -/
def stackedUnweightedU (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) :
    Matrix ((Fin I₂ × Fin I₃) ⊕ (Fin J₂ × Fin I₃)) (Fin R) ℝ :=
  Matrix.of (Sum.elim (khatriRao V W) (khatriRao Q₂ W))

/-- Definitional expansion of `stackedUnweightedU`. -/
theorem stackedUnweightedU_def (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) :
    stackedUnweightedU V W Q₂ = Matrix.of (Sum.elim (khatriRao V W) (khatriRao Q₂ W)) := rfl

/-- Left-block entry evaluation of `stackedUnweightedU`. -/
@[simp, grind =] theorem stackedUnweightedU_inl (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (p : Fin I₂ × Fin I₃) (r : Fin R) :
    stackedUnweightedU V W Q₂ (Sum.inl p) r = khatriRao V W p r := rfl

/-- Right-block entry evaluation of `stackedUnweightedU`. -/
@[simp, grind =] theorem stackedUnweightedU_inr (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (q : Fin J₂ × Fin I₃) (r : Fin R) :
    stackedUnweightedU V W Q₂ (Sum.inr q) r = khatriRao Q₂ W q r := rfl

/-- Weighted stacked Khatri–Rao coefficient matrix `[V ⊙ W ; lam₂ (Q₂ ⊙ W)]` for updating `U`. -/
def stackedWeightedU (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) :
    Matrix ((Fin I₂ × Fin I₃) ⊕ (Fin J₂ × Fin I₃)) (Fin R) ℝ :=
  Matrix.of (Sum.elim (khatriRao V W) (lam₂ • khatriRao Q₂ W))

/-- Definitional expansion of `stackedWeightedU`. -/
theorem stackedWeightedU_def (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) :
    stackedWeightedU V W Q₂ lam₂ =
      Matrix.of (Sum.elim (khatriRao V W) (lam₂ • khatriRao Q₂ W)) := rfl

/-- Left-block entry evaluation of `stackedWeightedU`. -/
@[simp, grind =] theorem stackedWeightedU_inl (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ)
    (p : Fin I₂ × Fin I₃) (r : Fin R) :
    stackedWeightedU V W Q₂ lam₂ (Sum.inl p) r = khatriRao V W p r := rfl

/-- Right-block entry evaluation of `stackedWeightedU`. -/
@[simp, grind =] theorem stackedWeightedU_inr (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ)
    (q : Fin J₂ × Fin I₃) (r : Fin R) :
    stackedWeightedU V W Q₂ lam₂ (Sum.inr q) r = lam₂ * khatriRao Q₂ W q r := rfl

/-- Weighted stacked mode-1 right-hand side `[Xtilde₁ᵀ ; lam₂ C₂₁ᵀ]` for updating `U`. -/
def stackedRhsU (Xtilde : Tensor3 I₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (lam₂ : ℝ) :
    Matrix ((Fin I₂ × Fin I₃) ⊕ (Fin J₂ × Fin I₃)) (Fin I₁) ℝ :=
  Matrix.of (Sum.elim (unfold1 Xtilde)ᵀ (lam₂ • (unfold1 C₂)ᵀ))

/-- Definitional expansion of `stackedRhsU`. -/
theorem stackedRhsU_def (Xtilde : Tensor3 I₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (lam₂ : ℝ) :
    stackedRhsU Xtilde C₂ lam₂ =
      Matrix.of (Sum.elim (unfold1 Xtilde)ᵀ (lam₂ • (unfold1 C₂)ᵀ)) := rfl

/-- Left-block entry evaluation of `stackedRhsU`. -/
@[simp, grind =] theorem stackedRhsU_inl (Xtilde : Tensor3 I₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (lam₂ : ℝ) (p : Fin I₂ × Fin I₃) (i₁ : Fin I₁) :
    stackedRhsU Xtilde C₂ lam₂ (Sum.inl p) i₁ = (unfold1 Xtilde)ᵀ p i₁ := rfl

/-- Right-block entry evaluation of `stackedRhsU`. -/
@[simp, grind =] theorem stackedRhsU_inr (Xtilde : Tensor3 I₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (lam₂ : ℝ) (q : Fin J₂ × Fin I₃) (i₁ : Fin I₁) :
    stackedRhsU Xtilde C₂ lam₂ (Sum.inr q) i₁ = lam₂ * (unfold1 C₂)ᵀ q i₁ := rfl

/-- Joint Gram matrix `(Vᵀ * V) ⊙ (Wᵀ * W) + lam₂ • ((Q₂ᵀ * Q₂) ⊙ (Wᵀ * W))` for `U`. -/
def jointGramU (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  (Vᵀ * V) ⊙ (Wᵀ * W) + lam₂ • ((Q₂ᵀ * Q₂) ⊙ (Wᵀ * W))

/-- Definitional expansion of `jointGramU`. -/
theorem jointGramU_def (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) :
    jointGramU V W Q₂ lam₂ = (Vᵀ * V) ⊙ (Wᵀ * W) + lam₂ • ((Q₂ᵀ * Q₂) ⊙ (Wᵀ * W)) := rfl

/-- Joint MTTKRP right-hand side `(V ⊙ W)ᵀ Xtilde₁ᵀ + lam₂ • ((Q₂ ⊙ W)ᵀ C₂₁ᵀ)` for `U`. -/
def jointRhsU (Xtilde : Tensor3 I₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) : Matrix (Fin R) (Fin I₁) ℝ :=
  (khatriRao V W)ᵀ * (unfold1 Xtilde)ᵀ + lam₂ • ((khatriRao Q₂ W)ᵀ * (unfold1 C₂)ᵀ)

/-- Definitional expansion of `jointRhsU`. -/
theorem jointRhsU_def (Xtilde : Tensor3 I₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) :
    jointRhsU Xtilde C₂ V W Q₂ lam₂ =
      (khatriRao V W)ᵀ * (unfold1 Xtilde)ᵀ + lam₂ • ((khatriRao Q₂ W)ᵀ * (unfold1 C₂)ᵀ) := rfl

/-- Joint Gram matrix `(Uᵀ * U) ⊙ (Wᵀ * W) + lam₁ • ((Q₁ᵀ * Q₁) ⊙ (Wᵀ * W))` for `V`. -/
def jointGramV (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (lam₁ : ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  (Uᵀ * U) ⊙ (Wᵀ * W) + lam₁ • ((Q₁ᵀ * Q₁) ⊙ (Wᵀ * W))

/-- Definitional expansion of `jointGramV`. -/
theorem jointGramV_def (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (lam₁ : ℝ) :
    jointGramV U W Q₁ lam₁ = (Uᵀ * U) ⊙ (Wᵀ * W) + lam₁ • ((Q₁ᵀ * Q₁) ⊙ (Wᵀ * W)) := rfl

/-- Joint MTTKRP right-hand side `(U ⊙ W)ᵀ Xtilde₂ᵀ + lam₁ • ((Q₁ ⊙ W)ᵀ C₁₂ᵀ)` for `V`. -/
def jointRhsV (Xtilde : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (lam₁ : ℝ) : Matrix (Fin R) (Fin I₂) ℝ :=
  (khatriRao U W)ᵀ * (unfold2 Xtilde)ᵀ + lam₁ • ((khatriRao Q₁ W)ᵀ * (unfold2 C₁)ᵀ)

/-- Definitional expansion of `jointRhsV`. -/
theorem jointRhsV_def (Xtilde : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (lam₁ : ℝ) :
    jointRhsV Xtilde C₁ U W Q₁ lam₁ =
      (khatriRao U W)ᵀ * (unfold2 Xtilde)ᵀ + lam₁ • ((khatriRao Q₁ W)ᵀ * (unfold2 C₁)ᵀ) := rfl

/-- Joint Gram matrix for `W` combining `Xtilde`, `C₁`, and `C₂`. -/
def jointGramW (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (lam₁ lam₂ : ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  (Uᵀ * U) ⊙ (Vᵀ * V) + lam₁ • ((Q₁ᵀ * Q₁) ⊙ (Vᵀ * V)) + lam₂ • ((Uᵀ * U) ⊙ (Q₂ᵀ * Q₂))

/-- Definitional expansion of `jointGramW`. -/
theorem jointGramW_def (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (lam₁ lam₂ : ℝ) :
    jointGramW U V Q₁ Q₂ lam₁ lam₂ =
      (Uᵀ * U) ⊙ (Vᵀ * V) + lam₁ • ((Q₁ᵀ * Q₁) ⊙ (Vᵀ * V)) +
        lam₂ • ((Uᵀ * U) ⊙ (Q₂ᵀ * Q₂)) := rfl

/-- Joint MTTKRP right-hand side for `W` combining `Xtilde₃ᵀ`, `C₁₃ᵀ`, and `C₂₃ᵀ`. -/
def jointRhsW (Xtilde : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (lam₁ lam₂ : ℝ) : Matrix (Fin R) (Fin I₃) ℝ :=
  (khatriRao U V)ᵀ * (unfold3 Xtilde)ᵀ + lam₁ • ((khatriRao Q₁ V)ᵀ * (unfold3 C₁)ᵀ) +
    lam₂ • ((khatriRao U Q₂)ᵀ * (unfold3 C₂)ᵀ)

/-- Definitional expansion of `jointRhsW`. -/
theorem jointRhsW_def (Xtilde : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (lam₁ lam₂ : ℝ) :
    jointRhsW Xtilde C₁ C₂ U V Q₁ Q₂ lam₁ lam₂ =
      (khatriRao U V)ᵀ * (unfold3 Xtilde)ᵀ + lam₁ • ((khatriRao Q₁ V)ᵀ * (unfold3 C₁)ᵀ) +
        lam₂ • ((khatriRao U Q₂)ᵀ * (unfold3 C₂)ᵀ) := rfl

/-- Gram matrix `(Vᵀ * V) ⊙ (Wᵀ * W)` for updating the unconstrained auxiliary factor `Q₁`. -/
def jointGramQ₁ (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    Matrix (Fin R) (Fin R) ℝ :=
  (Vᵀ * V) ⊙ (Wᵀ * W)

/-- Definitional expansion of `jointGramQ₁`. -/
theorem jointGramQ₁_def (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    jointGramQ₁ V W = (Vᵀ * V) ⊙ (Wᵀ * W) := rfl

/-- MTTKRP right-hand side `(V ⊙ W)ᵀ C₁₁ᵀ` for updating the unconstrained auxiliary factor `Q₁`. -/
def jointRhsQ₁ (C₁ : Tensor3 J₁ I₂ I₃) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : Matrix (Fin R) (Fin J₁) ℝ :=
  (khatriRao V W)ᵀ * (unfold1 C₁)ᵀ

/-- Definitional expansion of `jointRhsQ₁`. -/
theorem jointRhsQ₁_def (C₁ : Tensor3 J₁ I₂ I₃) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) :
    jointRhsQ₁ C₁ V W = (khatriRao V W)ᵀ * (unfold1 C₁)ᵀ := rfl

private lemma transpose_sumElim_mul_sumElim {α₁ α₂ β γ : Type*} [Fintype α₁] [Fintype α₂]
    (A₁ : Matrix α₁ β ℝ) (A₂ : Matrix α₂ β ℝ) (B₁ : Matrix α₁ γ ℝ) (B₂ : Matrix α₂ γ ℝ) :
    (Matrix.of (Sum.elim A₁ A₂))ᵀ * Matrix.of (Sum.elim B₁ B₂) = A₁ᵀ * B₁ + A₂ᵀ * B₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.of_apply,
    Fintype.sum_sum_type]
  rfl

/-- Block contraction simplifying `(stackedUnweightedU V W Q₂)ᵀ * stackedWeightedU V W Q₂ lam₂` to
`jointGramU V W Q₂ lam₂`. -/
theorem transpose_stackedUnweightedU_mul_stackedWeightedU
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) :
    (stackedUnweightedU V W Q₂)ᵀ * stackedWeightedU V W Q₂ lam₂ = jointGramU V W Q₂ lam₂ := by
  rw [stackedUnweightedU_def, stackedWeightedU_def, transpose_sumElim_mul_sumElim,
    Matrix.mul_smul, transpose_khatriRao_mul_self, transpose_khatriRao_mul_self, jointGramU_def]

/-- Block contraction simplifying `(stackedUnweightedU V W Q₂)ᵀ * stackedRhsU Xtilde C₂ lam₂` to
`jointRhsU Xtilde C₂ V W Q₂ lam₂`. -/
theorem transpose_stackedUnweightedU_mul_stackedRhsU
    (Xtilde : Tensor3 I₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) :
    (stackedUnweightedU V W Q₂)ᵀ * stackedRhsU Xtilde C₂ lam₂ =
      jointRhsU Xtilde C₂ V W Q₂ lam₂ := by
  rw [stackedUnweightedU_def, stackedRhsU_def, transpose_sumElim_mul_sumElim, Matrix.mul_smul,
    jointRhsU_def]

/-- Exact equivalence between the stacked weighted normal system for `U` and the joint normal
equation `jointGramU * Uᵀ = jointRhsU`. -/
theorem stacked_normalEq_iff_jointNormalEq_U
    (Xtilde : Tensor3 I₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) :
    (stackedUnweightedU V W Q₂)ᵀ * (stackedWeightedU V W Q₂ lam₂ * Uᵀ) =
        (stackedUnweightedU V W Q₂)ᵀ * stackedRhsU Xtilde C₂ lam₂ ↔
      jointGramU V W Q₂ lam₂ * Uᵀ = jointRhsU Xtilde C₂ V W Q₂ lam₂ := by
  rw [← Matrix.mul_assoc, transpose_stackedUnweightedU_mul_stackedWeightedU,
    transpose_stackedUnweightedU_mul_stackedRhsU]

/-- Exact Pythagorean quadratic excess in `coupledLoss` when `Uhat` solves the joint normal
equation `jointGramU V W Q₂ lam₂ * Uhatᵀ = jointRhsU Xtilde C₂ V W Q₂ lam₂`. -/
theorem coupledLoss_sub_of_jointNormalEq_U (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (lam₁ lam₂ : ℝ)
    (Uhat : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₁ : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (hEq : jointGramU V W Q₂ lam₂ * Uhatᵀ = jointRhsU Xtilde C₂ V W Q₂ lam₂)
    (U : Matrix (Fin I₁) (Fin R) ℝ) :
    coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ -
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ Uhat V W Q₁ Q₂ =
      ‖khatriRao V W * (Uᵀ - Uhatᵀ)‖ ^ 2 + lam₂ * ‖khatriRao Q₂ W * (Uᵀ - Uhatᵀ)‖ ^ 2 := by
  simp only [coupledLoss_def, sq_frobeniusNorm_sub_kruskal_eq_unfold1]
  have h := sq_frobenius_weighted2_expansion 1 lam₂ (khatriRao V W) (unfold1 Xtilde)ᵀ
    (khatriRao Q₂ W) (unfold1 C₂)ᵀ Uᵀ Uhatᵀ
  have hEq' : ((1 : ℝ) • ((khatriRao V W)ᵀ * khatriRao V W) +
      lam₂ • ((khatriRao Q₂ W)ᵀ * khatriRao Q₂ W)) * Uhatᵀ =
      (1 : ℝ) • ((khatriRao V W)ᵀ * (unfold1 Xtilde)ᵀ) +
        lam₂ • ((khatriRao Q₂ W)ᵀ * (unfold1 C₂)ᵀ) := by
    simpa [jointGramU_def, jointRhsU_def, transpose_khatriRao_mul_self] using hEq
  rw [hEq', sub_self, inner_zero_right, mul_zero, add_zero, one_mul, one_mul, one_mul] at h
  linarith

/-- For `0 ≤ lam₂`, global optimality of `Uhat` in `coupledLoss` is equivalent to the mode-1
joint normal equation `jointGramU * Uhatᵀ = jointRhsU`. -/
theorem isGlobalMin_coupledLoss_U_iff (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (lam₁ : ℝ) {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂)
    (Uhat : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₁ : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) :
    (∀ U, coupledLoss Xtilde C₁ C₂ lam₁ lam₂ Uhat V W Q₁ Q₂ ≤
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂) ↔
      jointGramU V W Q₂ lam₂ * Uhatᵀ = jointRhsU Xtilde C₂ V W Q₂ lam₂ := by
  have h := isGlobalMin_weighted2_iff zero_le_one hlam₂ (khatriRao V W) (unfold1 Xtilde)ᵀ
    (khatriRao Q₂ W) (unfold1 C₂)ᵀ Uhatᵀ
  have hEq_iff : ((1 : ℝ) • ((khatriRao V W)ᵀ * khatriRao V W) +
      lam₂ • ((khatriRao Q₂ W)ᵀ * khatriRao Q₂ W)) * Uhatᵀ =
      (1 : ℝ) • ((khatriRao V W)ᵀ * (unfold1 Xtilde)ᵀ) +
        lam₂ • ((khatriRao Q₂ W)ᵀ * (unfold1 C₂)ᵀ) ↔
      jointGramU V W Q₂ lam₂ * Uhatᵀ = jointRhsU Xtilde C₂ V W Q₂ lam₂ := by
    simp only [jointGramU_def, jointRhsU_def, transpose_khatriRao_mul_self, one_smul]
  rw [hEq_iff] at h
  refine ⟨fun hmin ↦ h.mp fun Z ↦ ?_, fun hEq U ↦ ?_⟩
  · have hU := hmin Zᵀ
    simp only [coupledLoss_def, sq_frobeniusNorm_sub_kruskal_eq_unfold1,
      Matrix.transpose_transpose] at hU
    linarith
  · have hsub := coupledLoss_sub_of_jointNormalEq_U Xtilde C₁ C₂ lam₁ lam₂ Uhat V W Q₁ Q₂ hEq U
    have hnn : 0 ≤ ‖khatriRao V W * (Uᵀ - Uhatᵀ)‖ ^ 2 +
        lam₂ * ‖khatriRao Q₂ W * (Uᵀ - Uhatᵀ)‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hlam₂ (sq_nonneg _))
    linarith

/-- Exact Pythagorean quadratic excess in `coupledLoss` when `Vhat` solves the joint normal
equation `jointGramV U W Q₁ lam₁ * Vhatᵀ = jointRhsV Xtilde C₁ U W Q₁ lam₁`. -/
theorem coupledLoss_sub_of_jointNormalEq_V (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (lam₁ lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (Vhat : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₁ : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (hEq : jointGramV U W Q₁ lam₁ * Vhatᵀ = jointRhsV Xtilde C₁ U W Q₁ lam₁)
    (V : Matrix (Fin I₂) (Fin R) ℝ) :
    coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ -
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U Vhat W Q₁ Q₂ =
      ‖khatriRao U W * (Vᵀ - Vhatᵀ)‖ ^ 2 + lam₁ * ‖khatriRao Q₁ W * (Vᵀ - Vhatᵀ)‖ ^ 2 := by
  simp only [coupledLoss_def, sq_frobeniusNorm_sub_kruskal_eq_unfold2]
  have h := sq_frobenius_weighted2_expansion 1 lam₁ (khatriRao U W) (unfold2 Xtilde)ᵀ
    (khatriRao Q₁ W) (unfold2 C₁)ᵀ Vᵀ Vhatᵀ
  have hEq' : ((1 : ℝ) • ((khatriRao U W)ᵀ * khatriRao U W) +
      lam₁ • ((khatriRao Q₁ W)ᵀ * khatriRao Q₁ W)) * Vhatᵀ =
      (1 : ℝ) • ((khatriRao U W)ᵀ * (unfold2 Xtilde)ᵀ) +
        lam₁ • ((khatriRao Q₁ W)ᵀ * (unfold2 C₁)ᵀ) := by
    simpa [jointGramV_def, jointRhsV_def, transpose_khatriRao_mul_self] using hEq
  rw [hEq', sub_self, inner_zero_right, mul_zero, add_zero, one_mul, one_mul, one_mul] at h
  linarith

/-- For `0 ≤ lam₁`, global optimality of `Vhat` in `coupledLoss` is equivalent to the mode-2
joint normal equation `jointGramV * Vhatᵀ = jointRhsV`. -/
theorem isGlobalMin_coupledLoss_V_iff (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (Vhat : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₁ : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) :
    (∀ V, coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U Vhat W Q₁ Q₂ ≤
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂) ↔
      jointGramV U W Q₁ lam₁ * Vhatᵀ = jointRhsV Xtilde C₁ U W Q₁ lam₁ := by
  have h := isGlobalMin_weighted2_iff zero_le_one hlam₁ (khatriRao U W) (unfold2 Xtilde)ᵀ
    (khatriRao Q₁ W) (unfold2 C₁)ᵀ Vhatᵀ
  have hEq_iff : ((1 : ℝ) • ((khatriRao U W)ᵀ * khatriRao U W) +
      lam₁ • ((khatriRao Q₁ W)ᵀ * khatriRao Q₁ W)) * Vhatᵀ =
      (1 : ℝ) • ((khatriRao U W)ᵀ * (unfold2 Xtilde)ᵀ) +
        lam₁ • ((khatriRao Q₁ W)ᵀ * (unfold2 C₁)ᵀ) ↔
      jointGramV U W Q₁ lam₁ * Vhatᵀ = jointRhsV Xtilde C₁ U W Q₁ lam₁ := by
    simp only [jointGramV_def, jointRhsV_def, transpose_khatriRao_mul_self, one_smul]
  rw [hEq_iff] at h
  refine ⟨fun hmin ↦ h.mp fun Z ↦ ?_, fun hEq V ↦ ?_⟩
  · have hV := hmin Zᵀ
    simp only [coupledLoss_def, sq_frobeniusNorm_sub_kruskal_eq_unfold2,
      Matrix.transpose_transpose] at hV
    linarith
  · have hsub := coupledLoss_sub_of_jointNormalEq_V Xtilde C₁ C₂ lam₁ lam₂ U Vhat W Q₁ Q₂ hEq V
    have hnn : 0 ≤ ‖khatriRao U W * (Vᵀ - Vhatᵀ)‖ ^ 2 +
        lam₁ * ‖khatriRao Q₁ W * (Vᵀ - Vhatᵀ)‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hlam₁ (sq_nonneg _))
    linarith

/-- Exact Pythagorean quadratic excess in `coupledLoss` when `What` solves the joint normal
equation `jointGramW U V Q₁ Q₂ lam₁ lam₂ * Whatᵀ = jointRhsW Xtilde C₁ C₂ U V Q₁ Q₂ lam₁ lam₂`. -/
theorem coupledLoss_sub_of_jointNormalEq_W (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (lam₁ lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (What : Matrix (Fin I₃) (Fin R) ℝ) (Q₁ : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (hEq : jointGramW U V Q₁ Q₂ lam₁ lam₂ * Whatᵀ =
      jointRhsW Xtilde C₁ C₂ U V Q₁ Q₂ lam₁ lam₂)
    (W : Matrix (Fin I₃) (Fin R) ℝ) :
    coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ -
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V What Q₁ Q₂ =
      ‖khatriRao U V * (Wᵀ - Whatᵀ)‖ ^ 2 + lam₁ * ‖khatriRao Q₁ V * (Wᵀ - Whatᵀ)‖ ^ 2 +
        lam₂ * ‖khatriRao U Q₂ * (Wᵀ - Whatᵀ)‖ ^ 2 := by
  simp only [coupledLoss_def, sq_frobeniusNorm_sub_kruskal_eq_unfold3]
  have h := sq_frobenius_weighted3_expansion 1 lam₁ lam₂ (khatriRao U V) (unfold3 Xtilde)ᵀ
    (khatriRao Q₁ V) (unfold3 C₁)ᵀ (khatriRao U Q₂) (unfold3 C₂)ᵀ Wᵀ Whatᵀ
  have hEq' : ((1 : ℝ) • ((khatriRao U V)ᵀ * khatriRao U V) +
      lam₁ • ((khatriRao Q₁ V)ᵀ * khatriRao Q₁ V) +
      lam₂ • ((khatriRao U Q₂)ᵀ * khatriRao U Q₂)) * Whatᵀ =
      (1 : ℝ) • ((khatriRao U V)ᵀ * (unfold3 Xtilde)ᵀ) +
        lam₁ • ((khatriRao Q₁ V)ᵀ * (unfold3 C₁)ᵀ) +
        lam₂ • ((khatriRao U Q₂)ᵀ * (unfold3 C₂)ᵀ) := by
    simpa [jointGramW_def, jointRhsW_def, transpose_khatriRao_mul_self] using hEq
  rw [hEq', sub_self, inner_zero_right, mul_zero, add_zero, one_mul, one_mul, one_mul] at h
  linarith

/-- For `0 ≤ lam₁` and `0 ≤ lam₂`, global optimality of `What` in `coupledLoss` is equivalent to the
mode-3 joint normal equation `jointGramW * Whatᵀ = jointRhsW`. -/
theorem isGlobalMin_coupledLoss_W_iff (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂) (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (What : Matrix (Fin I₃) (Fin R) ℝ) (Q₁ : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) :
    (∀ W, coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V What Q₁ Q₂ ≤
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂) ↔
      jointGramW U V Q₁ Q₂ lam₁ lam₂ * Whatᵀ = jointRhsW Xtilde C₁ C₂ U V Q₁ Q₂ lam₁ lam₂ := by
  have h := isGlobalMin_weighted3_iff zero_le_one hlam₁ hlam₂ (khatriRao U V) (unfold3 Xtilde)ᵀ
    (khatriRao Q₁ V) (unfold3 C₁)ᵀ (khatriRao U Q₂) (unfold3 C₂)ᵀ Whatᵀ
  have hEq_iff : ((1 : ℝ) • ((khatriRao U V)ᵀ * khatriRao U V) +
      lam₁ • ((khatriRao Q₁ V)ᵀ * khatriRao Q₁ V) +
      lam₂ • ((khatriRao U Q₂)ᵀ * khatriRao U Q₂)) * Whatᵀ =
      (1 : ℝ) • ((khatriRao U V)ᵀ * (unfold3 Xtilde)ᵀ) +
        lam₁ • ((khatriRao Q₁ V)ᵀ * (unfold3 C₁)ᵀ) +
        lam₂ • ((khatriRao U Q₂)ᵀ * (unfold3 C₂)ᵀ) ↔
      jointGramW U V Q₁ Q₂ lam₁ lam₂ * Whatᵀ = jointRhsW Xtilde C₁ C₂ U V Q₁ Q₂ lam₁ lam₂ := by
    simp only [jointGramW_def, jointRhsW_def, transpose_khatriRao_mul_self, one_smul]
  rw [hEq_iff] at h
  refine ⟨fun hmin ↦ h.mp fun Z ↦ ?_, fun hEq W ↦ ?_⟩
  · have hW := hmin Zᵀ
    simp only [coupledLoss_def, sq_frobeniusNorm_sub_kruskal_eq_unfold3,
      Matrix.transpose_transpose] at hW
    linarith
  · have hsub := coupledLoss_sub_of_jointNormalEq_W Xtilde C₁ C₂ lam₁ lam₂ U V What Q₁ Q₂ hEq W
    have hnn : 0 ≤ ‖khatriRao U V * (Wᵀ - Whatᵀ)‖ ^ 2 +
        lam₁ * ‖khatriRao Q₁ V * (Wᵀ - Whatᵀ)‖ ^ 2 +
        lam₂ * ‖khatriRao U Q₂ * (Wᵀ - Whatᵀ)‖ ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hlam₁ (sq_nonneg _)))
        (mul_nonneg hlam₂ (sq_nonneg _))
    linarith

/-- Exact Pythagorean quadratic excess in `coupledLoss` when `Q₁hat` solves the normal equation
`jointGramQ₁ V W * Q₁hatᵀ = jointRhsQ₁ C₁ V W`. -/
theorem coupledLoss_sub_of_jointNormalEq_Q₁ (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (lam₁ lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₁hat : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (hEq : jointGramQ₁ V W * Q₁hatᵀ = jointRhsQ₁ C₁ V W)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) :
    coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ -
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁hat Q₂ =
      lam₁ * ‖khatriRao V W * (Q₁ᵀ - Q₁hatᵀ)‖ ^ 2 := by
  simp only [coupledLoss_def, sq_frobeniusNorm_sub_kruskal_eq_unfold1]
  have h := sq_frobenius_weighted1_eq_add lam₁ (khatriRao V W) (unfold1 C₁)ᵀ
    (by rwa [transpose_khatriRao_mul_self]) Q₁ᵀ
  linarith

/-- Sufficiency of the normal equation for `Q₁` when `0 ≤ lam₁`. -/
theorem coupledLoss_le_of_jointNormalEq_Q₁ (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₁hat : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (hEq : jointGramQ₁ V W * Q₁hatᵀ = jointRhsQ₁ C₁ V W)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) :
    coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁hat Q₂ ≤
      coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ := by
  have hsub := coupledLoss_sub_of_jointNormalEq_Q₁ Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁hat Q₂ hEq Q₁
  have hnn : 0 ≤ lam₁ * ‖khatriRao V W * (Q₁ᵀ - Q₁hatᵀ)‖ ^ 2 := mul_nonneg hlam₁ (sq_nonneg _)
  linarith

/-- For `0 < lam₁`, global optimality of `Q₁hat` in `coupledLoss` is equivalent to the normal
equation `jointGramQ₁ V W * Q₁hatᵀ = jointRhsQ₁ C₁ V W`. -/
theorem isGlobalMin_coupledLoss_Q₁_iff (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₁hat : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) :
    (∀ Q₁, coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁hat Q₂ ≤
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂) ↔
      jointGramQ₁ V W * Q₁hatᵀ = jointRhsQ₁ C₁ V W := by
  have h := isGlobalMin_weighted1_iff hlam₁ (khatriRao V W) (unfold1 C₁)ᵀ Q₁hatᵀ
  have hEq_iff : ((khatriRao V W)ᵀ * khatriRao V W) * Q₁hatᵀ =
      (khatriRao V W)ᵀ * (unfold1 C₁)ᵀ ↔ jointGramQ₁ V W * Q₁hatᵀ = jointRhsQ₁ C₁ V W := by
    simp only [jointGramQ₁_def, jointRhsQ₁_def, transpose_khatriRao_mul_self]
  rw [hEq_iff] at h
  refine ⟨fun hmin ↦ h.mp fun Z ↦ ?_, fun hEq Q₁ ↦
    coupledLoss_le_of_jointNormalEq_Q₁ Xtilde C₁ C₂ hlam₁.le lam₂ U V W Q₁hat Q₂ hEq Q₁⟩
  have hQ := hmin Zᵀ
  simp only [coupledLoss_def, sq_frobeniusNorm_sub_kruskal_eq_unfold1,
    Matrix.transpose_transpose] at hQ
  linarith

/-- Monotonic non-increase of `coupledLoss` across an unconstrained Coupled-ALS factor sweep
`W → Q₁ → U → V` solving the four joint normal equations in turn. -/
theorem coupledLoss_nonincrease_sweep (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂)
    (U₀ U₁ : Matrix (Fin I₁) (Fin R) ℝ) (V₀ V₁ : Matrix (Fin I₂) (Fin R) ℝ)
    (W₀ W₁ : Matrix (Fin I₃) (Fin R) ℝ) (Q₁₀ Q₁₁ : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂₀ : Matrix (Fin J₂) (Fin R) ℝ)
    (hW : jointGramW U₀ V₀ Q₁₀ Q₂₀ lam₁ lam₂ * W₁ᵀ =
      jointRhsW Xtilde C₁ C₂ U₀ V₀ Q₁₀ Q₂₀ lam₁ lam₂)
    (hQ₁ : jointGramQ₁ V₀ W₁ * Q₁₁ᵀ = jointRhsQ₁ C₁ V₀ W₁)
    (hU : jointGramU V₀ W₁ Q₂₀ lam₂ * U₁ᵀ = jointRhsU Xtilde C₂ V₀ W₁ Q₂₀ lam₂)
    (hV : jointGramV U₁ W₁ Q₁₁ lam₁ * V₁ᵀ = jointRhsV Xtilde C₁ U₁ W₁ Q₁₁ lam₁) :
    coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U₁ V₁ W₁ Q₁₁ Q₂₀ ≤
      coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U₀ V₀ W₀ Q₁₀ Q₂₀ := by
  have sW := (isGlobalMin_coupledLoss_W_iff Xtilde C₁ C₂ hlam₁ hlam₂ U₀ V₀ W₁ Q₁₀ Q₂₀).mpr hW W₀
  have sQ₁ := coupledLoss_le_of_jointNormalEq_Q₁ Xtilde C₁ C₂ hlam₁ lam₂ U₀ V₀ W₁ Q₁₁ Q₂₀ hQ₁ Q₁₀
  have sU := (isGlobalMin_coupledLoss_U_iff Xtilde C₁ C₂ lam₁ hlam₂ U₁ V₀ W₁ Q₁₁ Q₂₀).mpr hU U₀
  have sV := (isGlobalMin_coupledLoss_V_iff Xtilde C₁ C₂ hlam₁ lam₂ U₁ V₁ W₁ Q₁₁ Q₂₀).mpr hV V₀
  linarith

/-- EM majorization descent theorem: any factor tuple `(U', V', W')` together with `P₁ * U'` and
`P₂ * V'` that does not increase the interim-tensor `coupledLoss` relative to `(Uₖ, Vₖ, Wₖ)` does
not increase `originalProblemLoss`. -/
theorem originalProblemLoss_le_of_coupledLoss_interimTensor_le {M : Tensor3 I₁ I₂ I₃}
    (hM : IsBinaryMask M) (X : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (lam₁ lam₂ : ℝ)
    (Uₖ U' : Matrix (Fin I₁) (Fin R) ℝ) (Vₖ V' : Matrix (Fin I₂) (Fin R) ℝ)
    (Wₖ W' : Matrix (Fin I₃) (Fin R) ℝ) (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ)
    (hdesc : coupledLoss (interimTensor M X Uₖ Vₖ Wₖ) C₁ C₂ lam₁ lam₂ U' V' W' (P₁ * U') (P₂ * V') ≤
      coupledLoss (interimTensor M X Uₖ Vₖ Wₖ) C₁ C₂ lam₁ lam₂ Uₖ Vₖ Wₖ (P₁ * Uₖ) (P₂ * Vₖ)) :
    originalProblemLoss M X C₁ C₂ P₂ lam₁ lam₂ U' V' W' P₁ ≤
      originalProblemLoss M X C₁ C₂ P₂ lam₁ lam₂ Uₖ Vₖ Wₖ P₁ := by
  have hup := originalProblemLoss_le_coupledLoss hM X C₁ C₂ P₂ lam₁ lam₂ Uₖ Vₖ Wₖ U' V' W' P₁
  have hself := coupledLoss_interimTensor_self M X C₁ C₂ P₂ lam₁ lam₂ Uₖ Vₖ Wₖ P₁
  linarith

end CoupledALSNormalEqs

/-! ### 3. Implicit sparse MTTKRP identities -/

section ImplicitMTTKRP
variable {I₁ I₂ I₃ R : ℕ}

/-- **Implicit mode-1 sparse MTTKRP identity**: avoids dense matricization of the interim tensor
`interimTensor M X Uₖ Vₖ Wₖ` by decomposing `(V ⊙ W)ᵀ Xtilde₁ᵀ` into two sparse masked MTTKRPs
plus the Hadamard-Gram contraction `((Vᵀ * Vₖ) ⊙ (Wᵀ * Wₖ)) * Uₖᵀ`. -/
theorem implicit_mttkrp_mode1 (M X : Tensor3 I₁ I₂ I₃)
    (Uₖ : Matrix (Fin I₁) (Fin R) ℝ) (V Vₖ : Matrix (Fin I₂) (Fin R) ℝ)
    (W Wₖ : Matrix (Fin I₃) (Fin R) ℝ) :
    (khatriRao V W)ᵀ * (unfold1 (interimTensor M X Uₖ Vₖ Wₖ))ᵀ =
      (khatriRao V W)ᵀ * (unfold1 M ⊙ unfold1 X)ᵀ +
        ((Vᵀ * Vₖ) ⊙ (Wᵀ * Wₖ)) * Uₖᵀ -
        (khatriRao V W)ᵀ * (unfold1 M ⊙ unfold1 (kruskal Uₖ Vₖ Wₖ))ᵀ := by
  have h_unfold : unfold1 (interimTensor M X Uₖ Vₖ Wₖ) =
      unfold1 M ⊙ unfold1 X + unfold1 (kruskal Uₖ Vₖ Wₖ) -
        unfold1 M ⊙ unfold1 (kruskal Uₖ Vₖ Wₖ) := by
    ext i₁ p; simp [interimTensor_def]; ring
  rw [h_unfold, Matrix.transpose_sub, Matrix.transpose_add, Matrix.mul_sub, Matrix.mul_add,
    transpose_unfold1_kruskal, ← Matrix.mul_assoc, transpose_khatriRao_mul_khatriRao]

/-- **Implicit mode-2 sparse MTTKRP identity** along the second mode. -/
theorem implicit_mttkrp_mode2 (M X : Tensor3 I₁ I₂ I₃)
    (U Uₖ : Matrix (Fin I₁) (Fin R) ℝ) (Vₖ : Matrix (Fin I₂) (Fin R) ℝ)
    (W Wₖ : Matrix (Fin I₃) (Fin R) ℝ) :
    (khatriRao U W)ᵀ * (unfold2 (interimTensor M X Uₖ Vₖ Wₖ))ᵀ =
      (khatriRao U W)ᵀ * (unfold2 M ⊙ unfold2 X)ᵀ +
        ((Uᵀ * Uₖ) ⊙ (Wᵀ * Wₖ)) * Vₖᵀ -
        (khatriRao U W)ᵀ * (unfold2 M ⊙ unfold2 (kruskal Uₖ Vₖ Wₖ))ᵀ := by
  have h_unfold : unfold2 (interimTensor M X Uₖ Vₖ Wₖ) =
      unfold2 M ⊙ unfold2 X + unfold2 (kruskal Uₖ Vₖ Wₖ) -
        unfold2 M ⊙ unfold2 (kruskal Uₖ Vₖ Wₖ) := by
    ext i₂ p; simp [interimTensor_def]; ring
  rw [h_unfold, Matrix.transpose_sub, Matrix.transpose_add, Matrix.mul_sub, Matrix.mul_add,
    transpose_unfold2_kruskal, ← Matrix.mul_assoc, transpose_khatriRao_mul_khatriRao]

/-- **Implicit mode-3 sparse MTTKRP identity** along the third mode. -/
theorem implicit_mttkrp_mode3 (M X : Tensor3 I₁ I₂ I₃)
    (U Uₖ : Matrix (Fin I₁) (Fin R) ℝ) (V Vₖ : Matrix (Fin I₂) (Fin R) ℝ)
    (Wₖ : Matrix (Fin I₃) (Fin R) ℝ) :
    (khatriRao U V)ᵀ * (unfold3 (interimTensor M X Uₖ Vₖ Wₖ))ᵀ =
      (khatriRao U V)ᵀ * (unfold3 M ⊙ unfold3 X)ᵀ +
        ((Uᵀ * Uₖ) ⊙ (Vᵀ * Vₖ)) * Wₖᵀ -
        (khatriRao U V)ᵀ * (unfold3 M ⊙ unfold3 (kruskal Uₖ Vₖ Wₖ))ᵀ := by
  have h_unfold : unfold3 (interimTensor M X Uₖ Vₖ Wₖ) =
      unfold3 M ⊙ unfold3 X + unfold3 (kruskal Uₖ Vₖ Wₖ) -
        unfold3 M ⊙ unfold3 (kruskal Uₖ Vₖ Wₖ) := by
    ext i₃ p; simp [interimTensor_def]; ring
  rw [h_unfold, Matrix.transpose_sub, Matrix.transpose_add, Matrix.mul_sub, Matrix.mul_add,
    transpose_unfold3_kruskal, ← Matrix.mul_assoc, transpose_khatriRao_mul_khatriRao]

end ImplicitMTTKRP

/-! ### 4. Symmetry and definiteness of the joint Gram matrices -/

section GramDefiniteness
variable {I₁ I₂ I₃ J₁ J₂ R : ℕ}

/-- Gram-product decomposition `jointGramU V W Q₂ lam₂ =`
`(V ⊙ W)ᵀ(V ⊙ W) + lam₂ • (Q₂ ⊙ W)ᵀ(Q₂ ⊙ W)`. -/
theorem jointGramU_eq_gram_sum (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) :
    jointGramU V W Q₂ lam₂ =
      (khatriRao V W)ᵀ * khatriRao V W + lam₂ • ((khatriRao Q₂ W)ᵀ * khatriRao Q₂ W) := by
  rw [jointGramU_def, transpose_khatriRao_mul_self, transpose_khatriRao_mul_self]

/-- `jointGramU V W Q₂ lam₂` is always symmetric. -/
theorem isSymm_jointGramU (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) : (jointGramU V W Q₂ lam₂).IsSymm := by
  rw [jointGramU_eq_gram_sum]
  simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

/-- For `0 ≤ lam₂`, `jointGramU V W Q₂ lam₂` is positive semidefinite. -/
theorem posSemidef_jointGramU (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂) :
    (jointGramU V W Q₂ lam₂).PosSemidef := by
  rw [jointGramU_eq_gram_sum]
  have h1 : ((khatriRao V W)ᵀ * khatriRao V W).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao V W)
  have h2 : ((khatriRao Q₂ W)ᵀ * khatriRao Q₂ W).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao Q₂ W)
  exact h1.add (h2.smul hlam₂)

/-- When `0 ≤ lam₂` and `khatriRao V W` has full column rank (`Injective (khatriRao V W).mulVec`),
`jointGramU V W Q₂ lam₂` is positive definite. -/
theorem posDef_jointGramU_of_khatriRao_injective
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂)
    (hinj : Function.Injective (khatriRao V W).mulVec) :
    (jointGramU V W Q₂ lam₂).PosDef := by
  rw [jointGramU_eq_gram_sum]
  have h1 : ((khatriRao V W)ᵀ * khatriRao V W).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (khatriRao V W) hinj
  have h2 : ((khatriRao Q₂ W)ᵀ * khatriRao Q₂ W).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao Q₂ W)
  exact h1.add_posSemidef (h2.smul hlam₂)

/-- For `0 ≤ lam₂` and any diagonal shift `0 < ε`, the damped joint Gram matrix
`jointGramU V W Q₂ lam₂ + ε • 1` is positive definite. -/
theorem posDef_jointGramU_add_smul_one
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) {lam₂ ε : ℝ} (hlam₂ : 0 ≤ lam₂) (hε : 0 < ε) :
    (jointGramU V W Q₂ lam₂ + ε • (1 : Matrix (Fin R) (Fin R) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_jointGramU V W Q₂ hlam₂) (Matrix.PosDef.one.smul hε)

/-- Gram-product decomposition `jointGramV U W Q₁ lam₁ =`
`(U ⊙ W)ᵀ(U ⊙ W) + lam₁ • (Q₁ ⊙ W)ᵀ(Q₁ ⊙ W)`. -/
theorem jointGramV_eq_gram_sum (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (lam₁ : ℝ) :
    jointGramV U W Q₁ lam₁ =
      (khatriRao U W)ᵀ * khatriRao U W + lam₁ • ((khatriRao Q₁ W)ᵀ * khatriRao Q₁ W) := by
  rw [jointGramV_def, transpose_khatriRao_mul_self, transpose_khatriRao_mul_self]

/-- `jointGramV U W Q₁ lam₁` is always symmetric. -/
theorem isSymm_jointGramV (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (lam₁ : ℝ) : (jointGramV U W Q₁ lam₁).IsSymm := by
  rw [jointGramV_eq_gram_sum]
  simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

/-- For `0 ≤ lam₁`, `jointGramV U W Q₁ lam₁` is positive semidefinite. -/
theorem posSemidef_jointGramV (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) :
    (jointGramV U W Q₁ lam₁).PosSemidef := by
  rw [jointGramV_eq_gram_sum]
  have h1 : ((khatriRao U W)ᵀ * khatriRao U W).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao U W)
  have h2 : ((khatriRao Q₁ W)ᵀ * khatriRao Q₁ W).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao Q₁ W)
  exact h1.add (h2.smul hlam₁)

/-- When `0 ≤ lam₁` and `khatriRao U W` has full column rank (`Injective (khatriRao U W).mulVec`),
`jointGramV U W Q₁ lam₁` is positive definite. -/
theorem posDef_jointGramV_of_khatriRao_injective
    (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hinj : Function.Injective (khatriRao U W).mulVec) :
    (jointGramV U W Q₁ lam₁).PosDef := by
  rw [jointGramV_eq_gram_sum]
  have h1 : ((khatriRao U W)ᵀ * khatriRao U W).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (khatriRao U W) hinj
  have h2 : ((khatriRao Q₁ W)ᵀ * khatriRao Q₁ W).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao Q₁ W)
  exact h1.add_posSemidef (h2.smul hlam₁)

/-- For `0 ≤ lam₁` and any diagonal shift `0 < ε`, the damped joint Gram matrix
`jointGramV U W Q₁ lam₁ + ε • 1` is positive definite. -/
theorem posDef_jointGramV_add_smul_one
    (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) {lam₁ ε : ℝ} (hlam₁ : 0 ≤ lam₁) (hε : 0 < ε) :
    (jointGramV U W Q₁ lam₁ + ε • (1 : Matrix (Fin R) (Fin R) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_jointGramV U W Q₁ hlam₁) (Matrix.PosDef.one.smul hε)

/-- Gram-product decomposition `jointGramW U V Q₁ Q₂ lam₁ lam₂ =`
`(U ⊙ V)ᵀ(U ⊙ V) + lam₁ • (Q₁ ⊙ V)ᵀ(Q₁ ⊙ V) + lam₂ • (U ⊙ Q₂)ᵀ(U ⊙ Q₂)`. -/
theorem jointGramW_eq_gram_sum (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₁ lam₂ : ℝ) :
    jointGramW U V Q₁ Q₂ lam₁ lam₂ =
      (khatriRao U V)ᵀ * khatriRao U V + lam₁ • ((khatriRao Q₁ V)ᵀ * khatriRao Q₁ V) +
        lam₂ • ((khatriRao U Q₂)ᵀ * khatriRao U Q₂) := by
  rw [jointGramW_def, transpose_khatriRao_mul_self, transpose_khatriRao_mul_self,
    transpose_khatriRao_mul_self]

/-- `jointGramW U V Q₁ Q₂ lam₁ lam₂` is always symmetric. -/
theorem isSymm_jointGramW (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₁ lam₂ : ℝ) :
    (jointGramW U V Q₁ Q₂ lam₁ lam₂).IsSymm := by
  rw [jointGramW_eq_gram_sum]
  simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

/-- For `0 ≤ lam₁` and `0 ≤ lam₂`, `jointGramW U V Q₁ Q₂ lam₁ lam₂` is positive semidefinite. -/
theorem posSemidef_jointGramW (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    (jointGramW U V Q₁ Q₂ lam₁ lam₂).PosSemidef := by
  rw [jointGramW_eq_gram_sum]
  have h1 : ((khatriRao U V)ᵀ * khatriRao U V).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao U V)
  have h2 : ((khatriRao Q₁ V)ᵀ * khatriRao Q₁ V).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao Q₁ V)
  have h3 : ((khatriRao U Q₂)ᵀ * khatriRao U Q₂).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao U Q₂)
  exact (h1.add (h2.smul hlam₁)).add (h3.smul hlam₂)

/-- When `0 ≤ lam₁`, `0 ≤ lam₂`, and `khatriRao U V` has full column rank,
`jointGramW U V Q₁ Q₂ lam₁ lam₂` is positive definite. -/
theorem posDef_jointGramW_of_khatriRao_injective
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hinj : Function.Injective (khatriRao U V).mulVec) :
    (jointGramW U V Q₁ Q₂ lam₁ lam₂).PosDef := by
  rw [jointGramW_eq_gram_sum, add_assoc]
  have h1 : ((khatriRao U V)ᵀ * khatriRao U V).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (khatriRao U V) hinj
  have h2 : ((khatriRao Q₁ V)ᵀ * khatriRao Q₁ V).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao Q₁ V)
  have h3 : ((khatriRao U Q₂)ᵀ * khatriRao U Q₂).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (khatriRao U Q₂)
  exact h1.add_posSemidef ((h2.smul hlam₁).add (h3.smul hlam₂))

/-- For `0 ≤ lam₁`, `0 ≤ lam₂`, and any diagonal shift `0 < ε`, the damped joint Gram matrix
`jointGramW U V Q₁ Q₂ lam₁ lam₂ + ε • 1` is positive definite. -/
theorem posDef_jointGramW_add_smul_one
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    {lam₁ lam₂ ε : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hε : 0 < ε) :
    (jointGramW U V Q₁ Q₂ lam₁ lam₂ + ε • (1 : Matrix (Fin R) (Fin R) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add
    (posSemidef_jointGramW U V Q₁ Q₂ hlam₁ hlam₂) (Matrix.PosDef.one.smul hε)

/-- Gram-product identity `jointGramQ₁ V W = (V ⊙ W)ᵀ(V ⊙ W)`. -/
theorem jointGramQ₁_eq_gram (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    jointGramQ₁ V W = (khatriRao V W)ᵀ * khatriRao V W := by
  rw [jointGramQ₁_def, transpose_khatriRao_mul_self]

/-- `jointGramQ₁ V W` is always symmetric. -/
theorem isSymm_jointGramQ₁ (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (jointGramQ₁ V W).IsSymm := by
  rw [jointGramQ₁_eq_gram]
  simp [Matrix.IsSymm, Matrix.transpose_mul]

/-- `jointGramQ₁ V W` is always positive semidefinite. -/
theorem posSemidef_jointGramQ₁ (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (jointGramQ₁ V W).PosSemidef := by
  rw [jointGramQ₁_eq_gram]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (khatriRao V W)

/-- When `khatriRao V W` has full column rank (`Injective (khatriRao V W).mulVec`),
`jointGramQ₁ V W` is positive definite. -/
theorem posDef_jointGramQ₁_of_khatriRao_injective
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (hinj : Function.Injective (khatriRao V W).mulVec) :
    (jointGramQ₁ V W).PosDef := by
  rw [jointGramQ₁_eq_gram]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (khatriRao V W) hinj

/-- For any diagonal shift `0 < ε`, the damped Gram matrix `jointGramQ₁ V W + ε • 1` is positive
definite. -/
theorem posDef_jointGramQ₁_add_smul_one
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (jointGramQ₁ V W + ε • (1 : Matrix (Fin R) (Fin R) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_jointGramQ₁ V W) (Matrix.PosDef.one.smul hε)

end GramDefiniteness

end Papers.arxiv_2106_07135
