module

/- Source paper attribution (adapted work):
Title: L-DQN: An Asynchronous Limited-Memory Distributed Quasi-Newton Method
Authors: Bugra Can, Saeed Soori, Maryam Mehri Dehnavi, Mert Gürbüzbalaban
Source: arXiv:2108.09365 (arXiv:2108.09365v2), https://arxiv.org/abs/2108.09365
Copyright: Copyright (c) 2021 the author(s)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2108_09365.EpochsAndDelays
public import Papers.arxiv_2108_09365.QuasiNewtonUpdates

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Statement Discrepancies and Repaired Bounds for L-DQN

Formal counterexamples and repaired statements for the eight statement discrepancies observed in
Bugra Can, Saeed Soori, Maryam Mehri Dehnavi, and Mert Gürbüzbalaban, *L-DQN: An Asynchronous
Limited-Memory Distributed Quasi-Newton Method* (`arXiv:2108.09365v2`).

## Main declarations

* `Papers.arxiv_2108_09365.erratum_intro_hessian_difference_counterexample`: quadratic
counterexample
  for the Hessian-difference condition in `Introduction.tex:24`.
* `Papers.arxiv_2108_09365.erratum_ldqn_printed_inv_bfgs_counterexample`: non-symmetric,
non-secant
  counterexample for the printed inverse BFGS formula in `LDQN.tex:29`.
* `Papers.arxiv_2108_09365.erratum_ldqn_double_delay_example`: arithmetic discrepancy `D_0^6 = 5 ≠
6`
  in the communication-delay example of `LDQN.tex:94`.
* `Papers.arxiv_2108_09365.erratum_ldqn_alg1_negative_beta_counterexample`,
  `Papers.arxiv_2108_09365.erratum_ldqn_alg1_indefinite_counterexample`, and
  `Papers.arxiv_2108_09365.erratum_ldqn_master_smw_mismatch`: Algorithm 1 and master SMW
  counterexamples under per-step rescaling of `γ` (`LDQN.tex:105, 119–132, 155–165, 186–194`).
* `Papers.arxiv_2108_09365.erratum_appendix_iterate_ineq_counterexample` and
  `Papers.arxiv_2108_09365.repaired_appendix_iterate_ineq`: counterexample for `\eqref{Ineq:
  Iterate}`
  and the Cauchy–Schwarz-repaired bound with factor `n` (`Appendix.tex:7`).
* `Papers.arxiv_2108_09365.erratum_appendix_matrix_convexity_interval_counterexample`:
Loewner-interval
  supremum counterexample for `\eqref{eq-mat-cvx-bounds}` (`Appendix.tex:17`).
* `Papers.arxiv_2108_09365.erratum_appendix_lambda_max_counterexample`: non-commuting product
  eigenvalue counterexample for `\eqref{ineq-lambda-max}` (`Appendix.tex:27, 32`).
* `Papers.arxiv_2108_09365.erratum_appendix_rate_bound_counterexample`: rate-expression
counterexample
  for `\eqref{ineq:rate}` (`Appendix.tex:47`).
* `Papers.arxiv_2108_09365.erratum_assump2_t_zero_counterexample`: initial-step (`t = 0`)
expansion
  counterexample when Assumption 2 is restricted to `t > 0` (`LDQN.tex:252`).

## Source correspondence

Anchored to `arXiv:2108.09365v2`:
* `Introduction.tex:24`: `erratum_intro_hessian_difference_counterexample`.
* `LDQN.tex:29`: `erratum_ldqn_printed_inv_bfgs_counterexample`.
* `LDQN.tex:94`: `erratum_ldqn_double_delay_example`.
* `LDQN.tex:105, 119–132, 155–165, 186–194`: `erratum_ldqn_alg1_negative_beta_counterexample`,
  `erratum_ldqn_alg1_indefinite_counterexample`, `erratum_ldqn_master_smw_mismatch`.
* `Appendix.tex:7` (`\eqref{Ineq: Iterate}`): `erratum_appendix_iterate_ineq_counterexample`,
  `repaired_appendix_iterate_ineq`.
* `Appendix.tex:17` (`\eqref{eq-mat-cvx-bounds}`):
  `erratum_appendix_matrix_convexity_interval_counterexample`.
* `Appendix.tex:27, 32` (`\eqref{ineq-lambda-max}`):
  `erratum_appendix_lambda_max_counterexample`.
* `Appendix.tex:47` (`\eqref{ineq:rate}`) and `LDQN.tex:252`:
  `erratum_appendix_rate_bound_counterexample`, `erratum_assump2_t_zero_counterexample`.

## Formalization Notes

All eight discrepancies above are formalized in this module against `arXiv:2108.09365v2`,
including the repaired Cauchy–Schwarz inequality
`Papers.arxiv_2108_09365.repaired_appendix_iterate_ineq`.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2108_09365

section Helpers

private lemma inner_toEuclideanCLM_symm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsSymm) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q y⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q x, y⟫_ℝ := by
  rw [Matrix.inner_toEuclideanCLM, real_inner_comm, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]

private lemma contDiff_quadForm {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ 2
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q x⟫_ℝ) := by
  have hc : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q x⟫_ℝ) :=
    contDiff_const.mul (contDiff_id.inner ℝ
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q).contDiff)
  exact hc.of_le (by simp)

private lemma hasGradientAt_quadForm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ⟪z, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q z⟫_ℝ)
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q
  have hinner := (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply]
  rw [inner_toEuclideanCLM_symm hQ x v, real_inner_comm v (T x)]
  ring

private lemma gradient_quadForm_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) :
    gradient
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * ⟪z, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q z⟫_ℝ) =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q :=
  funext fun x ↦ (hasGradientAt_quadForm hQ x).gradient

private lemma hessianMatrix_quadForm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * ⟪z, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q z⟫_ℝ) x = Q := by
  rw [hessianMatrix_def, gradient_quadForm_eq hQ, ContinuousLinearMap.fderiv,
    StarAlgEquiv.symm_apply_apply]

private lemma avgHessian_quadForm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    avgHessian
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * ⟪z, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q z⟫_ℝ) x₀ x₁ = Q := by
  rw [avgHessian_def, gradient_quadForm_eq hQ]
  have hconst :
      (fun τ : ℝ ↦ fderiv ℝ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q)
        (x₀ + τ • (x₁ - x₀))) =
      fun _ : ℝ ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q := by
    ext τ v
    simp [ContinuousLinearMap.fderiv]
  rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul,
    StarAlgEquiv.symm_apply_apply]

private lemma quadForm_finTwo_eq (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diagonal ![a, b]) x⟫_ℝ =
      (1 / 2 : ℝ) * (a * x 0 ^ 2 + b * x 1 ^ 2) := by
  rw [Matrix.inner_toEuclideanCLM]
  simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma quadForm_finTwo_inner_gradient_sub {a b : ℝ}
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) *
            ⟪z, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diagonal ![a, b]) z⟫_ℝ)
        x -
      gradient
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) *
            ⟪z, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diagonal ![a, b]) z⟫_ℝ)
        y, x - y⟫_ℝ =
      a * (x 0 - y 0) ^ 2 + b * (x 1 - y 1) ^ 2 := by
  have hsym : (diagonal (![a, b] : Fin 2 → ℝ)).IsSymm := isSymm_diagonal _
  rw [gradient_quadForm_eq hsym, ← map_sub, real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma finTwo_norm_sq_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma posDef_finTwo {M : Matrix (Fin 2) (Fin 2) ℝ} (hsym : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun x hx ↦ ?_
  rw [star_trivial]
  have h10 : M 1 0 = M 0 1 := (hsym.apply 1 0).symm
  have hquad : M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x 1) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, h10]
    ring
  have hpos_mul : 0 < M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      have hsq : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 := by
        rw [hx1, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
      nlinarith [sq_nonneg (x 1)]
    · have hterm2 : 0 < (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x 1) ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero hx1)
      nlinarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
  exact (mul_pos_iff_of_pos_left h00).mp hpos_mul

private lemma posSemidef_finTwo {M : Matrix (Fin 2) (Fin 2) ℝ} (hsym : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 * M 1 0) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun x ↦ ?_
  rw [star_trivial]
  have h10 : M 1 0 = M 0 1 := (hsym.apply 1 0).symm
  have hquad : M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x 1) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, h10]
    ring
  have hnonneg_mul : 0 ≤ M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
    rw [hquad]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
  exact (mul_nonneg_iff_of_pos_left h00).mp hnonneg_mul

private lemma cfcSqrt_inv_mul_self_inv {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : (CFC.sqrt Q)⁻¹ * Q * (CFC.sqrt Q)⁻¹ = 1 := by
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hdet : (CFC.sqrt Q).det ≠ 0 := fun h ↦ by
    have hpos := hQ.det_pos
    rw [← hsq, Matrix.det_mul, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hu : IsUnit (CFC.sqrt Q).det := isUnit_iff_ne_zero.mpr hdet
  calc
    (CFC.sqrt Q)⁻¹ * Q * (CFC.sqrt Q)⁻¹
        = (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q * CFC.sqrt Q) * (CFC.sqrt Q)⁻¹ := by rw [hsq]
    _ = ((CFC.sqrt Q)⁻¹ * CFC.sqrt Q) * CFC.sqrt Q * (CFC.sqrt Q)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 1 * CFC.sqrt Q * (CFC.sqrt Q)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hu]
    _ = CFC.sqrt Q * (CFC.sqrt Q)⁻¹ := by rw [Matrix.one_mul]
    _ = 1 := Matrix.mul_nonsing_inv _ hu

end Helpers

/-! ### 1. Hessian-Difference Characterization (`Introduction.tex:24`) -/

/-- Counterexample to the Hessian-difference characterization of `L`-smoothness and
`μ`-strong convexity (`Introduction.tex:24` in `arXiv:2108.09365v2`): on `EuclideanSpace ℝ (Fin 2)`,
`f x := (x 0) ^ 2 + (3 / 2 : ℝ) * (x 1) ^ 2` is `C²` and satisfies the gradient inner-product
bounds with `μ = 1` and `L = 4` (`0 < μ < L`), yet its Hessian is constant `diagonal ![2, 3]`,
so at `x₀ = EuclideanSpace.single 0 1` and `y₀ = 0`,
`‖hessianMatrix f x₀ - hessianMatrix f y₀‖ = 0 < 1 = μ * ‖x₀ - y₀‖`. -/
theorem erratum_intro_hessian_difference_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (3 / 2 : ℝ) * (x 1) ^ 2
    let μ : ℝ := 1
    let L : ℝ := 4
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y₀ : EuclideanSpace ℝ (Fin 2) := 0
    0 < μ ∧ μ < L ∧ ContDiff ℝ 2 f ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ ∧
          ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), hessianMatrix f x = diagonal ![2, 3]) ∧
      ‖hessianMatrix f x₀ - hessianMatrix f y₀‖ = 0 ∧
      μ * ‖x₀ - y₀‖ = 1 ∧
      ‖hessianMatrix f x₀ - hessianMatrix f y₀‖ < μ * ‖x₀ - y₀‖ := by
  intro f μ L x₀ y₀
  have hf_eq : f = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) *
        ⟪x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (diagonal ![2, 3]) x⟫_ℝ := by
    ext x
    rw [quadForm_finTwo_eq]
    ring
  have hsym : (diagonal (![2, 3] : Fin 2 → ℝ)).IsSymm := isSymm_diagonal _
  have hcd : ContDiff ℝ 2 f := by
    rw [hf_eq]
    exact contDiff_quadForm _
  have hgrad : ∀ x y : EuclideanSpace ℝ (Fin 2),
      μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ ∧
        ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
    intro x y
    rw [hf_eq, quadForm_finTwo_inner_gradient_sub, finTwo_norm_sq_sub]
    dsimp only [μ, L]
    constructor <;> nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 2), hessianMatrix f x = diagonal ![2, 3] := by
    intro x
    rw [hf_eq]
    exact hessianMatrix_quadForm hsym x
  have hnorm_hess : ‖hessianMatrix f x₀ - hessianMatrix f y₀‖ = 0 := by
    rw [hhess x₀, hhess y₀, sub_self, norm_zero]
  have hnorm_x : μ * ‖x₀ - y₀‖ = 1 := by
    dsimp only [μ, x₀, y₀]
    rw [sub_zero, one_mul, EuclideanSpace.single, PiLp.norm_single, norm_one]
  refine ⟨by norm_num, by norm_num, hcd, hgrad, hhess, hnorm_hess, hnorm_x, by linarith⟩

/-! ### 2. Printed Inverse BFGS Formula (`LDQN.tex:29`) -/

/-- Counterexample to the printed inverse BFGS update (`LDQN.tex:29` in `arXiv:2108.09365v2`):
using `(1 - ρ • vecMulVec s y)` on both sides of `H` at `H = 1`, `s = ![1, 0]`, `y = ![1, 1]`
(`0 < y ⬝ᵥ s`) yields a non-symmetric matrix `H⁺` violating the secant equation `H⁺ *ᵥ y = s`,
whereas `Optimization.bfgsInvUpdate H s y` is positive definite and satisfies the secant
equation. -/
theorem erratum_ldqn_printed_inv_bfgs_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let s : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![1, 1]
    let Hplus : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 - (1 / (y ⬝ᵥ s)) • vecMulVec s y) * H *
        (1 - (1 / (y ⬝ᵥ s)) • vecMulVec s y) +
      (1 / (y ⬝ᵥ s)) • vecMulVec s s
    0 < y ⬝ᵥ s ∧
      ¬ Hplus.IsSymm ∧
      Hplus *ᵥ y ≠ s ∧
      (Optimization.bfgsInvUpdate H s y).PosDef ∧
      Optimization.bfgsInvUpdate H s y *ᵥ y = s := by
  intro H s y Hplus
  have hys : y ⬝ᵥ s = 1 := by norm_num [y, s, dotProduct, Fin.sum_univ_two]
  have hys_pos : 0 < y ⬝ᵥ s := by linarith
  have hH01 : Hplus 0 1 = -1 := by
    simp [Hplus, H, s, y, hys, Matrix.mul_apply, Fin.sum_univ_two]
  have hH10 : Hplus 1 0 = 0 := by
    simp [Hplus, H, s, y, hys, Matrix.mul_apply, Fin.sum_univ_two]
  have hnotSymm : ¬ Hplus.IsSymm := fun hsym ↦ by
    have heq := hsym.apply 0 1
    linarith
  have hnotSecant : Hplus *ᵥ y ≠ s := fun hsec ↦ by
    have h0 := congrFun hsec 0
    simp only [Hplus, H, s, y, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0
    norm_num at h0
  have hpd : (Optimization.bfgsInvUpdate H s y).PosDef :=
    Optimization.posDef_bfgsInvUpdate (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) hys_pos
  have hsec : Optimization.bfgsInvUpdate H s y *ᵥ y = s :=
    Optimization.bfgsInvUpdate_mulVec H hys_pos.ne'
  exact ⟨hys_pos, hnotSymm, hnotSecant, hpd, hsec⟩

/-! ### 3. Double Delay Example `D_i^6` (`LDQN.tex:94`) -/

private lemma lastComm_ex_eq {comm : Fin 1 → ℕ → Prop} {t c : ℕ}
    (hct : c ≤ t) (hc : comm 0 c)
    (hub : ∀ s, comm 0 s → s ≤ t → s ≤ c) : lastComm comm 0 t = c := by
  refine le_antisymm ?_ (le_lastComm hct hc)
  rcases Nat.eq_zero_or_pos (lastComm comm 0 t) with hz | hpos
  · rw [hz]
    exact Nat.zero_le _
  · exact hub _ (comm_lastComm_of_pos hpos) (lastComm_le comm 0 t)

/-- Arithmetic discrepancy in the communication-delay example (`LDQN.tex:94` in
`arXiv:2108.09365v2`): for a single worker communicating at `t ∈ {0, 1, 5, 7}`,
`delay comm 0 4 = 3`, `delay comm 0 5 = 0`, `delay comm 0 6 = 1`, `delay comm 0 7 = 0`,
`delay comm 0 8 = 1`, `doubleDelay comm 0 7 = 2`, and `doubleDelay comm 0 8 = 3` hold, whereas
`doubleDelay comm 0 6 = 5 ≠ 6`. -/
theorem erratum_ldqn_double_delay_example :
    let comm : Fin 1 → ℕ → Prop := fun _ t ↦ t = 0 ∨ t = 1 ∨ t = 5 ∨ t = 7
    delay comm 0 4 = 3 ∧
      delay comm 0 5 = 0 ∧
      delay comm 0 6 = 1 ∧
      delay comm 0 7 = 0 ∧
      delay comm 0 8 = 1 ∧
      doubleDelay comm 0 7 = 2 ∧
      doubleDelay comm 0 8 = 3 ∧
      doubleDelay comm 0 6 = 5 ∧
      doubleDelay comm 0 6 ≠ 6 := by
  intro comm
  have hT4 : lastComm comm 0 4 = 1 :=
    lastComm_ex_eq (by omega) (Or.inr (Or.inl rfl)) fun s hs hst ↦ by
      rcases hs with rfl | rfl | rfl | rfl <;> omega
  have hT5 : lastComm comm 0 5 = 5 :=
    lastComm_ex_eq (by omega) (Or.inr (Or.inr (Or.inl rfl))) fun s hs hst ↦ by
      rcases hs with rfl | rfl | rfl | rfl <;> omega
  have hT6 : lastComm comm 0 6 = 5 :=
    lastComm_ex_eq (by omega) (Or.inr (Or.inr (Or.inl rfl))) fun s hs hst ↦ by
      rcases hs with rfl | rfl | rfl | rfl <;> omega
  have hT7 : lastComm comm 0 7 = 7 :=
    lastComm_ex_eq (by omega) (Or.inr (Or.inr (Or.inr rfl))) fun s hs hst ↦ by
      rcases hs with rfl | rfl | rfl | rfl <;> omega
  have hT8 : lastComm comm 0 8 = 7 :=
    lastComm_ex_eq (by omega) (Or.inr (Or.inr (Or.inr rfl))) fun s hs hst ↦ by
      rcases hs with rfl | rfl | rfl | rfl <;> omega
  have hd4 : delay comm 0 4 = 3 := by rw [delay_def, hT4]
  have hd5 : delay comm 0 5 = 0 := by rw [delay_def, hT5]
  have hd6 : delay comm 0 6 = 1 := by rw [delay_def, hT6]
  have hd7 : delay comm 0 7 = 0 := by rw [delay_def, hT7]
  have hd8 : delay comm 0 8 = 1 := by rw [delay_def, hT8]
  have hD6 : doubleDelay comm 0 6 = 5 := by
    rw [doubleDelay_of_lastComm_pos (by omega), hT6, show 5 - 1 = 4 by rfl, hT4]
  have hD7 : doubleDelay comm 0 7 = 2 := by
    rw [doubleDelay_of_lastComm_pos (by omega), hT7, show 7 - 1 = 6 by rfl, hT6]
  have hD8 : doubleDelay comm 0 8 = 3 := by
    rw [doubleDelay_of_lastComm_pos (by omega), hT8, show 7 - 1 = 6 by rfl, hT6]
  exact ⟨hd4, hd5, hd6, hd7, hd8, hD7, hD8, hD6, by omega⟩

/-! ### 4. Variable-`γ` Algorithm 1 and Master SMW Mismatch
(`LDQN.tex:105, 119–132, 155–165, 186–194`) -/

section Alg1Counterexamples

/-- First test displacement `s₁ = ![1, 1]` for Algorithm 1 counterexamples. -/
def alg1S1 : Fin 2 → ℝ := ![1, 1]

/-- Second test displacement `s₂ = ![1, 0]` producing negative `β̃₂`. -/
def alg1S2a : Fin 2 → ℝ := ![1, 0]

/-- Second test displacement `s₂ = ![8, 1]` producing an indefinite `B₂` with positive scalars. -/
def alg1S2b : Fin 2 → ℝ := ![8, 1]

/-- First Algorithm 1 step vector `q₁` for diagonal curvature matrix `Q` and step `s₁`. -/
noncomputable def alg1InitQ (Q : Matrix (Fin 2) (Fin 2) ℝ) (s₁ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let y₁ := Q *ᵥ s₁
  let γ₁ := (y₁ ⬝ᵥ y₁) / (y₁ ⬝ᵥ s₁)
  ldqnLBFGS γ₁ [] s₁

/-- Definitional formula for `Papers.arxiv_2108_09365.alg1InitQ`. -/
@[simp, grind =]
theorem alg1InitQ_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (s₁ : Fin 2 → ℝ) :
    alg1InitQ Q s₁ =
      ldqnLBFGS (((Q *ᵥ s₁) ⬝ᵥ (Q *ᵥ s₁)) / ((Q *ᵥ s₁) ⬝ᵥ s₁)) [] s₁ := rfl

/-- Second Algorithm 1 step vector `q₂` after step `(s₁, s₂)` under per-step rescaling of `γ`. -/
noncomputable def alg1NextQ (Q : Matrix (Fin 2) (Fin 2) ℝ) (s₁ s₂ : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  let y₁ := Q *ᵥ s₁
  let γ₁ := (y₁ ⬝ᵥ y₁) / (y₁ ⬝ᵥ s₁)
  let q₁ := ldqnLBFGS γ₁ [] s₁
  let α₁ := y₁ ⬝ᵥ s₁
  let β₁ := s₁ ⬝ᵥ q₁
  let y₂ := Q *ᵥ s₂
  let γ₂ := (y₂ ⬝ᵥ y₂) / (y₂ ⬝ᵥ s₂)
  ldqnLBFGS γ₂ [(y₁, q₁, α₁, β₁)] s₂

/-- Definitional formula for `Papers.arxiv_2108_09365.alg1NextQ`. -/
@[simp, grind =]
theorem alg1NextQ_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (s₁ s₂ : Fin 2 → ℝ) :
    alg1NextQ Q s₁ s₂ =
      let y₁ := Q *ᵥ s₁
      let q₁ := alg1InitQ Q s₁
      let y₂ := Q *ᵥ s₂
      let γ₂ := (y₂ ⬝ᵥ y₂) / (y₂ ⬝ᵥ s₂)
      ldqnLBFGS γ₂ [(y₁, q₁, y₁ ⬝ᵥ s₁, s₁ ⬝ᵥ q₁)] s₂ := rfl

/-- Two-step Algorithm 1 dense matrix `B₂` after steps `s₁, s₂` under per-step `γ` rescaling. -/
noncomputable def alg1TwoStepMat (Q : Matrix (Fin 2) (Fin 2) ℝ) (s₁ s₂ : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let y₁ := Q *ᵥ s₁
  let γ₁ := (y₁ ⬝ᵥ y₁) / (y₁ ⬝ᵥ s₁)
  let q₁ := ldqnLBFGS γ₁ [] s₁
  let α₁ := y₁ ⬝ᵥ s₁
  let β₁ := s₁ ⬝ᵥ q₁
  let y₂ := Q *ᵥ s₂
  let γ₂ := (y₂ ⬝ᵥ y₂) / (y₂ ⬝ᵥ s₂)
  let q₂ := ldqnLBFGS γ₂ [(y₁, q₁, α₁, β₁)] s₂
  let α₂ := y₂ ⬝ᵥ s₂
  let β₂ := s₂ ⬝ᵥ q₂
  ldqnLBFGSMatrix γ₂ [(y₂, q₂, α₂, β₂), (y₁, q₁, α₁, β₁)]

/-- Definitional formula for `Papers.arxiv_2108_09365.alg1TwoStepMat`. -/
@[simp, grind =]
theorem alg1TwoStepMat_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (s₁ s₂ : Fin 2 → ℝ) :
    alg1TwoStepMat Q s₁ s₂ =
      let y₁ := Q *ᵥ s₁
      let q₁ := alg1InitQ Q s₁
      let y₂ := Q *ᵥ s₂
      let γ₂ := (y₂ ⬝ᵥ y₂) / (y₂ ⬝ᵥ s₂)
      let q₂ := alg1NextQ Q s₁ s₂
      ldqnLBFGSMatrix γ₂ [(y₂, q₂, y₂ ⬝ᵥ s₂, s₂ ⬝ᵥ q₂), (y₁, q₁, y₁ ⬝ᵥ s₁, s₁ ⬝ᵥ q₁)] := rfl

private def alg1Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 100]
private noncomputable def alg1Y1 : Fin 2 → ℝ := alg1Q *ᵥ alg1S1
private noncomputable def alg1G1 : ℝ := (alg1Y1 ⬝ᵥ alg1Y1) / (alg1Y1 ⬝ᵥ alg1S1)
private noncomputable def alg1Q1 : Fin 2 → ℝ := ldqnLBFGS alg1G1 [] alg1S1
private noncomputable def alg1A1 : ℝ := alg1Y1 ⬝ᵥ alg1S1
private noncomputable def alg1B1 : ℝ := alg1S1 ⬝ᵥ alg1Q1

private lemma alg1Step1_props :
    alg1Q.PosDef ∧ alg1Y1 = ![1, 100] ∧ alg1A1 = 101 ∧ alg1G1 = 10001 / 101 ∧
      alg1Q1 = ![10001 / 101, 10001 / 101] ∧ alg1B1 = 20002 / 101 := by
  have hQ : alg1Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hy₁ : alg1Y1 = ![1, 100] := by
    ext i; fin_cases i <;> simp [alg1Y1, alg1Q, alg1S1, mulVec_diagonal]
  have hα₁ : alg1A1 = 101 := by
    rw [alg1A1, hy₁]
    norm_num [alg1S1, dotProduct, Fin.sum_univ_two]
  have hγ₁ : alg1G1 = 10001 / 101 := by
    rw [alg1G1, hy₁]
    norm_num [alg1S1, dotProduct, Fin.sum_univ_two]
  have hq₁ : alg1Q1 = ![10001 / 101, 10001 / 101] := by
    ext i
    rw [alg1Q1, ldqnLBFGS_nil, hγ₁]
    fin_cases i <;> simp [alg1S1]
  have hβ₁ : alg1B1 = 20002 / 101 := by
    rw [alg1B1, hq₁]
    norm_num [alg1S1, dotProduct, Fin.sum_univ_two]
  exact ⟨hQ, hy₁, hα₁, hγ₁, hq₁, hβ₁⟩

private def alg1Q5 : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5]
private noncomputable def alg1Y1_5 : Fin 2 → ℝ := alg1Q5 *ᵥ alg1S1
private noncomputable def alg1G1_5 : ℝ := (alg1Y1_5 ⬝ᵥ alg1Y1_5) / (alg1Y1_5 ⬝ᵥ alg1S1)
private noncomputable def alg1Q1_5 : Fin 2 → ℝ := ldqnLBFGS alg1G1_5 [] alg1S1
private noncomputable def alg1A1_5 : ℝ := alg1Y1_5 ⬝ᵥ alg1S1
private noncomputable def alg1B1_5 : ℝ := alg1S1 ⬝ᵥ alg1Q1_5
private noncomputable def alg1Y2_5 : Fin 2 → ℝ := alg1Q5 *ᵥ alg1S2a
private noncomputable def alg1G2_5 : ℝ := (alg1Y2_5 ⬝ᵥ alg1Y2_5) / (alg1Y2_5 ⬝ᵥ alg1S2a)
private noncomputable def alg1Q2_5 : Fin 2 → ℝ :=
  ldqnLBFGS alg1G2_5 [(alg1Y1_5, alg1Q1_5, alg1A1_5, alg1B1_5)] alg1S2a
private noncomputable def alg1A2_5 : ℝ := alg1Y2_5 ⬝ᵥ alg1S2a
private noncomputable def alg1B2_5 : ℝ := alg1S2a ⬝ᵥ alg1Q2_5

private lemma alg1Step2a_props :
    alg1Q5.PosDef ∧ 0 < alg1G1_5 ∧ 0 < alg1A1_5 ∧ 0 < alg1B1_5 ∧
      0 < alg1G2_5 ∧ 0 < alg1A2_5 ∧ alg1B2_5 = -1 ∧ alg1B2_5 < 0 := by
  have hQ : alg1Q5.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hy₁ : alg1Y1_5 = ![1, 5] := by
    ext i; fin_cases i <;> simp [alg1Y1_5, alg1Q5, alg1S1, mulVec_diagonal]
  have hα₁ : alg1A1_5 = 6 := by
    rw [alg1A1_5, hy₁]
    norm_num [alg1S1, dotProduct, Fin.sum_univ_two]
  have hγ₁ : alg1G1_5 = 13 / 3 := by
    rw [alg1G1_5, hy₁]
    norm_num [alg1S1, dotProduct, Fin.sum_univ_two]
  have hq₁ : alg1Q1_5 = ![13 / 3, 13 / 3] := by
    ext i
    rw [alg1Q1_5, ldqnLBFGS_nil, hγ₁]
    fin_cases i <;> simp [alg1S1]
  have hβ₁ : alg1B1_5 = 26 / 3 := by
    rw [alg1B1_5, hq₁]
    norm_num [alg1S1, dotProduct, Fin.sum_univ_two]
  have hy₂ : alg1Y2_5 = ![1, 0] := by
    ext i; fin_cases i <;> simp [alg1Y2_5, alg1Q5, alg1S2a, mulVec_diagonal]
  have hα₂ : alg1A2_5 = 1 := by
    rw [alg1A2_5, hy₂]
    norm_num [alg1S2a, dotProduct, Fin.sum_univ_two]
  have hγ₂ : alg1G2_5 = 1 := by
    rw [alg1G2_5, hy₂]
    norm_num [alg1S2a, dotProduct, Fin.sum_univ_two]
  have hq₂0 : alg1Q2_5 0 = -1 := by
    rw [alg1Q2_5, ldqnLBFGS_cons, ldqnLBFGS_nil, hγ₂, hy₁, hq₁, hα₁, hβ₁]
    norm_num [alg1S2a, dotProduct, Fin.sum_univ_two]
  have hβ₂ : alg1B2_5 = -1 := by
    rw [alg1B2_5]
    simp only [dotProduct, Fin.sum_univ_two, alg1S2a, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hq₂0]
    ring
  refine ⟨hQ, by linarith, by linarith, by linarith, by linarith, by linarith, hβ₂, by linarith⟩

private noncomputable def alg1Y2b : Fin 2 → ℝ := alg1Q *ᵥ alg1S2b
private noncomputable def alg1G2b : ℝ := (alg1Y2b ⬝ᵥ alg1Y2b) / (alg1Y2b ⬝ᵥ alg1S2b)
private noncomputable def alg1Q2b : Fin 2 → ℝ :=
  ldqnLBFGS alg1G2b [(alg1Y1, alg1Q1, alg1A1, alg1B1)] alg1S2b
private noncomputable def alg1A2b : ℝ := alg1Y2b ⬝ᵥ alg1S2b
private noncomputable def alg1B2b : ℝ := alg1S2b ⬝ᵥ alg1Q2b
private noncomputable def alg1B2Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  ldqnLBFGSMatrix alg1G2b
    [(alg1Y2b, alg1Q2b, alg1A2b, alg1B2b), (alg1Y1, alg1Q1, alg1A1, alg1B1)]

private lemma alg1Step2b_props :
    alg1Y2b = ![8, 100] ∧ alg1A2b = 164 ∧ alg1G2b = 2516 / 41 ∧
      alg1Q2b 0 = 384343 / 8282 ∧ alg1Q2b 1 = -2296537 / 8282 ∧ alg1B2b = 778207 / 8282 := by
  obtain ⟨_, hy₁, hα₁, _, hq₁, hβ₁⟩ := alg1Step1_props
  have hy₂ : alg1Y2b = ![8, 100] := by
    ext i; fin_cases i <;> simp [alg1Y2b, alg1Q, alg1S2b, mulVec_diagonal]
  have hα₂ : alg1A2b = 164 := by
    rw [alg1A2b, hy₂]
    norm_num [alg1S2b, dotProduct, Fin.sum_univ_two]
  have hγ₂ : alg1G2b = 2516 / 41 := by
    rw [alg1G2b, hy₂]
    norm_num [alg1S2b, dotProduct, Fin.sum_univ_two]
  have hq₂0 : alg1Q2b 0 = 384343 / 8282 := by
    rw [alg1Q2b, ldqnLBFGS_cons, ldqnLBFGS_nil, hγ₂, hy₁, hq₁, hα₁, hβ₁]
    norm_num [alg1S2b, dotProduct, Fin.sum_univ_two]
  have hq₂1 : alg1Q2b 1 = -2296537 / 8282 := by
    rw [alg1Q2b, ldqnLBFGS_cons, ldqnLBFGS_nil, hγ₂, hy₁, hq₁, hα₁, hβ₁]
    norm_num [alg1S2b, dotProduct, Fin.sum_univ_two]
  have hβ₂ : alg1B2b = 778207 / 8282 := by
    rw [alg1B2b]
    simp only [dotProduct, Fin.sum_univ_two, alg1S2b, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hq₂0, hq₂1]
    norm_num
  exact ⟨hy₂, hα₂, hγ₂, hq₂0, hq₂1, hβ₂⟩

private lemma alg1Indef_entries :
    alg1B2Mat 0 0 = -34363820057 / 3222555187 ∧
      alg1B2Mat 0 1 = 300691001952 / 3222555187 ∧
      alg1B2Mat 1 0 = 300691001952 / 3222555187 ∧
      alg1B2Mat 1 1 = -2083272496916 / 3222555187 := by
  obtain ⟨_, hy₁, hα₁, _, hq₁, hβ₁⟩ := alg1Step1_props
  obtain ⟨hy₂, hα₂, hγ₂, hq₂0, hq₂1, hβ₂⟩ := alg1Step2b_props
  have hB2_eq : ∀ i j : Fin 2,
      alg1B2Mat i j = ldqnPairUpdate (ldqnPairUpdate (alg1G2b • 1) alg1Y1 alg1Q1 alg1A1 alg1B1)
        alg1Y2b alg1Q2b alg1A2b alg1B2b i j := by
    intro i j
    rw [alg1B2Mat, ldqnLBFGSMatrix_cons, ldqnLBFGSMatrix_cons, ldqnLBFGSMatrix_nil]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hB2_eq, ldqnPairUpdate_apply, ldqnPairUpdate_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hγ₂, hy₁, hq₁, hα₁, hβ₁, hy₂, hα₂, hβ₂]
      simp only [hq₂0, hq₂1]
      norm_num

private lemma alg1Indef_props :
    alg1Q.PosDef ∧ 0 < alg1G1 ∧ 0 < alg1A1 ∧ 0 < alg1B1 ∧
      0 < alg1G2b ∧ 0 < alg1A2b ∧ 0 < alg1B2b ∧
      alg1B2Mat 0 0 < 0 ∧ ¬ alg1B2Mat.PosSemidef := by
  obtain ⟨hQ, _, hα₁, hγ₁, _, hβ₁⟩ := alg1Step1_props
  obtain ⟨_, hα₂, hγ₂, _, _, hβ₂⟩ := alg1Step2b_props
  obtain ⟨hB₂00, _, _, _⟩ := alg1Indef_entries
  have hB₂00_neg : alg1B2Mat 0 0 < 0 := by linarith
  have hnotPSD : ¬ alg1B2Mat.PosSemidef := fun hpsd ↦ by
    have hdiag := hpsd.diag_nonneg (i := 0)
    linarith
  refine ⟨hQ, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    hB₂00_neg, hnotPSD⟩

private lemma alg1MasterSMW_props :
    let B_tot₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      ldqnLBFGSMatrix alg1G1 [(alg1Y1, alg1Q1, alg1A1, alg1B1)] + 1
    let B_tot₂ : Matrix (Fin 2) (Fin 2) ℝ := alg1B2Mat + 1
    let smwInv : Matrix (Fin 2) (Fin 2) ℝ :=
      smwStepTwo (smwStepOne B_tot₁⁻¹ alg1Y2b alg1A2b) alg1Q2b alg1B2b
    B_tot₁.PosDef ∧ 0 < alg1G1 ∧ 0 < alg1A1 ∧ 0 < alg1B1 ∧
      0 < alg1G2b ∧ 0 < alg1A2b ∧ 0 < alg1B2b ∧
      B_tot₂ * smwInv ≠ 1 ∧ smwInv ≠ B_tot₂⁻¹ := by
  intro B_tot₁ B_tot₂ smwInv
  obtain ⟨_, hy₁, hα₁, hγ₁, hq₁, hβ₁⟩ := alg1Step1_props
  obtain ⟨hy₂, hα₂, hγ₂, hq₂0, hq₂1, hβ₂⟩ := alg1Step2b_props
  obtain ⟨hB₂00, hB₂01, hB₂10, hB₂11⟩ := alg1Indef_entries
  have hB₀₁_pd : (ldqnLBFGSMatrix alg1G1 [(alg1Y1, alg1Q1, alg1A1, alg1B1)]).PosDef := by
    have hq₁_mul : alg1Q1 = (alg1G1 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ alg1S1 := by
      rw [alg1Q1, ldqnLBFGS_nil, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h1 : ldqnLBFGSMatrix alg1G1 [(alg1Y1, alg1Q1, alg1A1, alg1B1)] =
        Optimization.bfgsUpdate (alg1G1 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) alg1S1 alg1Y1 := by
      rw [ldqnLBFGSMatrix_cons, ldqnLBFGSMatrix_nil]
      exact ldqnPairUpdate_eq_bfgsUpdate _ _ _ _ _ _ hq₁_mul rfl rfl
    rw [h1]
    have hs₁_ne : alg1S1 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [alg1S1] at h0
    have hys₁_pos : 0 < alg1Y1 ⬝ᵥ alg1S1 := by change 0 < alg1A1; linarith
    exact Optimization.posDef_bfgsUpdate
      ((Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by linarith)) hs₁_ne hys₁_pos
  have hB_tot₁_pd : B_tot₁.PosDef :=
    hB₀₁_pd.add (Matrix.PosDef.one (n := Fin 2) (R := ℝ))
  have hB_tot₁_entries :
      B_tot₁ 0 0 = 10205 / 202 ∧ B_tot₁ 0 1 = -9801 / 202 ∧
      B_tot₁ 1 0 = -9801 / 202 ∧ B_tot₁ 1 1 = 30203 / 202 := by
    have hsplit : ∀ i j : Fin 2,
        B_tot₁ i j = ldqnPairUpdate (alg1G1 • 1) alg1Y1 alg1Q1 alg1A1 alg1B1 i j +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j ↦ by
      dsimp only [B_tot₁]
      rw [ldqnLBFGSMatrix_cons, ldqnLBFGSMatrix_nil, Matrix.add_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsplit 0 0, ldqnPairUpdate_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      rw [hγ₁, hy₁, hq₁, hα₁, hβ₁]
      norm_num
    · rw [hsplit 0 1, ldqnPairUpdate_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hγ₁, hy₁, hq₁, hα₁, hβ₁]
      norm_num
    · rw [hsplit 1 0, ldqnPairUpdate_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hγ₁, hy₁, hq₁, hα₁, hβ₁]
      norm_num
    · rw [hsplit 1 1, ldqnPairUpdate_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      rw [hγ₁, hy₁, hq₁, hα₁, hβ₁]
      norm_num
  have hB_tot₁_inv_entries :
      B_tot₁⁻¹ 0 0 = 30203 / 1050307 ∧ B_tot₁⁻¹ 0 1 = 9801 / 1050307 ∧
      B_tot₁⁻¹ 1 0 = 9801 / 1050307 ∧ B_tot₁⁻¹ 1 1 = 10205 / 1050307 := by
    let invMat : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 1050307 : ℝ) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (30203 : ℝ) else 9801)
        else (if j = 0 then 9801 else 10205)
    have hinv : B_tot₁⁻¹ = invMat := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · change B_tot₁ 0 0 * invMat 0 0 + B_tot₁ 0 1 * invMat 1 0 =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        rw [hB_tot₁_entries.1, hB_tot₁_entries.2.1]
        simp only [invMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
        norm_num
      · change B_tot₁ 0 0 * invMat 0 1 + B_tot₁ 0 1 * invMat 1 1 =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
        rw [hB_tot₁_entries.1, hB_tot₁_entries.2.1]
        simp only [invMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
        norm_num
      · change B_tot₁ 1 0 * invMat 0 0 + B_tot₁ 1 1 * invMat 1 0 =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
        rw [hB_tot₁_entries.2.2.1, hB_tot₁_entries.2.2.2]
        simp only [invMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
        norm_num
      · change B_tot₁ 1 0 * invMat 0 1 + B_tot₁ 1 1 * invMat 1 1 =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
        rw [hB_tot₁_entries.2.2.1, hB_tot₁_entries.2.2.2]
        simp only [invMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
        norm_num
    rw [hinv]
    refine ⟨by simp [invMat]; norm_num, by simp [invMat]; norm_num,
      by simp [invMat]; norm_num, by simp [invMat]; norm_num⟩
  have hBinv_y2 :
      (B_tot₁⁻¹ *ᵥ alg1Y2b) 0 = 1221724 / 1050307 ∧
      (B_tot₁⁻¹ *ᵥ alg1Y2b) 1 = 1098908 / 1050307 := by
    refine ⟨?_, ?_⟩
    · rw [mulVec, dotProduct, Fin.sum_univ_two, hy₂]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        hB_tot₁_inv_entries.1, hB_tot₁_inv_entries.2.1]
      norm_num
    · rw [mulVec, dotProduct, Fin.sum_univ_two, hy₂]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        hB_tot₁_inv_entries.2.2.1, hB_tot₁_inv_entries.2.2.2]
      norm_num
  have hU_entries :
      smwStepOne B_tot₁⁻¹ alg1Y2b alg1A2b 0 0 = 1743323 / 72978735 ∧
      smwStepOne B_tot₁⁻¹ alg1Y2b alg1A2b 0 1 = 361441 / 72978735 ∧
      smwStepOne B_tot₁⁻¹ alg1Y2b alg1A2b 1 0 = 361441 / 72978735 ∧
      smwStepOne B_tot₁⁻¹ alg1Y2b alg1A2b 1 1 = 421637 / 72978735 := by
    have hdot : alg1Y2b ⬝ᵥ (B_tot₁⁻¹ *ᵥ alg1Y2b) = 119664592 / 1050307 := by
      rw [dotProduct, Fin.sum_univ_two, hBinv_y2.1, hBinv_y2.2, hy₂]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [smwStepOne_apply, hdot, hα₂, hBinv_y2.1, hB_tot₁_inv_entries.1]
      norm_num
    · rw [smwStepOne_apply, hdot, hα₂, hBinv_y2.1, hBinv_y2.2, hB_tot₁_inv_entries.2.1]
      norm_num
    · rw [smwStepOne_apply, hdot, hα₂, hBinv_y2.1, hBinv_y2.2, hB_tot₁_inv_entries.2.2.1]
      norm_num
    · rw [smwStepOne_apply, hdot, hα₂, hBinv_y2.2, hB_tot₁_inv_entries.2.2.2]
      norm_num
  have hUq2 :
      (smwStepOne B_tot₁⁻¹ alg1Y2b alg1A2b *ᵥ alg1Q2b) 0 = -80014319014 / 302204941635 ∧
      (smwStepOne B_tot₁⁻¹ alg1Y2b alg1A2b *ᵥ alg1Q2b) 1 = -414693826403 / 302204941635 := by
    refine ⟨?_, ?_⟩
    · rw [mulVec, dotProduct, Fin.sum_univ_two, hU_entries.1, hU_entries.2.1, hq₂0, hq₂1]
      norm_num
    · rw [mulVec, dotProduct, Fin.sum_univ_two, hU_entries.2.2.1, hU_entries.2.2.2, hq₂0, hq₂1]
      norm_num
  have hsmw :
      smwInv 0 0 = 4055504945583407 / 171607192894580041 ∧
      smwInv 1 0 = 622580719541616 / 171607192894580041 := by
    have hdot : alg1Q2b ⬝ᵥ (smwStepOne B_tot₁⁻¹ alg1Y2b alg1A2b *ᵥ alg1Q2b) =
        921606772593268609 / 2502861326621070 := by
      rw [dotProduct, Fin.sum_univ_two, hUq2.1, hUq2.2, hq₂0, hq₂1]
      norm_num
    refine ⟨?_, ?_⟩
    · dsimp only [smwInv]
      rw [smwStepTwo_apply, hdot, hβ₂, hUq2.1, hU_entries.1]
      norm_num
    · dsimp only [smwInv]
      rw [smwStepTwo_apply, hdot, hβ₂, hUq2.1, hUq2.2, hU_entries.2.2.1]
      norm_num
  have hB2_entries :
      B_tot₂ 0 0 = -31141264870 / 3222555187 ∧
      B_tot₂ 0 1 = 300691001952 / 3222555187 ∧
      B_tot₂ 1 0 = 300691001952 / 3222555187 ∧
      B_tot₂ 1 1 = -2080049941729 / 3222555187 := by
    dsimp only [B_tot₂]
    simp only [Matrix.add_apply, Matrix.one_apply]
    rw [hB₂00, hB₂01, hB₂10, hB₂11]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hprod00 : (B_tot₂ * smwInv) 0 0 ≠ 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hB2_entries.1, hB2_entries.2.1, hsmw.1, hsmw.2]
    norm_num
  have hnotOne : B_tot₂ * smwInv ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp only [Matrix.one_apply_eq] at h00
    exact hprod00 h00
  have hdet₂ : B_tot₂.det ≠ 0 := by
    rw [Matrix.det_fin_two, hB2_entries.1, hB2_entries.2.1, hB2_entries.2.2.1, hB2_entries.2.2.2]
    norm_num
  have hnotInv : smwInv ≠ B_tot₂⁻¹ := fun h ↦ by
    apply hnotOne
    rw [h]
    exact Matrix.mul_nonsing_inv B_tot₂ (isUnit_iff_ne_zero.mpr hdet₂)
  exact ⟨hB_tot₁_pd, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, hnotOne, hnotInv⟩

end Alg1Counterexamples

/-- Counterexample showing Algorithm 1 (`LDQN.tex:105, 119–132, 186–194` in `arXiv:2108.09365v2`)
can produce a negative curvature scalar `β̃₂` when `γ` is recomputed per step: for
`Q = diagonal ![1, 5]` (`Q.PosDef`), `s₁ = ![1, 1]`, `y₁ = Q *ᵥ s₁`, `s₂ = ![1, 0]`,
`y₂ = Q *ᵥ s₂`, all preceding scalars `γ₁, α₁, β̃₁, γ₂, α₂` are strictly positive, yet
`β̃₂ = s₂ ⬝ᵥ ldqnLBFGS γ₂ [(y₁, q₁, α₁, β̃₁)] s₂ = -1 < 0`. -/
theorem erratum_ldqn_alg1_negative_beta_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5]
    let y₁ := Q *ᵥ alg1S1
    let γ₁ := (y₁ ⬝ᵥ y₁) / (y₁ ⬝ᵥ alg1S1)
    let q₁ := alg1InitQ Q alg1S1
    let y₂ := Q *ᵥ alg1S2a
    let γ₂ := (y₂ ⬝ᵥ y₂) / (y₂ ⬝ᵥ alg1S2a)
    let q₂ := alg1NextQ Q alg1S1 alg1S2a
    Q.PosDef ∧ 0 < γ₁ ∧ 0 < y₁ ⬝ᵥ alg1S1 ∧ 0 < alg1S1 ⬝ᵥ q₁ ∧
      0 < γ₂ ∧ 0 < y₂ ⬝ᵥ alg1S2a ∧
      alg1S2a ⬝ᵥ q₂ = -1 ∧ alg1S2a ⬝ᵥ q₂ < 0 :=
  alg1Step2a_props

/-- Counterexample showing Algorithm 1 (`LDQN.tex:105, 119–132, 186–194` in `arXiv:2108.09365v2`)
can produce a non-positive-semidefinite Hessian matrix even when every scalar `γ₁, α₁, β̃₁, γ₂, α₂,
β̃₂` is strictly positive: with `Q = diagonal ![1, 100]`, `s₁ = ![1, 1]`, `s₂ = ![8, 1]`, the
resulting matrix `B₂ = ldqnLBFGSMatrix γ₂ [(y₂, q₂, α₂, β̃₂), (y₁, q₁, α₁, β̃₁)]` has
`B₂ 0 0 < 0` and fails `PosSemidef`. -/
theorem erratum_ldqn_alg1_indefinite_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 100]
    let y₁ := Q *ᵥ alg1S1
    let γ₁ := (y₁ ⬝ᵥ y₁) / (y₁ ⬝ᵥ alg1S1)
    let q₁ := alg1InitQ Q alg1S1
    let y₂ := Q *ᵥ alg1S2b
    let γ₂ := (y₂ ⬝ᵥ y₂) / (y₂ ⬝ᵥ alg1S2b)
    let q₂ := alg1NextQ Q alg1S1 alg1S2b
    let B₂ := alg1TwoStepMat Q alg1S1 alg1S2b
    Q.PosDef ∧ 0 < γ₁ ∧ 0 < y₁ ⬝ᵥ alg1S1 ∧ 0 < alg1S1 ⬝ᵥ q₁ ∧
      0 < γ₂ ∧ 0 < y₂ ⬝ᵥ alg1S2b ∧ 0 < alg1S2b ⬝ᵥ q₂ ∧
      B₂ 0 0 < 0 ∧ ¬ B₂.PosSemidef :=
  alg1Indef_props

/-- Counterexample to the master Sherman–Morrison–Woodbury inverse maintenance (`LDQN.tex:155–165,
210–212` in `arXiv:2108.09365v2`) under per-step rescaling of `γ`: for `n = 2` workers (worker `0`
running Algorithm 1 on `Q = diagonal ![1, 100]` with `s₁ = ![1, 1]`, `s₂ = ![8, 1]`, worker `1`
fixed at `B₁ = 1`), all step scalars `γ₁, α₁, β̃₁, γ₂, α₂, β̃₂` are strictly positive and
`B_tot^1` is positive definite, yet the master rank-two SMW matrix `smwInv` fails to invert
`B_tot^2` (`B_tot^2 * smwInv ≠ 1` and `smwInv ≠ (B_tot^2)⁻¹`), in contrast to
`Papers.arxiv_2108_09365.inv_ldqn_rankTwo_eq_smwStepTwo` when `γ` is held fixed and no pair is
evicted.
-/
theorem erratum_ldqn_master_smw_mismatch :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 100]
    let y₁ := Q *ᵥ alg1S1
    let γ₁ := (y₁ ⬝ᵥ y₁) / (y₁ ⬝ᵥ alg1S1)
    let q₁ := alg1InitQ Q alg1S1
    let α₁ := y₁ ⬝ᵥ alg1S1
    let β₁ := alg1S1 ⬝ᵥ q₁
    let y₂ := Q *ᵥ alg1S2b
    let γ₂ := (y₂ ⬝ᵥ y₂) / (y₂ ⬝ᵥ alg1S2b)
    let q₂ := alg1NextQ Q alg1S1 alg1S2b
    let α₂ := y₂ ⬝ᵥ alg1S2b
    let β₂ := alg1S2b ⬝ᵥ q₂
    let B_tot₁ : Matrix (Fin 2) (Fin 2) ℝ := ldqnLBFGSMatrix γ₁ [(y₁, q₁, α₁, β₁)] + 1
    let B_tot₂ : Matrix (Fin 2) (Fin 2) ℝ := alg1TwoStepMat Q alg1S1 alg1S2b + 1
    let smwInv : Matrix (Fin 2) (Fin 2) ℝ := smwStepTwo (smwStepOne B_tot₁⁻¹ y₂ α₂) q₂ β₂
    B_tot₁.PosDef ∧ 0 < γ₁ ∧ 0 < α₁ ∧ 0 < β₁ ∧ 0 < γ₂ ∧ 0 < α₂ ∧ 0 < β₂ ∧
      B_tot₂ * smwInv ≠ 1 ∧ smwInv ≠ B_tot₂⁻¹ :=
  alg1MasterSMW_props

/-! ### 5. Iterate Inequality `\eqref{Ineq: Iterate}` (`Appendix.tex:7`) -/

/-- Counterexample showing that `\eqref{Ineq: Iterate}` (`Appendix.tex:7` in `arXiv:2108.09365v2`)
is missing a factor of `n`: for `n = 2, d = 2`, `Q = diagonal ![1, 2]`,
`f i x = (1 / 2) * ⟪x, Matrix.toEuclideanCLM Q x⟫_ℝ`, `xStar = 0`, `B i = Q`, `η = 3 / 4`, and
`z i = EuclideanSpace.single 0 1`, the true residual norm squared is `1 / 16` whereas the printed
RHS evaluates to `1 / 32 < 1 / 16`. -/
theorem erratum_appendix_iterate_ineq_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Q x⟫_ℝ
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Q
    let η : ℝ := 3 / 4
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    (∀ i : Fin 2, ContDiff ℝ 2 (f i)) ∧
      (∑ i : Fin 2, B i).det ≠ 0 ∧
      IsMinOn (avgObjective f) Set.univ xStar ∧
      ‖ldqnMasterStep B z (fun i ↦ gradient (f i) (z i)) η - xStar‖ ^ 2 = 1 / 16 ∧
      (∑ i : Fin 2,
          ‖(∑ j : Fin 2, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))‖ ^ 2) *
          (⨆ i : Fin 2, ‖z i - xStar‖ ^ 2) = 1 / 32 ∧
      (∑ i : Fin 2,
          ‖(∑ j : Fin 2, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))‖ ^ 2) *
          (⨆ i : Fin 2, ‖z i - xStar‖ ^ 2) <
        ‖ldqnMasterStep B z (fun i ↦ gradient (f i) (z i)) η - xStar‖ ^ 2 := by
  intro Q f xStar B η z
  have hsym : Q.IsSymm := isSymm_diagonal _
  have hf_cd : ∀ i : Fin 2, ContDiff ℝ 2 (f i) := fun _ ↦ contDiff_quadForm Q
  have hsumB : ∑ i : Fin 2, B i = diagonal ![2, 4] := by
    ext i j
    simp only [Fin.sum_univ_two, B, Matrix.add_apply, Q]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdet : (∑ i : Fin 2, B i).det ≠ 0 := by
    rw [hsumB, Matrix.det_diagonal]
    norm_num
  have hmin : IsMinOn (avgObjective f) Set.univ xStar := by
    intro x _
    have h0 : avgObjective f xStar = 0 := by
      simp [avgObjective_apply, f, xStar]
    have hx : 0 ≤ avgObjective f x := by
      rw [avgObjective_apply]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      dsimp only [f]
      rw [quadForm_finTwo_eq]
      positivity
    rw [h0]
    exact hx
  have hsumB_inv : (∑ j : Fin 2, B j)⁻¹ = diagonal ![1 / 2, 1 / 4] := by
    rw [hsumB]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hterm : ∀ i : Fin 2,
      (∑ j : Fin 2, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i)) =
        diagonal ![1 / 8, 1 / 8] := by
    intro i
    rw [hsumB_inv, avgHessian_quadForm hsym]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [B, Q, η, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hlhs : ‖ldqnMasterStep B z (fun i ↦ gradient (f i) (z i)) η - xStar‖ ^ 2 = 1 / 16 := by
    rw [ldqnMasterStep_sub_eq_of_isMinOn (by norm_num) hf_cd hdet hmin]
    have hvec :
        (∑ i : Fin 2,
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
              ((∑ j : Fin 2, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))) (z i - xStar)) =
          (1 / 4 : ℝ) • EuclideanSpace.single 0 1 := by
      have hsummand : ∀ i : Fin 2,
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
            ((∑ j : Fin 2, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))) (z i - xStar) =
          (1 / 8 : ℝ) • EuclideanSpace.single 0 1 := fun i ↦ by
        rw [hterm i]
        ext k
        simp only [Matrix.ofLp_toEuclideanCLM, mulVec_diagonal, z, xStar, sub_zero,
          PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.ofLp_single]
        fin_cases k <;> simp
      rw [Fin.sum_univ_two, hsummand 0, ← add_smul]
      norm_num
    rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num), EuclideanSpace.single,
      PiLp.norm_single, norm_one, mul_one]
    norm_num
  have hrhs_mat : ∀ i : Fin 2,
      ‖(∑ j : Fin 2, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))‖ = 1 / 8 := fun i ↦ by
    rw [hterm i, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ by
      fin_cases k <;> norm_num) ?_
    have h0 := norm_le_pi_norm (![1 / 8, 1 / 8] : Fin 2 → ℝ) 0
    simpa using h0
  have hsup : (⨆ i : Fin 2, ‖z i - xStar‖ ^ 2) = 1 := by
    have hconst : (fun i : Fin 2 ↦ ‖z i - xStar‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext i
      dsimp only [z, xStar]
      rw [sub_zero, EuclideanSpace.single, PiLp.norm_single, norm_one, one_pow]
    rw [hconst, ciSup_const]
  have hrhs :
      (∑ i : Fin 2,
          ‖(∑ j : Fin 2, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))‖ ^ 2) *
          (⨆ i : Fin 2, ‖z i - xStar‖ ^ 2) = 1 / 32 := by
    rw [Fin.sum_univ_two, hrhs_mat 0, hsup]
    norm_num
  refine ⟨hf_cd, hdet, hmin, hlhs, hrhs, by linarith⟩

/-- Repaired iterate norm-squared inequality for `\eqref{Ineq: Iterate}` (`Appendix.tex:7` in
`arXiv:2108.09365v2`), restoring the missing factor `n` from Cauchy–Schwarz
(`_root_.sq_sum_le_card_mul_sum_sq`). -/
theorem repaired_appendix_iterate_ineq {n d : ℕ}
    {B : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {z : Fin n → EuclideanSpace ℝ (Fin d)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i))
    (hdet : (∑ i : Fin n, B i).det ≠ 0)
    (hgrad0 : ∑ i : Fin n, gradient (f i) xStar = 0) :
    let maxNormSq : ℝ := ⨆ i : Fin n, ‖z i - xStar‖ ^ 2
    ‖ldqnMasterStep B z (fun i ↦ gradient (f i) (z i)) η - xStar‖ ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n,
        ‖(∑ j : Fin n, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))‖ ^ 2) *
        maxNormSq := by
  intro maxNormSq
  set A : Fin n → Matrix (Fin d) (Fin d) ℝ :=
    fun i ↦ (∑ j : Fin n, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))
  rw [ldqnMasterStep_sub_eq hf hdet hgrad0]
  have hnorm_sum :
      ‖∑ i : Fin n, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A i) (z i - xStar)‖ ≤
        ∑ i : Fin n, ‖A i‖ * ‖z i - xStar‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hle := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A i)).le_opNorm (z i - xStar)
    rwa [Matrix.l2_opNorm_toEuclideanCLM] at hle
  have hsq :
      ‖∑ i : Fin n, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A i) (z i - xStar)‖ ^ 2 ≤
        (∑ i : Fin n, ‖A i‖ * ‖z i - xStar‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  have hcs :
      (∑ i : Fin n, ‖A i‖ * ‖z i - xStar‖) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, (‖A i‖ * ‖z i - xStar‖) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (_root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i ↦ ‖A i‖ * ‖z i - xStar‖))
  have hbdd : BddAbove (Set.range fun j : Fin n ↦ ‖z j - xStar‖ ^ 2) :=
    (Set.finite_range _).bddAbove
  have hterm :
      ∑ i : Fin n, (‖A i‖ * ‖z i - xStar‖) ^ 2 ≤
        (∑ i : Fin n, ‖A i‖ ^ 2) * maxNormSq := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_ciSup hbdd i) (sq_nonneg _)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    ‖∑ i : Fin n, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A i) (z i - xStar)‖ ^ 2
        ≤ (∑ i : Fin n, ‖A i‖ * ‖z i - xStar‖) ^ 2 := hsq
    _ ≤ (n : ℝ) * ∑ i : Fin n, (‖A i‖ * ‖z i - xStar‖) ^ 2 := hcs
    _ ≤ (n : ℝ) * ((∑ i : Fin n, ‖A i‖ ^ 2) * maxNormSq) :=
        mul_le_mul_of_nonneg_left hterm hn_nonneg
    _ = (n : ℝ) * (∑ i : Fin n, ‖A i‖ ^ 2) * maxNormSq := by ring

/-! ### 6. Loewner-Interval Matrix Convexity Bound (`Appendix.tex:17`) -/

/-- Counterexample to the Loewner-interval supremum bound `\eqref{eq-mat-cvx-bounds}`
(`Appendix.tex:17` in `arXiv:2108.09365v2`): for `B = diagonal ![1, 100]`, `Γ = (2 • B)⁻¹`,
`L_A = B`, `U_A = 2 • B`, and symmetric `A` with entries `A 0 0 = 3 / 2`, `A 0 1 = A 1 0 = 4`,
`A 1 1 = 150`, all four matrices are positive definite with `L_A ≤ A ≤ U_A` and
`L_A * Γ ^ 2 * L_A ≤ U_A * Γ ^ 2 * U_A`, yet `(A * Γ ^ 2 * A) 1 1 = 73 / 16 > 1`, so
`A * Γ ^ 2 * A` is not Loewner-bounded by either `U_A * Γ ^ 2 * U_A` or `L_A * Γ ^ 2 * L_A`. -/
theorem erratum_appendix_matrix_convexity_interval_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 100]
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := (2 • B)⁻¹
    let L_A : Matrix (Fin 2) (Fin 2) ℝ := B
    let U_A : Matrix (Fin 2) (Fin 2) ℝ := 2 • B
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (3 / 2 : ℝ) else 4)
        else (if j = 0 then 4 else 150)
    L_A.PosDef ∧ A.PosDef ∧ U_A.PosDef ∧ Γ.PosDef ∧
      L_A ≤ A ∧ A ≤ U_A ∧
      L_A * Γ ^ 2 * L_A ≤ U_A * Γ ^ 2 * U_A ∧
      (A * Γ ^ 2 * A) 1 1 = 73 / 16 ∧
      (U_A * Γ ^ 2 * U_A) 1 1 = 1 ∧
      ¬ (A * Γ ^ 2 * A ≤ U_A * Γ ^ 2 * U_A) ∧
      ¬ (A * Γ ^ 2 * A ≤ L_A * Γ ^ 2 * L_A) := by
  intro B Γ L_A U_A A
  have hB : B.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hU_eq : U_A = diagonal ![2, 200] := by
    ext i j
    dsimp only [U_A]
    rw [two_smul]
    fin_cases i <;> fin_cases j <;> simp [B] <;> norm_num
  have hU : U_A.PosDef := by
    rw [hU_eq]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΓ : Γ.PosDef := hU.inv
  have hA_sym : A.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hA : A.PosDef := posDef_finTwo hA_sym (by norm_num [A]) (by norm_num [A])
  have hLA : L_A ≤ A := by
    rw [Matrix.le_iff]
    refine (posDef_finTwo (Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [A, L_A, B])
      (by norm_num [A, L_A, B]) (by norm_num [A, L_A, B])).posSemidef
  have hAU : A ≤ U_A := by
    rw [Matrix.le_iff, hU_eq]
    refine (posDef_finTwo (Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [A])
      (by norm_num [A]) (by norm_num [A])).posSemidef
  have hΓ_eq : Γ = diagonal ![1 / 2, 1 / 200] := by
    dsimp only [Γ]
    rw [show 2 • B = U_A from rfl, hU_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hΨL : L_A * Γ ^ 2 * L_A = (1 / 4 : ℝ) • 1 := by
    rw [hΓ_eq, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L_A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hΨU : U_A * Γ ^ 2 * U_A = 1 := by
    rw [hU_eq, hΓ_eq, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hΨLU : L_A * Γ ^ 2 * L_A ≤ U_A * Γ ^ 2 * U_A := by
    rw [hΨL, hΨU, Matrix.le_iff]
    have hdiff : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 4 : ℝ) • 1 = (3 / 4 : ℝ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hdiff]
    exact (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  have hΨA11 : (A * Γ ^ 2 * A) 1 1 = 73 / 16 := by
    rw [hΓ_eq, sq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, A, Matrix.of_apply, diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hΨU11 : (U_A * Γ ^ 2 * U_A) 1 1 = 1 := by
    rw [hΨU]
    simp
  have hnotU : ¬ (A * Γ ^ 2 * A ≤ U_A * Γ ^ 2 * U_A) := fun hle ↦ by
    have hdiag := (Matrix.le_iff.mp hle).diag_nonneg (i := 1)
    rw [Matrix.sub_apply, hΨU11, hΨA11] at hdiag
    linarith
  have hnotL : ¬ (A * Γ ^ 2 * A ≤ L_A * Γ ^ 2 * L_A) := fun hle ↦ by
    have hdiag := (Matrix.le_iff.mp hle).diag_nonneg (i := 1)
    rw [Matrix.sub_apply, hΨL, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      hΨA11] at hdiag
    linarith
  exact ⟨hB, hA, hU, hΓ, hLA, hAU, hΨLU, hΨA11, hΨU11, hnotU, hnotL⟩

/-! ### 7. Non-Commuting Product Eigenvalue Bound (`Appendix.tex:27, 32`) -/

/-- Counterexample to the non-commuting product eigenvalue bound `\eqref{ineq-lambda-max}`
(`Appendix.tex:27, 32` in `arXiv:2108.09365v2`): for `n = 2, d = 2`, `B₁ = diagonal ![1, 100]`,
`B₂ = Matrix.of (fun i j : Fin 2 ↦ if i = j then (50 : ℝ) else 49)`, and `Γ = (B₁ + B₂)⁻¹`, both
`B₁` and `B₂` satisfy `1 • 1 ≤ Bᵢ ≤ 100 • 1` (hence are positive definite with spectrum in
`[1, 100]`), yet `(B₁ * Γ ^ 2 * B₁) 1 1 = 50020000 / 27552001 > 1 > (100 / 101) ^ 2`, so
`¬ (B₁ * Γ ^ 2 * B₁ ≤ ((100 : ℝ) ^ 2 / (100 + (2 - 1) * 1) ^ 2) • 1)`. -/
theorem erratum_appendix_lambda_max_counterexample :
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 100]
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (50 : ℝ) else 49
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := (B₁ + B₂)⁻¹
    B₁.PosDef ∧ B₂.PosDef ∧
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B₁ ∧ B₁ ≤ (100 : ℝ) • 1 ∧
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B₂ ∧ B₂ ≤ (100 : ℝ) • 1 ∧
      (B₁ * Γ ^ 2 * B₁) 1 1 = 50020000 / 27552001 ∧
      1 < (B₁ * Γ ^ 2 * B₁) 1 1 ∧
      ((100 : ℝ) ^ 2 / (100 + ((2 : ℝ) - 1) * 1) ^ 2) < 1 ∧
      ¬ (B₁ * Γ ^ 2 * B₁ ≤ ((100 : ℝ) ^ 2 / (100 + ((2 : ℝ) - 1) * 1) ^ 2) • 1) := by
  intro B₁ B₂ Γ
  have hB₁ : B₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB₂_sym : B₂.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hB₂ : B₂.PosDef := posDef_finTwo hB₂_sym (by norm_num [B₂]) (by norm_num [B₂])
  have hlo1 : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B₁ := by
    rw [Matrix.le_iff]
    have hd : B₁ - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![0, 99] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₁]; norm_num
    rw [hd]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hhi1 : B₁ ≤ (100 : ℝ) • 1 := by
    rw [Matrix.le_iff]
    have hd : (100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B₁ = diagonal ![99, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₁]; norm_num
    rw [hd]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hlo2 : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B₂ := by
    rw [Matrix.le_iff]
    refine posSemidef_finTwo (Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [B₂])
      (by norm_num [B₂]) (by norm_num [B₂])
  have hhi2 : B₂ ≤ (100 : ℝ) • 1 := by
    rw [Matrix.le_iff]
    refine (posDef_finTwo (Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [B₂])
      (by norm_num [B₂]) (by norm_num [B₂])).posSemidef
  have hΓ_eq : Γ = (1 / 5249 : ℝ) •
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (150 : ℝ) else -49)
        else (if j = 0 then -49 else 51) := by
    dsimp only [Γ]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₁, B₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hval11 : (B₁ * Γ ^ 2 * B₁) 1 1 = 50020000 / 27552001 := by
    rw [hΓ_eq, sq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, B₁,
      diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have hnotLe : ¬ (B₁ * Γ ^ 2 * B₁ ≤ ((100 : ℝ) ^ 2 / (100 + ((2 : ℝ) - 1) * 1) ^ 2) • 1) := by
    intro hle
    have hdiag := (Matrix.le_iff.mp hle).diag_nonneg (i := 1)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      hval11] at hdiag
    norm_num at hdiag
  exact ⟨hB₁, hB₂, hlo1, hhi1, hlo2, hhi2, hval11, by linarith, by norm_num, hnotLe⟩

/-! ### 8. Printed Rate Bound (`Appendix.tex:47`) and `t > 0` Boundary (`LDQN.tex:252`) -/

/-- Counterexample to the printed rate bound `\eqref{ineq:rate}` (`Appendix.tex:47` in
`arXiv:2108.09365v2`): for `n = 2, d = 2`, `Q = diagonal ![1, 10]` (`μ = 1, L = 10, κ = 10`),
`B i = Q` (`lamD = 1, lamU = 10, κ̃ = 10`), `ε_d = 99 / 100`, `ε_u = 101 / 100`, and `η = 98 / 100`,
Assumptions 1 and 2, the accuracy condition `\eqref{cond: epsilon_wo_n}`, and the stepsize interval
`η ∈ ((1 / ε_d) * (1 - 1 / (ε * κ)), 2 / (ε_d + ε_u))` all hold, yet the printed right-hand side
of `\eqref{ineq:rate}` evaluates to `128 > 1`. -/
theorem erratum_appendix_rate_bound_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 10]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Q x⟫_ℝ
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Q
    let μ : ℝ := 1
    let L : ℝ := 10
    let κ : ℝ := L / μ
    let lamD : ℝ := 1
    let lamU : ℝ := 10
    let κtilde : ℝ := lamU / lamD
    let ε_d : ℝ := 99 / 100
    let ε_u : ℝ := 101 / 100
    let ε : ℝ := ε_u / ε_d
    let η : ℝ := 98 / 100
    let printedRHS : ℝ :=
      ((2 : ℝ) * κtilde ^ 2 / (κtilde + (2 : ℝ) - 1) ^ 2) *
        max ((1 - η * (L / lamD)) ^ 2) ((1 - η * (μ / lamD)) ^ 2)
    0 < μ ∧ μ < L ∧ 0 < lamD ∧ lamD < lamU ∧ 0 < ε_d ∧ ε_d < ε_u ∧
      (∀ i : Fin 2, ContDiff ℝ 2 (f i)) ∧
      (∀ i : Fin 2, ∀ x y : EuclideanSpace ℝ (Fin 2),
        μ * ‖x - y‖ ^ 2 ≤ ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ∧
          ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2) ∧
      (∀ i : Fin 2, (B i).PosDef ∧ lamD • 1 ≤ B i ∧ B i ≤ lamU • 1) ∧
      (∀ i : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
        ε_d • 1 ≤ (CFC.sqrt (B i))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i))⁻¹ ∧
          (CFC.sqrt (B i))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i))⁻¹ ≤ ε_u • 1) ∧
      ε < (1 / 2 : ℝ) * (1 + 1 / κ + Real.sqrt ((1 + 1 / κ) ^ 2 + 4 / κ)) ∧
      (1 / ε_d) * (1 - 1 / (ε * κ)) < η ∧ η < 2 / (ε_d + ε_u) ∧
      printedRHS = 128 ∧ 1 < printedRHS := by
  intro Q f B μ L κ lamD lamU κtilde ε_d ε_u ε η printedRHS
  have hQ : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsym : Q.IsSymm := isSymm_diagonal _
  have hcd : ∀ i : Fin 2, ContDiff ℝ 2 (f i) := fun _ ↦ contDiff_quadForm Q
  have hgrad : ∀ i : Fin 2, ∀ x y : EuclideanSpace ℝ (Fin 2),
      μ * ‖x - y‖ ^ 2 ≤ ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ∧
        ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
    intro _ x y
    dsimp only [f, Q, μ, L]
    rw [quadForm_finTwo_inner_gradient_sub, finTwo_norm_sq_sub]
    constructor <;> nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hB_bounds : ∀ i : Fin 2, (B i).PosDef ∧ lamD • 1 ≤ B i ∧ B i ≤ lamU • 1 := by
    intro i
    refine ⟨hQ, ?_, ?_⟩
    · rw [Matrix.le_iff]
      have hd : B i - lamD • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![0, 9] := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [B, Q, lamD] ; norm_num
      rw [hd]
      exact Matrix.PosSemidef.diagonal fun k ↦ by fin_cases k <;> norm_num
    · rw [Matrix.le_iff]
      have hd : lamU • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B i = diagonal ![9, 0] := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [B, Q, lamU] ; norm_num
      rw [hd]
      exact Matrix.PosSemidef.diagonal fun k ↦ by fin_cases k <;> norm_num
  have hassump2 : ∀ i : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
      ε_d • 1 ≤ (CFC.sqrt (B i))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i))⁻¹ ∧
        (CFC.sqrt (B i))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i))⁻¹ ≤ ε_u • 1 := by
    intro i x
    have hhess : hessianMatrix (f i) x = Q := hessianMatrix_quadForm hsym x
    have hid : (CFC.sqrt (B i))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i))⁻¹ = 1 := by
      dsimp only [B]
      rw [hhess]
      exact cfcSqrt_inv_mul_self_inv hQ
    rw [hid]
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff]
      have hd : (1 : Matrix (Fin 2) (Fin 2) ℝ) - ε_d • 1 = (1 / 100 : ℝ) • 1 := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [ε_d] <;> norm_num
      rw [hd]
      exact (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
    · rw [Matrix.le_iff]
      have hd : ε_u • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = (1 / 100 : ℝ) • 1 := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [ε_u] <;> norm_num
      rw [hd]
      exact (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  have hε_cond : ε < (1 / 2 : ℝ) * (1 + 1 / κ + Real.sqrt ((1 + 1 / κ) ^ 2 + 4 / κ)) := by
    have hsqrt_gt : (12 / 10 : ℝ) < Real.sqrt ((1 + 1 / κ) ^ 2 + 4 / κ) := by
      rw [Real.lt_sqrt (by norm_num)]
      dsimp only [κ, L, μ]
      norm_num
    have hε_val : ε = 101 / 99 := by dsimp only [ε, ε_u, ε_d]; norm_num
    have hκ_val : κ = 10 := by dsimp only [κ, L, μ]; norm_num
    rw [hε_val, hκ_val]
    linarith
  have hη_lo : (1 / ε_d) * (1 - 1 / (ε * κ)) < η := by
    dsimp only [ε_d, ε, ε_u, κ, L, μ, η]
    norm_num
  have hη_hi : η < 2 / (ε_d + ε_u) := by
    dsimp only [ε_d, ε_u, η]
    norm_num
  have hrhs_eq : printedRHS = 128 := by
    dsimp only [printedRHS, κtilde, lamU, lamD, η, L, μ]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hcd, hgrad, hB_bounds, hassump2, hε_cond, hη_lo, hη_hi, hrhs_eq, by linarith⟩

/-- Counterexample to the `t > 0` boundary in Assumption 2 (`LDQN.tex:252` in
`arXiv:2108.09365v2`): when `(B i t)⁻¹/² * hessianMatrix (f i) x * (B i t)⁻¹/²` is constrained
only for `t > 0`, `B i 0` remains an arbitrary positive-definite matrix; with `n = 2, d = 2`,
`f i x = (1 / 2) * (‖x‖ ^ 2 + (x 1) ^ 2)` (`μ = 1, L = 2`), `B i 0 = (1 / 100) • 1`,
`B i (t + 1) = diagonal ![1, 2]`, `η = 1`, `x₀ = EuclideanSpace.single 0 1`, and `xStar = 0`,
all `t > 0` satisfy `1 / 2 • 1 ≤ ... ≤ 2 • 1` (and `(B i t).PosDef` for all `t`), yet the
step from `t = 0` expands the residual norm by a factor of `99`. -/
theorem erratum_assump2_t_zero_counterexample :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 + (x 1) ^ 2)
    let B : Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ t ↦ match t with | 0 => (1 / 100 : ℝ) • 1 | _ + 1 => diagonal ![1, 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    (∀ i : Fin 2, ContDiff ℝ 2 (f i)) ∧
      (∀ i : Fin 2, ∀ x y : EuclideanSpace ℝ (Fin 2),
        1 * ‖x - y‖ ^ 2 ≤ ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ∧
          ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ≤ 2 * ‖x - y‖ ^ 2) ∧
      (∀ i t, (B i t).PosDef) ∧
      (∀ i t, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 2),
        (1 / 2 : ℝ) • 1 ≤ (CFC.sqrt (B i t))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i t))⁻¹ ∧
          (CFC.sqrt (B i t))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i t))⁻¹ ≤ (2 : ℝ) • 1) ∧
      IsMinOn (avgObjective f) Set.univ xStar ∧
      ‖ldqnMasterStep (fun i ↦ B i 0) (fun _ ↦ x₀) (fun i ↦ gradient (f i) x₀) 1 - xStar‖ =
        99 * ‖x₀ - xStar‖ := by
  intro f B x₀ xStar
  set Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  have hQ : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsym : Q.IsSymm := isSymm_diagonal _
  have hf_eq : ∀ i : Fin 2, f i = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Q x⟫_ℝ := fun _ ↦ by
    ext x
    dsimp only [f]
    rw [quadForm_finTwo_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  have hcd : ∀ i : Fin 2, ContDiff ℝ 2 (f i) := fun i ↦ by
    rw [hf_eq i]
    exact contDiff_quadForm Q
  have hgrad : ∀ i : Fin 2, ∀ x y : EuclideanSpace ℝ (Fin 2),
      1 * ‖x - y‖ ^ 2 ≤ ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ∧
        ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ≤ 2 * ‖x - y‖ ^ 2 := by
    intro i x y
    rw [hf_eq i, quadForm_finTwo_inner_gradient_sub, finTwo_norm_sq_sub]
    constructor <;> nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hpd : ∀ i t, (B i t).PosDef := fun i t ↦ by
    cases t with
    | zero => exact (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
    | succ k => exact hQ
  have hassump2 : ∀ i t, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) • 1 ≤ (CFC.sqrt (B i t))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i t))⁻¹ ∧
        (CFC.sqrt (B i t))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i t))⁻¹ ≤ (2 : ℝ) • 1 := by
    intro i t ht x
    cases t with
    | zero => exact (lt_irrefl 0 ht).elim
    | succ k =>
      have hhess : hessianMatrix (f i) x = Q := by
        rw [hf_eq i]
        exact hessianMatrix_quadForm hsym x
      have hid :
          (CFC.sqrt (B i (k + 1)))⁻¹ * hessianMatrix (f i) x * (CFC.sqrt (B i (k + 1)))⁻¹ =
            1 := by
        dsimp only [B]
        rw [hhess]
        exact cfcSqrt_inv_mul_self_inv hQ
      rw [hid]
      refine ⟨?_, ?_⟩
      · rw [Matrix.le_iff]
        have hd : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp <;> norm_num
        rw [hd]
        exact (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
      · rw [Matrix.le_iff]
        have hd : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = 1 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp <;> norm_num
        rw [hd]
        exact Matrix.PosSemidef.one
  have hmin : IsMinOn (avgObjective f) Set.univ xStar := by
    intro x _
    have h0 : avgObjective f xStar = 0 := by simp [avgObjective_apply, f, xStar]
    have hx : 0 ≤ avgObjective f x := by
      rw [avgObjective_apply]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      dsimp only [f]
      positivity
    rw [h0]
    exact hx
  have hsumB0 : (∑ i : Fin 2, B i 0) = (1 / 50 : ℝ) • 1 := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [B] <;> norm_num
  have hdet0 : (∑ i : Fin 2, B i 0).det ≠ 0 := by
    rw [hsumB0, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hsumB0_inv : (∑ j : Fin 2, B j 0)⁻¹ = (50 : ℝ) • 1 := by
    rw [hsumB0]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  have hstep :
      ‖ldqnMasterStep (fun i ↦ B i 0) (fun _ ↦ x₀) (fun i ↦ gradient (f i) x₀) 1 - xStar‖ =
        99 * ‖x₀ - xStar‖ := by
    rw [ldqnMasterStep_sub_eq_of_isMinOn (by norm_num) hcd hdet0 hmin]
    have hvec :
        (∑ i : Fin 2,
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
              ((∑ j : Fin 2, B j 0)⁻¹ * (B i 0 - (1 : ℝ) • avgHessian (f i) xStar x₀))
              (x₀ - xStar)) =
          (-99 : ℝ) • EuclideanSpace.single 0 1 := by
      have hsummand : ∀ i : Fin 2,
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
            ((∑ j : Fin 2, B j 0)⁻¹ * (B i 0 - (1 : ℝ) • avgHessian (f i) xStar x₀))
            (x₀ - xStar) =
          (-99 / 2 : ℝ) • EuclideanSpace.single 0 1 := fun i ↦ by
        have havg : avgHessian (f i) xStar x₀ = Q := by
          rw [hf_eq i]
          exact avgHessian_quadForm hsym xStar x₀
        rw [hsumB0_inv, havg, one_smul]
        ext k
        simp only [Matrix.ofLp_toEuclideanCLM, x₀, xStar, sub_zero, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.ofLp_single]
        fin_cases k <;>
          simp [B, Q, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply] ; norm_num
      rw [Fin.sum_univ_two, hsummand 0, ← add_smul]
      norm_num
    simp only [one_smul] at hvec ⊢
    rw [hvec, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg]
    dsimp only [x₀, xStar]
    rw [sub_zero]
  exact ⟨hcd, hgrad, hpd, hassump2, hmin, hstep⟩

end Papers.arxiv_2108_09365
