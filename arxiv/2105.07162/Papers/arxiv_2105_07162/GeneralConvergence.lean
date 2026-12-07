module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Zhihua Zhang,
   Xiangyu Chang, "Explicit Superlinear Convergence Rates of The SR1 Algorithm",
   arXiv:2105.07162, https://arxiv.org/abs/2105.07162. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07162.GeneralMinimization

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 4.2 (Part 2): Superlinear Convergence of SR1_CS and Logistic Witness

Formalization of Theorem 6 (``), Corollary 7 (``), and a concrete
non-quadratic regularized logistic regression witness (``) from Sections 4.2 and 5
of Haishan Ye, Dachao Lin, Zhihua Zhang, and Xiangyu Chang, *Explicit Superlinear Convergence Rates
of The SR1 Algorithm* (`arXiv:2105.07162v3`), in Lean with standard axioms:

1. **Correction-factor geometric decay and partial-sum bounds**:
   `sr1CSFactor_sub_one_le`, `sr1CSFactor_le_five_div_four`, and partial-sum bounds
   `∑ i ∈ Finset.range k, (a_i - 1) ≤ Real.log (3 / 2)`.
2. **One-step log-determinant potential inequality**:
   `Real.log (1 + 1 * (g_{i+1}^2 / g_i^2)) ≤ V(J_i, tildeG_i) - V(J_{i+1}, tildeG_{i+1}) +`
   `2 n ln a_{i+1} + ln a_i + (4 / 3) (a_i - 1)`, avoiding any `k ≤ n` restriction when summing
   over `k` iterations.
3. **Explicit superlinear convergence rate (Theorem 6, ``)**:
   `λ_f(x_k) ≤ (exp((2 n ln(e κ)) / k) - 1)^{k / 2} √(3 κ) λ_f(x_0)` for all `1 ≤ k`.
4. **Explicit polynomial-factor superlinear rate (Corollary 7, ``)**:
   `λ_f(x_k) ≤ ((4 n ln(e κ)) / k)^{k / 2} √(3 κ) λ_f(x_0)` for all `k > 4 n ln(e κ) / ln 2`.
5. **Non-quadratic `Fin 2` regularized logistic regression witness**:
   `regLogistic2D` and `regLogistic2D_sr1CS_witness` instantiating strong self-concordance,
   smoothness and strong convexity, non-quadraticity, local initialization, and Theorems 4, 6, and
   Corollary 7.

## Main declarations

- `Papers.arxiv_2105_07162.sr1CS_superlinear_rate`
- `Papers.arxiv_2105_07162.sr1CS_superlinear_rate_explicit`
- `Papers.arxiv_2105_07162.sr1CS_superlinear_rate_of_isStronglySelfConcordant`
- `Papers.arxiv_2105_07162.sr1CS_superlinear_rate_explicit_of_isStronglySelfConcordant`
- `Papers.arxiv_2105_07162.regLogisticObj`
- `Papers.arxiv_2105_07162.regLogistic2D`
- `Papers.arxiv_2105_07162.regLogistic2D_eq_regLogisticObj`
- `Papers.arxiv_2105_07162.regLogistic2D_sr1CS_witness`
- `Papers.arxiv_2105_07162.regLogistic2D_thm6_proof_step_counterexample`

## Source correspondence

Read against `sr1.tex` (`arXiv:2105.07162v3`):

- Section 4.2, Theorem 6 (``, ``, ``, ``):
  `sr1CS_superlinear_rate`, `sr1CS_superlinear_rate_of_isStronglySelfConcordant`.
- Section 4.2, Corollary 7 (``):
  `sr1CS_superlinear_rate_explicit`, `sr1CS_superlinear_rate_explicit_of_isStronglySelfConcordant`.
- Section 5 (``):
  `regLogisticObj`, `regLogistic2D`, `regLogistic2D_eq_regLogisticObj`,
  `regLogistic2D_sr1CS_witness`.

## Formalization notes

- **Section 4.2, Proof of Theorem 6 (``, `sr1.tex` lines 1180–1189 of
  `arXiv:2105.07162v3`)**: In the displayed inequality chain bounding
  `∑_{i=0}^{k-1} ln(1 + g_{i+1}^2 / g_i^2)`, replacing
  `∑_{i=0}^{k-1} ln(2 a_i) = k ln 2 + ∑_{i=0}^{k-1} ln a_i` by
  `n ln 2 + ∑_{i=0}^{k-1} (a_i - 1)` fails whenever `k > n` (including the entire superlinear
  regime `k > 2 n ln(e κ) / ln 2`), as witnessed on `regLogistic2D` at `k = 5 > n = 2` by
  `regLogistic2D_thm6_proof_step_counterexample`; moreover, bounding
  `V(J_0, \tilde{G}_0) ≤ (9n/8) ln κ` instead of `n ln((9/8) κ)` fails near `κ = 1`. Theorem 6
  itself holds verbatim for all `1 ≤ k` (`sr1CS_superlinear_rate`) via the `(1 - δ_i)`
  one-step factor and `V(J_0, \tilde{G}_0) ≤ n ln((17/16) κ)`.
-/

@[expose] public section

namespace Papers.arxiv_2105_07162

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### 1. Superlinear Convergence Rate of `SR1_CS` (Theorem 6 & Corollary 7) -/

section SuperlinearRate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma log_three_div_two_le_nine_div_twenty_two : Real.log (3 / 2) ≤ 9 / 22 := by
  have hexp : (3 / 2 : ℝ) ≤ Real.exp (9 / 22) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (9 / 22 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum ⊢
    linarith
  calc Real.log (3 / 2) ≤ Real.log (Real.exp (9 / 22)) := Real.log_le_log (by norm_num) hexp
    _ = 9 / 22 := Real.log_exp _

private lemma log_three_div_two_le_half : Real.log (3 / 2) ≤ 1 / 2 :=
  log_three_div_two_le_nine_div_twenty_two.trans (by norm_num)

private lemma log_three_div_two_gt_two_fifths : (2 / 5 : ℝ) < Real.log (3 / 2) := by
  have hexp : Real.exp (2 / 5 : ℝ) < 3 / 2 := by
    have h1 := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
    rw [abs_le] at h1
    norm_num at h1 ⊢
    linarith
  calc (2 / 5 : ℝ) = Real.log (Real.exp (2 / 5)) := (Real.log_exp _).symm
    _ < Real.log (3 / 2) := Real.log_lt_log (Real.exp_pos _) hexp

private lemma sum_pow_one_sub_inv_two_mul_le {κ : ℝ} (hκ : 1 ≤ κ) (k : ℕ) :
    (∑ i ∈ Finset.range k, (1 - 1 / (2 * κ)) ^ i) ≤ 2 * κ * (1 - (1 - 1 / (2 * κ)) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : 2 * κ * (1 - (1 - 1 / (2 * κ)) ^ k) + (1 - 1 / (2 * κ)) ^ k =
        2 * κ * (1 - (1 - 1 / (2 * κ)) ^ k * (1 - 1 / (2 * κ))) := by
      field_simp [show κ ≠ 0 by linarith]; ring
    linarith

private lemma sum_pow_one_sub_inv_two_mul_le_two_mul {κ : ℝ} (hκ : 1 ≤ κ) (k : ℕ) :
    (∑ i ∈ Finset.range k, (1 - 1 / (2 * κ)) ^ i) ≤ 2 * κ := by
  have hq_nn : 0 ≤ 1 - 1 / (2 * κ) := by
    have : 1 / (2 * κ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  have hpow_nn : 0 ≤ (1 - 1 / (2 * κ)) ^ k := pow_nonneg hq_nn k
  have h1 := sum_pow_one_sub_inv_two_mul_le hκ k
  nlinarith

private lemma sr1CSFactor_sub_one_le [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    (i : ℕ) :
    sr1CSFactor f M L x₀ i - 1 ≤
      (1 - 1 / (2 * conditionNumber μ L)) ^ (i - 1) *
        ((9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * conditionNumber μ L))) := by
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  have hκ : 1 ≤ conditionNumber μ L := hstand.2.2.1
  have hM : 0 ≤ M := hf.nonneg
  set κ : ℝ := conditionNumber μ L
  set q : ℝ := 1 - 1 / (2 * κ)
  set lam0 : ℝ := Optimization.newtonDecrement f x₀
  have hlam0_nn : 0 ≤ lam0 := Optimization.newtonDecrement_nonneg f x₀
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have : 1 / (2 * κ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  have hq_le_one : q ≤ 1 := sub_le_self 1 (by positivity)
  have hMlam_eighth : M * lam0 ≤ 1 / 8 := by
    calc M * lam0 ≤ Real.log (3 / 2) / (4 * κ) := hloc
      _ ≤ (1 / 2) / (4 * κ) := div_le_div_of_nonneg_right log_three_div_two_le_half (by positivity)
      _ = 1 / (8 * κ) := by ring
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlog_nn : 0 ≤ Real.log (3 / 2) / (4 * κ) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  cases i with
  | zero =>
    have hr0 := (sr1CS_local_stability hμ hf hH hloc 0).2.2.2.1
    rw [pow_zero, one_mul] at hr0
    simp only [Nat.zero_sub, pow_zero, one_mul, sr1CSFactor_def, sr1CSPrevRadius_zero, mul_zero,
      zero_div, add_zero, add_sub_cancel_left]
    have hMr0_nn : 0 ≤ M * sr1CSRadius f M L x₀ 0 :=
      mul_nonneg hM (sr1CSRadius_nonneg f M L x₀ 0)
    have hMr0 : M * sr1CSRadius f M L x₀ 0 ≤ M * lam0 :=
      mul_le_mul_of_nonneg_left hr0 hM
    linarith
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hrm := (sr1CS_local_stability hμ hf hH hloc m).2.2.2.1
    have hrm1 := (sr1CS_local_stability hμ hf hH hloc (m + 1)).2.2.2.1
    rw [sr1CSFactor_def, sr1CSPrevRadius_succ]
    set a : ℝ := M * sr1CSRadius f M L x₀ m / 2
    set b : ℝ := M * sr1CSRadius f M L x₀ (m + 1) / 2
    have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg hM (sr1CSRadius_nonneg f M L x₀ m)) two_pos.le
    have hb_nn : 0 ≤ b :=
      div_nonneg (mul_nonneg hM (sr1CSRadius_nonneg f M L x₀ (m + 1))) two_pos.le
    have ha_le : a ≤ q ^ m * (M * lam0 / 2) := by
      have hm := mul_le_mul_of_nonneg_left hrm hM
      dsimp only [a]; linarith
    have hb_le : b ≤ q ^ (m + 1) * (M * lam0 / 2) := by
      have hm := mul_le_mul_of_nonneg_left hrm1 hM
      dsimp only [b]; linarith
    have hqm_nn : 0 ≤ q ^ m := pow_nonneg hq_nn m
    have hb_le_a : b ≤ q ^ m * (M * lam0 / 2) := by
      have hqp : q ^ (m + 1) ≤ q ^ m := by
        rw [pow_succ]; exact mul_le_of_le_one_right hqm_nn hq_le_one
      exact hb_le.trans (mul_le_mul_of_nonneg_right hqp (by positivity))
    have ha_sixteenth : a ≤ 1 / 16 := by
      have hqm1 : q ^ m ≤ 1 := pow_le_one₀ hq_nn hq_le_one
      calc a ≤ q ^ m * (M * lam0 / 2) := ha_le
        _ ≤ 1 * (M * lam0 / 2) := mul_le_mul_of_nonneg_right hqm1 (by positivity)
        _ ≤ 1 / 16 := by linarith
    have hab_le : a * b ≤ (1 / 16 : ℝ) * b :=
      mul_le_mul_of_nonneg_right ha_sixteenth hb_nn
    have hsum_le : (1 + a) * (1 + b) - 1 ≤ q ^ m * ((9 / 8 : ℝ) * (M * lam0)) := by
      have h1 : (1 + a) * (1 + b) - 1 = a + b + a * b := by ring
      have h2 : q ^ m * (M * lam0 / 2) + (17 / 16 : ℝ) * (q ^ m * (M * lam0 / 2)) ≤
          q ^ m * ((9 / 8 : ℝ) * (M * lam0)) := by
        have h3 : q ^ m * (M * lam0 / 2) + (17 / 16 : ℝ) * (q ^ m * (M * lam0 / 2)) =
            q ^ m * ((33 / 32 : ℝ) * (M * lam0)) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hqm_nn
      linarith
    have h98 : (9 / 8 : ℝ) * (M * lam0) ≤ (9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * κ)) :=
      mul_le_mul_of_nonneg_left hloc (by norm_num)
    exact hsum_le.trans (mul_le_mul_of_nonneg_left h98 hqm_nn)

private lemma sr1CSFactor_le_five_div_four [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    (i : ℕ) :
    sr1CSFactor f M L x₀ i ≤ 5 / 4 := by
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  have hκ : 1 ≤ conditionNumber μ L := hstand.2.2.1
  have hsub := sr1CSFactor_sub_one_le hμ hf hH hloc i
  have hq_nn : 0 ≤ 1 - 1 / (2 * conditionNumber μ L) := by
    have : 1 / (2 * conditionNumber μ L) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  have hq_le : (1 - 1 / (2 * conditionNumber μ L)) ^ (i - 1) ≤ 1 :=
    pow_le_one₀ hq_nn (sub_le_self 1 (by positivity))
  have hdiv : (9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * conditionNumber μ L)) ≤ 1 / 4 := by
    calc (9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * conditionNumber μ L))
        ≤ (9 / 8 : ℝ) * ((1 / 2) / (4 * conditionNumber μ L)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right log_three_div_two_le_half (by positivity)) (by norm_num)
      _ = 9 / (64 * conditionNumber μ L) := by ring
      _ ≤ 9 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      _ ≤ 1 / 4 := by norm_num
  have hlog_nn : 0 ≤ (9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * conditionNumber μ L)) :=
    mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
  have hprod : (1 - 1 / (2 * conditionNumber μ L)) ^ (i - 1) *
      ((9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * conditionNumber μ L))) ≤ 1 / 4 := by
    nlinarith
  linarith

private lemma prevAvgHessian_le_factor_smul_avgHessian {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) (L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSPrevAvgHessian f M L x₀ k ≤
      sr1CSFactor f M L x₀ k • sr1CSAvgHessian f M L x₀ k := by
  have hc1 : 0 ≤ 1 + M * sr1CSPrevRadius f M L x₀ k / 2 := by
    have := hf.nonneg; have := sr1CSPrevRadius_nonneg f M L x₀ k; positivity
  have h1 : sr1CSPrevAvgHessian f M L x₀ k ≤
      (1 + M * sr1CSPrevRadius f M L x₀ k / 2) •
        Optimization.hessianMat f (sr1CSIter f M L x₀ k) := by
    cases k with
    | zero => simp
    | succ m =>
      have hr := (hf.averageHessianMat_sandwich_right
        (sr1CSIter f M L x₀ m) (sr1CSIter f M L x₀ (m + 1))).2
      rw [sr1CSIter_succ_sub, ← sr1CSRadius_def, ← sr1CSAvgHessian_def] at hr
      simpa only [sr1CSPrevRadius_succ, sr1CSPrevAvgHessian_succ] using hr
  have h2 : Optimization.hessianMat f (sr1CSIter f M L x₀ k) ≤
      (1 + M * sr1CSRadius f M L x₀ k / 2) • sr1CSAvgHessian f M L x₀ k := by
    have hc2 : 0 < 1 + M * sr1CSRadius f M L x₀ k / 2 := by
      have := hf.nonneg; have := sr1CSRadius_nonneg f M L x₀ k; positivity
    have hl := (hf.averageHessianMat_sandwich_left
      (sr1CSIter f M L x₀ k) (sr1CSIter f M L x₀ (k + 1))).1
    rw [sr1CSIter_succ_sub, ← sr1CSRadius_def, ← sr1CSAvgHessian_def] at hl
    have hs := smul_le_smul_of_nonneg_left hl hc2.le
    rwa [smul_smul, mul_inv_cancel₀ hc2.ne', one_smul] at hs
  have h3 := smul_le_smul_of_nonneg_left h2 hc1
  rw [smul_smul] at h3
  exact h1.trans h3

private lemma sr1CS_logDetPotential_step [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    (i : ℕ) :
    let g : ℕ → ℝ := fun j ↦ matrixNorm (sr1CSMat f M L x₀ j)⁻¹
      (gradient f (sr1CSIter f M L x₀ j)).ofLp
    Real.log (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2)) ≤
      logDetPotential (sr1CSAvgHessian f M L x₀ i) (sr1CSCorrMat f M L x₀ i) -
        logDetPotential (sr1CSAvgHessian f M L x₀ (i + 1)) (sr1CSCorrMat f M L x₀ (i + 1)) +
        2 * (Fintype.card ι : ℝ) * Real.log (sr1CSFactor f M L x₀ (i + 1)) +
        Real.log (sr1CSFactor f M L x₀ i) +
        (4 / 3 : ℝ) * (sr1CSFactor f M L x₀ i - 1) := by
  intro g
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  have hJpos : ∀ x y, (Optimization.averageHessianMat f x y).PosDef := hstand.2.2.2.2.2.2
  have hM : 0 ≤ M := hf.nonneg
  set Ji := sr1CSAvgHessian f M L x₀ i
  set Ji1 := sr1CSAvgHessian f M L x₀ (i + 1)
  set Gi := sr1CSMat f M L x₀ i
  set Gi1 := sr1CSMat f M L x₀ (i + 1)
  set tGi := sr1CSCorrMat f M L x₀ i
  set tGi1 := sr1CSCorrMat f M L x₀ (i + 1)
  set ai := sr1CSFactor f M L x₀ i
  set ai1 := sr1CSFactor f M L x₀ (i + 1)
  set ui := (sr1CSDir f M L x₀ i).ofLp
  have hJi_pos : Ji.PosDef := hJpos _ _
  have hJi1_pos : Ji1.PosDef := hJpos _ _
  obtain ⟨-, hJi_tGi, hGi_pos⟩ := sr1CS_unconditional_invariant hμ hf hH x₀ i
  obtain ⟨-, hJi1_tGi1, hGi1_pos⟩ := sr1CS_unconditional_invariant hμ hf hH x₀ (i + 1)
  have hai_ge : 1 ≤ ai := one_le_sr1CSFactor hM L x₀ i
  have hai_pos : 0 < ai := sr1CSFactor_pos hM L x₀ i
  have hai_le : ai ≤ 5 / 4 := sr1CSFactor_le_five_div_four hμ hf hH hloc i
  have hai1_ge : 1 ≤ ai1 := one_le_sr1CSFactor hM L x₀ (i + 1)
  have hai1_pos : 0 < ai1 := sr1CSFactor_pos hM L x₀ (i + 1)
  have hGi1_eq : Gi1 = sr1Update Ji tGi ui := rfl
  have htGi_pos : tGi.PosDef := posDef_of_le hJi_pos hJi_tGi
  have htGi1_pos : tGi1.PosDef := posDef_of_le hJi1_pos hJi1_tGi1
  have hp2 : logDetPotential Ji Gi1 - logDetPotential Ji tGi1 =
      -(Fintype.card ι : ℝ) * Real.log ai1 := by
    have h := logDetPotential_sub_smul_right hJi_pos hGi1_pos hai1_pos
    change logDetPotential Ji Gi1 - logDetPotential Ji tGi1 = _ at h
    linarith
  have hp3 : -(Fintype.card ι : ℝ) * Real.log ai1 ≤
      logDetPotential Ji tGi1 - logDetPotential Ji1 tGi1 := by
    have hJJ := prevAvgHessian_le_factor_smul_avgHessian hf L x₀ (i + 1)
    rw [sr1CSPrevAvgHessian_succ] at hJJ
    exact neg_card_mul_log_le_logDetPotential_sub_left hJi_pos hJi1_pos htGi1_pos hai1_pos hJJ
  by_cases hgi0 : (gradient f (sr1CSIter f M L x₀ i)).ofLp = 0
  · have hui0 : ui = 0 := by
      dsimp only [ui]; rw [sr1CSDir_ofLp, hgi0, Matrix.mulVec_zero, neg_zero]
    have hxi1 : sr1CSIter f M L x₀ (i + 1) = sr1CSIter f M L x₀ i := by
      have hu0 : sr1CSDir f M L x₀ i = 0 := (WithLp.ofLp_eq_zero _).mp hui0
      rw [sr1CSIter_succ, hu0, add_zero]
    have hgi1_0 : g (i + 1) = 0 := by
      dsimp only [g]; rw [hxi1, hgi0, matrixNorm_zero]
    have hlhs : Real.log (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2)) = 0 := by
      rw [hgi1_0]; simp
    have hV1 : 0 ≤ logDetPotential Ji tGi - logDetPotential Ji Gi1 := by
      rw [hGi1_eq, logDetPotential_sub_sr1Update hJi_pos hJi_tGi ui]
      exact Real.log_nonneg (by linarith [sq_nonneg (sr1Measure Ji tGi ui)])
    have hlog_ai1_nn : 0 ≤ Real.log ai1 := Real.log_nonneg hai1_ge
    have hlog_ai_nn : 0 ≤ Real.log ai := Real.log_nonneg hai_ge
    have hn_nn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    have hV_split : logDetPotential Ji tGi - logDetPotential Ji1 tGi1 =
        (logDetPotential Ji tGi - logDetPotential Ji Gi1) +
        (logDetPotential Ji Gi1 - logDetPotential Ji tGi1) +
        (logDetPotential Ji tGi1 - logDetPotential Ji1 tGi1) := by ring
    rw [hlhs, hV_split, hp2]
    nlinarith
  · have hui_eq : ui = -((sr1CSMat f M L x₀ i)⁻¹ *ᵥ (gradient f (sr1CSIter f M L x₀ i)).ofLp) := rfl
    have hgi_sq : g i ^ 2 = ui ⬝ᵥ (Gi *ᵥ ui) := by
      dsimp only [g]
      rw [sq_matrixNorm hGi_pos.inv.posSemidef, sr1CSMat_mulVec_dir hμ hf hH x₀ i,
        hui_eq, neg_dotProduct_neg, dotProduct_comm]
    have hgi_pos : 0 < g i := by
      refine lt_of_le_of_ne (matrixNorm_nonneg _ _) fun h0 ↦ hgi0 ?_
      exact (matrixNorm_eq_zero_iff hGi_pos.inv _).mp h0.symm
    have hui_Gi_pos : 0 < ui ⬝ᵥ (Gi *ᵥ ui) := by
      rw [← hgi_sq]; exact sq_pos_of_pos hgi_pos
    have hgi1_sq : g (i + 1) ^ 2 =
        ui ⬝ᵥ (((Gi - Ji) * Gi1⁻¹ * (Gi - Ji)) *ᵥ ui) := by
      dsimp only [g]
      rw [sq_matrixNorm hGi1_pos.inv.posSemidef]
      have hR_symm : (Gi - Ji).IsSymm :=
        (Matrix.isHermitian_iff_isSymm.mp hGi_pos.isHermitian).sub
          (Matrix.isHermitian_iff_isSymm.mp hJi_pos.isHermitian)
      rw [gradient_sr1CSIter_succ_ofLp hμ hf hH x₀ i, Matrix.mulVec_neg, neg_dotProduct_neg,
        dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm.eq,
        dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have htGi_quad : ui ⬝ᵥ (tGi *ᵥ ui) = ai * (ui ⬝ᵥ (Gi *ᵥ ui)) := by
      dsimp only [tGi]
      rw [sr1CSCorrMat_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hsec : Gi1⁻¹ *ᵥ (Ji *ᵥ ui) = ui := by
      have hdet : IsUnit Gi1.det := (Matrix.isUnit_iff_isUnit_det Gi1).mp hGi1_pos.isUnit
      have hmul : Gi1 *ᵥ ui = Ji *ᵥ ui := by
        rw [hGi1_eq]; exact sr1Update_mulVec_self hJi_tGi ui
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Gi1 hdet, Matrix.one_mulVec]
    have hGi_symm : Gi.IsSymm := Matrix.isHermitian_iff_isSymm.mp hGi_pos.isHermitian
    have hJi_symm : Ji.IsSymm := Matrix.isHermitian_iff_isSymm.mp hJi_pos.isHermitian
    have hGi1_inv_symm : Gi1⁻¹.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hGi1_pos.inv.isHermitian
    have hterm_quad : 0 ≤ ui ⬝ᵥ ((Gi * Gi1⁻¹ * Gi) *ᵥ ui) := by
      have h1 : ui ⬝ᵥ ((Gi * Gi1⁻¹ * Gi) *ᵥ ui) = (Gi *ᵥ ui) ⬝ᵥ (Gi1⁻¹ *ᵥ (Gi *ᵥ ui)) := by
        calc ui ⬝ᵥ ((Gi * Gi1⁻¹ * Gi) *ᵥ ui)
            = ui ⬝ᵥ ((Gi * Gi1⁻¹) *ᵥ (Gi *ᵥ ui)) := by rw [Matrix.mulVec_mulVec]
          _ = (ui ᵥ* (Gi * Gi1⁻¹)) ⬝ᵥ (Gi *ᵥ ui) := by rw [Matrix.dotProduct_mulVec]
          _ = ((Gi * Gi1⁻¹)ᵀ *ᵥ ui) ⬝ᵥ (Gi *ᵥ ui) := by rw [← Matrix.mulVec_transpose]
          _ = ((Gi1⁻¹ * Gi) *ᵥ ui) ⬝ᵥ (Gi *ᵥ ui) := by
                rw [Matrix.transpose_mul, hGi1_inv_symm.eq, hGi_symm.eq]
          _ = (Gi *ᵥ ui) ⬝ᵥ ((Gi1⁻¹ * Gi) *ᵥ ui) := dotProduct_comm _ _
          _ = (Gi *ᵥ ui) ⬝ᵥ (Gi1⁻¹ *ᵥ (Gi *ᵥ ui)) := by rw [Matrix.mulVec_mulVec]
      rw [h1]; exact hGi1_pos.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hcross : ui ⬝ᵥ ((Gi * Gi1⁻¹ * Ji) *ᵥ ui) = ui ⬝ᵥ (Gi *ᵥ ui) := by
      calc ui ⬝ᵥ ((Gi * Gi1⁻¹ * Ji) *ᵥ ui)
          = ui ⬝ᵥ (Gi *ᵥ (Gi1⁻¹ *ᵥ (Ji *ᵥ ui))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = ui ⬝ᵥ (Gi *ᵥ ui) := by rw [hsec]
    have hcross2 : ui ⬝ᵥ ((Ji * Gi1⁻¹ * Gi) *ᵥ ui) = ui ⬝ᵥ (Gi *ᵥ ui) := by
      have hsym : ((Gi * Gi1⁻¹ * Ji)ᵀ) = Ji * Gi1⁻¹ * Gi := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hJi_symm.eq, hGi1_inv_symm.eq,
          hGi_symm.eq, Matrix.mul_assoc]
      calc ui ⬝ᵥ ((Ji * Gi1⁻¹ * Gi) *ᵥ ui)
          = ui ⬝ᵥ ((Gi * Gi1⁻¹ * Ji)ᵀ *ᵥ ui) := by rw [hsym]
        _ = (ui ᵥ* (Gi * Gi1⁻¹ * Ji)ᵀ) ⬝ᵥ ui := by rw [Matrix.dotProduct_mulVec]
        _ = ((Gi * Gi1⁻¹ * Ji) *ᵥ ui) ⬝ᵥ ui := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = ui ⬝ᵥ ((Gi * Gi1⁻¹ * Ji) *ᵥ ui) := dotProduct_comm _ _
        _ = ui ⬝ᵥ (Gi *ᵥ ui) := hcross
    have hnum_expand :
        ui ⬝ᵥ (((tGi - Ji) * Gi1⁻¹ * (tGi - Ji)) *ᵥ ui) =
          ui ⬝ᵥ (((Gi - Ji) * Gi1⁻¹ * (Gi - Ji)) *ᵥ ui) +
            (ai ^ 2 - 1) * (ui ⬝ᵥ ((Gi * Gi1⁻¹ * Gi) *ᵥ ui)) -
            2 * (ai - 1) * (ui ⬝ᵥ (Gi *ᵥ ui)) := by
      have hmat : (tGi - Ji) * Gi1⁻¹ * (tGi - Ji) =
          (Gi - Ji) * Gi1⁻¹ * (Gi - Ji) +
            (ai ^ 2 - 1) • (Gi * Gi1⁻¹ * Gi) -
            (ai - 1) • (Gi * Gi1⁻¹ * Ji) -
            (ai - 1) • (Ji * Gi1⁻¹ * Gi) := by
        have htG_eq : tGi - Ji = (Gi - Ji) + (ai - 1) • Gi := by
          dsimp only [tGi]; rw [sr1CSCorrMat_def, sub_smul, one_smul]; abel
        rw [htG_eq]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        have hsq : (ai - 1) * (ai - 1) = ai ^ 2 - 1 - 2 * (ai - 1) := by ring
        rw [hsq]
        module
      rw [hmat, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_sub, dotProduct_add,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross, hcross2]
      ring
    have hnum_ge :
        ui ⬝ᵥ (((Gi - Ji) * Gi1⁻¹ * (Gi - Ji)) *ᵥ ui) - 2 * (ai - 1) * (ui ⬝ᵥ (Gi *ᵥ ui)) ≤
          ui ⬝ᵥ (((tGi - Ji) * Gi1⁻¹ * (tGi - Ji)) *ᵥ ui) := by
      have hsq_nn : 0 ≤ (ai ^ 2 - 1) * (ui ⬝ᵥ ((Gi * Gi1⁻¹ * Gi) *ᵥ ui)) :=
        mul_nonneg (by nlinarith) hterm_quad
      linarith
    have hν_sq : g (i + 1) ^ 2 / (ai * g i ^ 2) - 2 * (ai - 1) / ai ≤
        sr1Measure Ji tGi ui ^ 2 := by
      have hdiv := div_le_sq_sr1Measure hJi_pos hJi_tGi ui
      have hden_pos : 0 < ai * (ui ⬝ᵥ (Gi *ᵥ ui)) := mul_pos hai_pos hui_Gi_pos
      have hq_le :
          (ui ⬝ᵥ (((Gi - Ji) * Gi1⁻¹ * (Gi - Ji)) *ᵥ ui) -
            2 * (ai - 1) * (ui ⬝ᵥ (Gi *ᵥ ui))) / (ai * (ui ⬝ᵥ (Gi *ᵥ ui))) ≤
          (ui ⬝ᵥ (((tGi - Ji) * Gi1⁻¹ * (tGi - Ji)) *ᵥ ui)) / (ui ⬝ᵥ (tGi *ᵥ ui)) := by
        rw [htGi_quad]
        exact div_le_div_of_nonneg_right hnum_ge hden_pos.le
      have hrew :
          (ui ⬝ᵥ (((Gi - Ji) * Gi1⁻¹ * (Gi - Ji)) *ᵥ ui) -
            2 * (ai - 1) * (ui ⬝ᵥ (Gi *ᵥ ui))) / (ai * (ui ⬝ᵥ (Gi *ᵥ ui))) =
          g (i + 1) ^ 2 / (ai * g i ^ 2) - 2 * (ai - 1) / ai := by
        rw [sub_div, hgi1_sq, hgi_sq, mul_div_mul_right _ _ hui_Gi_pos.ne']
      rw [← hrew]
      exact hq_le.trans hdiv
    set δi : ℝ := ai - 1
    have hδi_nn : 0 ≤ δi := sub_nonneg.mpr hai_ge
    have hδi_le : δi ≤ 1 / 4 := by dsimp only [δi]; linarith
    have h1δ_pos : 0 < 1 - δi := by linarith
    have harg_ge : ((1 - δi) * (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2))) / ai ≤
        1 + sr1Measure Ji tGi ui ^ 2 := by
      have hratio_ge : 1 * (g (i + 1) ^ 2 / g i ^ 2) ≤
          (1 / (1 - δi)) * (g (i + 1) ^ 2 / g i ^ 2) := by
        have h1_le : 1 ≤ 1 / (1 - δi) := (one_le_div h1δ_pos).mpr (by linarith)
        exact mul_le_mul_of_nonneg_right h1_le (by positivity)
      have hnum_split :
          (1 - δi) * (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2)) ≤
            2 - ai + g (i + 1) ^ 2 / g i ^ 2 := by
        have hmul_eq : (1 - δi) * (1 + (1 / (1 - δi)) * (g (i + 1) ^ 2 / g i ^ 2)) =
            2 - ai + g (i + 1) ^ 2 / g i ^ 2 := by
          dsimp only [δi]; field_simp [show 1 - (ai - 1) ≠ 0 by linarith]; ring
        have hm := mul_le_mul_of_nonneg_left (add_le_add_left hratio_ge 1) h1δ_pos.le
        linarith
      have hdiv1 : ((1 - δi) * (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2))) / ai ≤
          (2 - ai + g (i + 1) ^ 2 / g i ^ 2) / ai :=
        div_le_div_of_nonneg_right hnum_split hai_pos.le
      have hrew2 : (2 - ai + g (i + 1) ^ 2 / g i ^ 2) / ai =
          1 + g (i + 1) ^ 2 / (ai * g i ^ 2) - 2 * (ai - 1) / ai := by
        field_simp [hai_pos.ne']; ring
      linarith
    have hneg_log_le : -Real.log (1 - δi) ≤ (4 / 3 : ℝ) * δi := by
      have hinv_eq : (1 - δi)⁻¹ = 1 + δi / (1 - δi) := by
        field_simp [h1δ_pos.ne']; ring
      have hlog1 : -Real.log (1 - δi) ≤ δi / (1 - δi) := by
        have hlog0 := Real.log_le_sub_one_of_pos (x := 1 + δi / (1 - δi)) (by positivity)
        rw [← Real.log_inv, hinv_eq]
        linarith
      have hdiv_le : δi / (1 - δi) ≤ (4 / 3 : ℝ) * δi := by
        rw [div_le_iff₀ h1δ_pos]; nlinarith
      exact hlog1.trans hdiv_le
    have hp1 : Real.log (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2)) - Real.log ai -
          (4 / 3 : ℝ) * δi ≤ logDetPotential Ji tGi - logDetPotential Ji Gi1 := by
      rw [hGi1_eq, logDetPotential_sub_sr1Update hJi_pos hJi_tGi ui]
      have hpos_q : 0 < 1 + 1 * (g (i + 1) ^ 2 / g i ^ 2) := by positivity
      have hpos_num : 0 < (1 - δi) * (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2)) :=
        mul_pos h1δ_pos hpos_q
      have hlog := Real.log_le_log (div_pos hpos_num hai_pos) harg_ge
      rw [Real.log_div hpos_num.ne' hai_pos.ne', Real.log_mul h1δ_pos.ne' hpos_q.ne'] at hlog
      linarith
    have hV_split : logDetPotential Ji tGi - logDetPotential Ji1 tGi1 =
        (logDetPotential Ji tGi - logDetPotential Ji Gi1) +
        (logDetPotential Ji Gi1 - logDetPotential Ji tGi1) +
        (logDetPotential Ji tGi1 - logDetPotential Ji1 tGi1) := by ring
    dsimp only [δi] at hp1
    linarith

private lemma sr1CSFactor_succ_sum_le [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    (m : ℕ) :
    (∑ i ∈ Finset.range m, (sr1CSFactor f M L x₀ (i + 1) - 1)) ≤
      (9 / 16 : ℝ) * Real.log (3 / 2) := by
  have hκ : 1 ≤ conditionNumber μ L := (standing_hessian_bounds hμ hf.contDiff hH).2.2.1
  set κ : ℝ := conditionNumber μ L
  calc (∑ i ∈ Finset.range m, (sr1CSFactor f M L x₀ (i + 1) - 1))
      ≤ ∑ i ∈ Finset.range m,
          (1 - 1 / (2 * κ)) ^ i * ((9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * κ))) :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa only [Nat.add_sub_cancel] using sr1CSFactor_sub_one_le hμ hf hH hloc (i + 1)
    _ = (∑ i ∈ Finset.range m, (1 - 1 / (2 * κ)) ^ i) *
          ((9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * κ))) := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * κ) * ((9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * κ))) :=
        mul_le_mul_of_nonneg_right (sum_pow_one_sub_inv_two_mul_le_two_mul hκ m)
          (mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)))
    _ = (9 / 16 : ℝ) * Real.log (3 / 2) := by field_simp [show κ ≠ 0 by linarith]; ring

private lemma sr1CSFactor_sum_le [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range k, (sr1CSFactor f M L x₀ i - 1)) ≤
      (27 / 32 : ℝ) * Real.log (3 / 2) := by
  have hκ : 1 ≤ conditionNumber μ L := (standing_hessian_bounds hμ hf.contDiff hH).2.2.1
  set κ : ℝ := conditionNumber μ L
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have ha0 : sr1CSFactor f M L x₀ 0 - 1 ≤ (9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * κ)) := by
    simpa using sr1CSFactor_sub_one_le hμ hf hH hloc 0
  have ha_rest := sr1CSFactor_succ_sum_le hμ hf hH hloc m
  have ha0_bound :
      (9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * κ)) ≤ (9 / 32 : ℝ) * Real.log (3 / 2) := by
    calc (9 / 8 : ℝ) * (Real.log (3 / 2) / (4 * κ))
        = (9 / (32 * κ)) * Real.log (3 / 2) := by ring
      _ ≤ (9 / 32 : ℝ) * Real.log (3 / 2) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith))
            (Real.log_nonneg (by norm_num))
  linarith

/-- Explicit superlinear convergence rate of `SR1_CS` under
`M λ_f(x₀) ≤ ln(3 / 2) / (4 κ)`: for all `1 ≤ k`,
`λ_f(x_k) ≤ (exp((2 n ln(e κ)) / k) - 1)^{k / 2} √(3 κ) λ_f(x_0)`. -/
theorem sr1CS_superlinear_rate [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    {k : ℕ} (hk : 1 ≤ k) :
    Optimization.newtonDecrement f (sr1CSIter f M L x₀ k) ≤
      (Real.exp ((2 * (Fintype.card ι : ℝ) *
          Real.log (Real.exp 1 * conditionNumber μ L)) / (k : ℝ)) - 1) ^
          ((k : ℝ) / 2) *
        Real.sqrt (3 * conditionNumber μ L) * Optimization.newtonDecrement f x₀ := by
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  have hκ : 1 ≤ conditionNumber μ L := hstand.2.2.1
  have hposH : ∀ x, (Optimization.hessianMat f x).PosDef := hstand.2.2.2.1
  have hJ_bounds := hstand.2.2.2.2.2.1
  have hJpos : ∀ x y, (Optimization.averageHessianMat f x y).PosDef := hstand.2.2.2.2.2.2
  have hM : 0 ≤ M := hf.nonneg
  set κ : ℝ := conditionNumber μ L
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_ge_one : 1 ≤ n := by
    dsimp only [n]
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    exact_mod_cast this
  let g : ℕ → ℝ := fun j ↦ matrixNorm (sr1CSMat f M L x₀ j)⁻¹
    (gradient f (sr1CSIter f M L x₀ j)).ofLp
  have hG_pos : ∀ j : ℕ, (sr1CSMat f M L x₀ j).PosDef := fun j ↦
    (sr1CS_unconditional_invariant hμ hf hH x₀ j).2.2
  have hg_nn : ∀ j ≤ k, 0 ≤ g j := fun j _ ↦ matrixNorm_nonneg _ _
  have hg_zero : ∀ j < k, g j = 0 → g (j + 1) = 0 := by
    intro j _ hgj0
    have hgrad0 : (gradient f (sr1CSIter f M L x₀ j)).ofLp = 0 :=
      (matrixNorm_eq_zero_iff (hG_pos j).inv _).mp hgj0
    have hu0 : sr1CSDir f M L x₀ j = 0 := by
      apply (WithLp.ofLp_eq_zero _).mp
      rw [sr1CSDir_ofLp, hgrad0, Matrix.mulVec_zero, neg_zero]
    have hxj1 : sr1CSIter f M L x₀ (j + 1) = sr1CSIter f M L x₀ j := by
      rw [sr1CSIter_succ, hu0, add_zero]
    dsimp only [g]; rw [hxj1, hgrad0, matrixNorm_zero]
  have hsum_ai := sr1CSFactor_succ_sum_le hμ hf hH hloc
  have hsum_ai0 := sr1CSFactor_sum_le hμ hf hH hloc hk
  have ha0_le : sr1CSFactor f M L x₀ 0 ≤ 17 / 16 := by
    have hr0 := (sr1CS_local_stability hμ hf hH hloc 0).2.2.2.1
    rw [pow_zero, one_mul] at hr0
    simp only [sr1CSFactor_def, sr1CSPrevRadius_zero, mul_zero, zero_div, add_zero]
    have hMr0 : M * sr1CSRadius f M L x₀ 0 ≤ 1 / 8 := by
      calc M * sr1CSRadius f M L x₀ 0 ≤ M * Optimization.newtonDecrement f x₀ :=
            mul_le_mul_of_nonneg_left hr0 hM
        _ ≤ Real.log (3 / 2) / (4 * κ) := hloc
        _ ≤ (1 / 2) / (4 * κ) :=
            div_le_div_of_nonneg_right log_three_div_two_le_half (by positivity)
        _ = 1 / (8 * κ) := by ring
        _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hV0_le : logDetPotential (sr1CSAvgHessian f M L x₀ 0) (sr1CSCorrMat f M L x₀ 0) ≤
      n * Real.log ((17 / 16 : ℝ) * κ) := by
    have hJ0 : (sr1CSAvgHessian f M L x₀ 0).PosDef := hJpos _ _
    have htG0 : (sr1CSCorrMat f M L x₀ 0).PosDef :=
      posDef_of_le hJ0 (sr1CS_unconditional_invariant hμ hf hH x₀ 0).2.1
    have hupper : sr1CSCorrMat f M L x₀ 0 ≤
        ((17 / 16 : ℝ) * κ) • sr1CSAvgHessian f M L x₀ 0 := by
      have h1 : sr1CSCorrMat f M L x₀ 0 ≤ (17 / 16 : ℝ) • sr1CSMat f M L x₀ 0 := by
        rw [sr1CSCorrMat_def, Matrix.le_iff, ← sub_smul]
        exact (hG_pos 0).posSemidef.smul (sub_nonneg.mpr ha0_le)
      have h2 : sr1CSMat f M L x₀ 0 ≤ κ • sr1CSAvgHessian f M L x₀ 0 := by
        rw [sr1CSMat_zero]
        have hs := smul_le_smul_of_nonneg_left
          (hJ_bounds (sr1CSIter f M L x₀ 0) (sr1CSIter f M L x₀ 1)).1 (by linarith : 0 ≤ κ)
        dsimp only [κ] at hs
        rwa [smul_smul, conditionNumber_def, div_mul_cancel₀ L hμ.ne'] at hs
      have h3 := smul_le_smul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 17 / 16)
      rw [smul_smul] at h3
      exact h1.trans h3
    exact logDetPotential_le_card_mul_log hJ0 htG0 (by positivity) hupper
  let B : ℝ := 2 * n * Real.log (Real.exp 1 * κ)
  have hsum_log : ∑ i ∈ Finset.range k, Real.log (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2)) ≤ B := by
    have hstep_sum :
        ∑ i ∈ Finset.range k, Real.log (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2)) ≤
          (logDetPotential (sr1CSAvgHessian f M L x₀ 0) (sr1CSCorrMat f M L x₀ 0) -
            logDetPotential (sr1CSAvgHessian f M L x₀ k) (sr1CSCorrMat f M L x₀ k)) +
          2 * n * ∑ i ∈ Finset.range k, Real.log (sr1CSFactor f M L x₀ (i + 1)) +
          ∑ i ∈ Finset.range k, Real.log (sr1CSFactor f M L x₀ i) +
          (4 / 3 : ℝ) * ∑ i ∈ Finset.range k, (sr1CSFactor f M L x₀ i - 1) := by
      calc ∑ i ∈ Finset.range k, Real.log (1 + 1 * (g (i + 1) ^ 2 / g i ^ 2))
          ≤ ∑ i ∈ Finset.range k,
              (logDetPotential (sr1CSAvgHessian f M L x₀ i) (sr1CSCorrMat f M L x₀ i) -
                logDetPotential (sr1CSAvgHessian f M L x₀ (i + 1))
                  (sr1CSCorrMat f M L x₀ (i + 1)) +
                2 * n * Real.log (sr1CSFactor f M L x₀ (i + 1)) +
                Real.log (sr1CSFactor f M L x₀ i) +
                (4 / 3 : ℝ) * (sr1CSFactor f M L x₀ i - 1)) :=
            Finset.sum_le_sum fun i _ ↦ sr1CS_logDetPotential_step hμ hf hH hloc i
        _ = (∑ i ∈ Finset.range k,
              (logDetPotential (sr1CSAvgHessian f M L x₀ i) (sr1CSCorrMat f M L x₀ i) -
                logDetPotential (sr1CSAvgHessian f M L x₀ (i + 1))
                  (sr1CSCorrMat f M L x₀ (i + 1)))) +
            2 * n * (∑ i ∈ Finset.range k, Real.log (sr1CSFactor f M L x₀ (i + 1))) +
            (∑ i ∈ Finset.range k, Real.log (sr1CSFactor f M L x₀ i)) +
            (4 / 3 : ℝ) * (∑ i ∈ Finset.range k, (sr1CSFactor f M L x₀ i - 1)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (logDetPotential (sr1CSAvgHessian f M L x₀ 0) (sr1CSCorrMat f M L x₀ 0) -
              logDetPotential (sr1CSAvgHessian f M L x₀ k) (sr1CSCorrMat f M L x₀ k)) +
            2 * n * ∑ i ∈ Finset.range k, Real.log (sr1CSFactor f M L x₀ (i + 1)) +
            ∑ i ∈ Finset.range k, Real.log (sr1CSFactor f M L x₀ i) +
            (4 / 3 : ℝ) * ∑ i ∈ Finset.range k, (sr1CSFactor f M L x₀ i - 1) := by
          rw [Finset.sum_range_sub'
            (fun i ↦ logDetPotential (sr1CSAvgHessian f M L x₀ i) (sr1CSCorrMat f M L x₀ i)) k]
    have hVk_nn : 0 ≤ logDetPotential (sr1CSAvgHessian f M L x₀ k) (sr1CSCorrMat f M L x₀ k) :=
      logDetPotential_nonneg (hJpos _ _) (sr1CS_unconditional_invariant hμ hf hH x₀ k).2.1
    have hlog_ai1_sum :
        (∑ i ∈ Finset.range k, Real.log (sr1CSFactor f M L x₀ (i + 1))) ≤
          (9 / 16 : ℝ) * Real.log (3 / 2) :=
      (Finset.sum_le_sum fun i _ ↦
        Real.log_le_sub_one_of_pos (sr1CSFactor_pos hM L x₀ (i + 1))).trans (hsum_ai k)
    have hlog_ai0_sum :
        (∑ i ∈ Finset.range k, Real.log (sr1CSFactor f M L x₀ i)) ≤
          (27 / 32 : ℝ) * Real.log (3 / 2) :=
      (Finset.sum_le_sum fun i _ ↦
        Real.log_le_sub_one_of_pos (sr1CSFactor_pos hM L x₀ i)).trans hsum_ai0
    have hn_nn : 0 ≤ n := Nat.cast_nonneg _
    have h2n_sum :
        2 * n * ∑ i ∈ Finset.range k, Real.log (sr1CSFactor f M L x₀ (i + 1)) ≤
          2 * n * ((9 / 16 : ℝ) * Real.log (3 / 2)) :=
      mul_le_mul_of_nonneg_left hlog_ai1_sum (by positivity)
    have hlog32_nn : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
    have hlog1716 : Real.log (17 / 16 : ℝ) ≤ 1 / 16 := by
      have h := Real.log_le_sub_one_of_pos (x := (17 / 16 : ℝ)) (by norm_num)
      linarith
    have hlog_V0 : Real.log ((17 / 16 : ℝ) * κ) = Real.log (17 / 16) + Real.log κ :=
      Real.log_mul (by norm_num) (by linarith)
    have hconst_le :
        n * Real.log ((17 / 16 : ℝ) * κ) +
          ((9 / 8 : ℝ) * n + 63 / 32) * Real.log (3 / 2) ≤ n * (Real.log κ + 2) := by
      rw [hlog_V0]
      have h1 : ((9 / 8 : ℝ) * n + 63 / 32) * Real.log (3 / 2) ≤
          (99 / 32 : ℝ) * n * (1 / 2) := by
        have ha : (9 / 8 : ℝ) * n + 63 / 32 ≤ (99 / 32 : ℝ) * n := by linarith
        exact mul_le_mul ha log_three_div_two_le_half hlog32_nn (by positivity)
      nlinarith
    have hB_ge : n * (Real.log κ + 2) ≤ B := by
      dsimp only [B]
      rw [Real.log_mul (Real.exp_ne_zero 1) (by linarith : κ ≠ 0), Real.log_exp 1]
      have hlogκ_nn : 0 ≤ Real.log κ := Real.log_nonneg hκ
      nlinarith
    linarith
  have htele := telescoping_ratio_bound_of_one_le hg_nn hg_zero le_rfl hsum_log
  have hB_div : B / (k : ℝ) =
      (2 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ) := rfl
  rw [hB_div] at htele
  have hGk_upper :
      sr1CSMat f M L x₀ k ≤ (3 * κ) • Optimization.hessianMat f (sr1CSIter f M L x₀ k) :=
    (sr1CS_corr_and_hessian_bounds hμ hf hH hloc k).2
  have hdec_k : Optimization.newtonDecrement f (sr1CSIter f M L x₀ k) ≤
      Real.sqrt (3 * κ) * g k := by
    rw [Optimization.newtonDecrement_def, Optimization.hessianDualNorm_def]
    dsimp only [g, matrixNorm_def]
    exact matrixNorm_inv_le_of_le_smul (hG_pos k) (by positivity) hGk_upper _
  have hg0_le : g 0 ≤ Optimization.newtonDecrement f x₀ := by
    rw [Optimization.newtonDecrement_def, Optimization.hessianDualNorm_def]
    dsimp only [g, sr1CSIter_zero, matrixNorm_def]
    have hG0_inv : (sr1CSMat f M L x₀ 0)⁻¹ ≤ (Optimization.hessianMat f x₀)⁻¹ := by
      have h1 := (inv_le_smul_inv_of_le_smul (hposH x₀) zero_lt_one
        (by simpa [sr1CSMat_zero] using (hH x₀).2)).2
      rwa [one_smul] at h1
    exact matrixNorm_le_matrixNorm_of_le hG0_inv (gradient f x₀).ofLp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp_nn : 0 ≤
      (Real.exp ((2 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ)) - 1) ^ ((k : ℝ) / 2) := by
    have heκ : 1 ≤ Real.exp 1 * κ := by
      have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    have harg_nn : 0 ≤ (2 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ) :=
      div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg heκ)) hk_pos.le
    exact Real.rpow_nonneg (sub_nonneg.mpr (Real.one_le_exp harg_nn)) _
  calc Optimization.newtonDecrement f (sr1CSIter f M L x₀ k)
      ≤ Real.sqrt (3 * κ) * g k := hdec_k
    _ ≤ Real.sqrt (3 * κ) *
          ((Real.exp ((2 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ)) - 1) ^ ((k : ℝ) / 2) * g 0) :=
        mul_le_mul_of_nonneg_left htele (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (3 * κ) *
          ((Real.exp ((2 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ)) - 1) ^ ((k : ℝ) / 2) *
            Optimization.newtonDecrement f x₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg0_le hexp_nn) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Explicit polynomial-factor superlinear convergence rate of `SR1_CS`: for all
`k > (4 n ln(e κ)) / ln 2`, `λ_f(x_k) ≤ ((4 n ln(e κ)) / k)^{k / 2} √(3 κ) λ_f(x_0)`. -/
theorem sr1CS_superlinear_rate_explicit [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    {k : ℕ}
    (hk : (4 * (Fintype.card ι : ℝ) * Real.log (Real.exp 1 * conditionNumber μ L)) / Real.log 2 <
      (k : ℝ)) :
    Optimization.newtonDecrement f (sr1CSIter f M L x₀ k) ≤
      ((4 * (Fintype.card ι : ℝ) * Real.log (Real.exp 1 * conditionNumber μ L)) / (k : ℝ)) ^
          ((k : ℝ) / 2) *
        Real.sqrt (3 * conditionNumber μ L) * Optimization.newtonDecrement f x₀ := by
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  have hκ : 1 ≤ conditionNumber μ L := hstand.2.2.1
  set κ : ℝ := conditionNumber μ L
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := by
    dsimp only [n]
    have : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast this
  have heκ_gt : 1 < Real.exp 1 * κ := by
    have : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    nlinarith
  have hlog_eκ_pos : 0 < Real.log (Real.exp 1 * κ) := Real.log_pos heκ_gt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
  have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp hk_real_pos)
  set t : ℝ := (2 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ)
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have ht_half : t ≤ 1 / 2 := by
    have hmul : 4 * n * Real.log (Real.exp 1 * κ) < (k : ℝ) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp hk
    have hlog2_lt : Real.log 2 < 1 := by
      calc Real.log 2 < Real.log (Real.exp 1) :=
            Real.log_lt_log two_pos (lt_trans (by norm_num) Real.exp_one_gt_d9)
        _ = 1 := Real.log_exp 1
    dsimp only [t]
    rw [div_le_iff₀ hk_real_pos]
    nlinarith
  have hexp_le : Real.exp t - 1 ≤ (4 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ) := by
    calc Real.exp t - 1 ≤ 2 * t := exp_sub_one_le_two_mul ht_nn ht_half
      _ = (4 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ) := by dsimp only [t]; ring
  have hpow_le :
      (Real.exp t - 1) ^ ((k : ℝ) / 2) ≤
        ((4 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ)) ^ ((k : ℝ) / 2) :=
    Real.rpow_le_rpow (sub_nonneg.mpr (Real.one_le_exp ht_nn)) hexp_le (by positivity)
  have hbase := sr1CS_superlinear_rate hμ hf hH hloc hk_pos
  have hcoef_nn : 0 ≤ Real.sqrt (3 * κ) * Optimization.newtonDecrement f x₀ :=
    mul_nonneg (Real.sqrt_nonneg _) (Optimization.newtonDecrement_nonneg _ _)
  calc Optimization.newtonDecrement f (sr1CSIter f M L x₀ k)
      ≤ (Real.exp t - 1) ^ ((k : ℝ) / 2) *
          (Real.sqrt (3 * κ) * Optimization.newtonDecrement f x₀) := by linarith
    _ ≤ ((4 * n * Real.log (Real.exp 1 * κ)) / (k : ℝ)) ^ ((k : ℝ) / 2) *
          (Real.sqrt (3 * κ) * Optimization.newtonDecrement f x₀) :=
        mul_le_mul_of_nonneg_right hpow_le hcoef_nn
    _ = _ := by ring

/-- Explicit superlinear convergence rate of `SR1_CS` for
`Optimization.IsStronglySelfConcordant`. -/
theorem sr1CS_superlinear_rate_of_isStronglySelfConcordant [Nonempty ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : Optimization.IsStronglySelfConcordant f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    {k : ℕ} (hk : 1 ≤ k) :
    Optimization.newtonDecrement f (sr1CSIter f M L x₀ k) ≤
      (Real.exp ((2 * (Fintype.card ι : ℝ) *
          Real.log (Real.exp 1 * conditionNumber μ L)) / (k : ℝ)) - 1) ^
          ((k : ℝ) / 2) *
        Real.sqrt (3 * conditionNumber μ L) * Optimization.newtonDecrement f x₀ :=
  sr1CS_superlinear_rate hμ
    (IsStronglySelfConcordantNonneg.of_isStronglySelfConcordant hf) hH hloc hk

/-- Explicit polynomial-factor superlinear convergence rate of `SR1_CS` for
`Optimization.IsStronglySelfConcordant` objectives. -/
theorem sr1CS_superlinear_rate_explicit_of_isStronglySelfConcordant [Nonempty ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : Optimization.IsStronglySelfConcordant f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    {k : ℕ}
    (hk : (4 * (Fintype.card ι : ℝ) * Real.log (Real.exp 1 * conditionNumber μ L)) / Real.log 2 <
      (k : ℝ)) :
    Optimization.newtonDecrement f (sr1CSIter f M L x₀ k) ≤
      ((4 * (Fintype.card ι : ℝ) * Real.log (Real.exp 1 * conditionNumber μ L)) / (k : ℝ)) ^
          ((k : ℝ) / 2) *
        Real.sqrt (3 * conditionNumber μ L) * Optimization.newtonDecrement f x₀ :=
  sr1CS_superlinear_rate_explicit hμ
    (IsStronglySelfConcordantNonneg.of_isStronglySelfConcordant hf) hH hloc hk

end SuperlinearRate

/-! ### 2. Non-Quadratic `Fin 2` Regularized Logistic Regression Witness -/

section RegularizedLogisticWitness

/-- General finite-sample regularized logistic regression objective:
`f(x) = (1 / m) ∑_{i=1}^m ln(1 + exp(-b_i ⟨a_i, x⟩)) + (γ / 2) ‖x‖²`. -/
noncomputable def regLogisticObj {ι : Type*} [Fintype ι] {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ ι) (b : Fin m → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) +
    (γ / 2) * ‖x‖ ^ 2

/-- Two-dimensional regularized logistic regression objective
`f(x) = ln(1 + exp(-x₀)) + ‖x‖²` on `EuclideanSpace ℝ (Fin 2)` with unit sample `a₁ = (1, 0)`,
label `b₁ = 1`, and regularization parameter `γ = 2`. -/
noncomputable def regLogistic2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (1 + Real.exp (-x.ofLp 0)) + ‖x‖ ^ 2

theorem regLogistic2D_eq_regLogisticObj (x : EuclideanSpace ℝ (Fin 2)) :
    regLogistic2D x = regLogisticObj ![WithLp.toLp 2 ![1, 0]] ![1] 2 x := by
  simp [regLogistic2D, regLogisticObj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.isValue]

private noncomputable def logistic1D (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-t)) + t ^ 2

private noncomputable def logistic1D' (t : ℝ) : ℝ :=
  -(Real.exp (-t) / (1 + Real.exp (-t))) + 2 * t

private noncomputable def logistic1D'' (t : ℝ) : ℝ :=
  Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 + 2

private noncomputable def logistic1D''' (t : ℝ) : ℝ :=
  -(Real.exp (-t) * (1 - Real.exp (-t))) / (1 + Real.exp (-t)) ^ 3

private lemma hasDerivAt_logistic1D (t : ℝ) : HasDerivAt logistic1D (logistic1D' t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [mul_neg_one] using (hasDerivAt_neg t).exp
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (-s)))
      ((-Real.exp (-t)) / (1 + Real.exp (-t))) t :=
    (hexp.const_add 1).log (by positivity)
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  exact (hlog.add hsq).congr_deriv (by dsimp only [logistic1D']; ring)

private lemma hasDerivAt_logistic1D' (t : ℝ) : HasDerivAt logistic1D' (logistic1D'' t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [mul_neg_one] using (hasDerivAt_neg t).exp
  have hdiv : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) / (1 + Real.exp (-s)))
      ((-Real.exp (-t) * (1 + Real.exp (-t)) - Real.exp (-t) * (-Real.exp (-t))) /
        (1 + Real.exp (-t)) ^ 2) t :=
    hexp.div (hexp.const_add 1) (by positivity)
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  exact (hdiv.neg.add hlin).congr_deriv (by dsimp only [logistic1D'']; ring)

private lemma hasDerivAt_logistic1D'' (t : ℝ) : HasDerivAt logistic1D'' (logistic1D''' t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [mul_neg_one] using (hasDerivAt_neg t).exp
  have hden : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-s)) ^ 2)
      (2 * (1 + Real.exp (-t)) ^ 1 * (-Real.exp (-t))) t :=
    (hexp.const_add 1).pow 2
  have hdiv : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) / (1 + Real.exp (-s)) ^ 2)
      ((-Real.exp (-t) * (1 + Real.exp (-t)) ^ 2 -
        Real.exp (-t) * (2 * (1 + Real.exp (-t)) ^ 1 * (-Real.exp (-t)))) /
        ((1 + Real.exp (-t)) ^ 2) ^ 2) t :=
    hexp.div hden (by positivity)
  refine (hdiv.add_const 2).congr_deriv ?_
  dsimp only [logistic1D''']
  have hpos : 0 < 1 + Real.exp (-t) := by positivity
  field_simp [hpos.ne']; ring

private lemma regLogistic2D_eq_split (x : EuclideanSpace ℝ (Fin 2)) :
    regLogistic2D x = logistic1D (x.ofLp 0) + (x.ofLp 1) ^ 2 := by
  rw [regLogistic2D, logistic1D, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Fin.isValue]
  ring

private noncomputable def regLogistic2D_p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap

private noncomputable def regLogistic2D_p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap

private lemma contDiff_regLogistic2D : ContDiff ℝ 2 regLogistic2D := by
  have heq : regLogistic2D = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.log (1 + Real.exp (-x.ofLp 0)) + (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
    ext x; rw [regLogistic2D_eq_split, logistic1D]
  rw [heq]
  exact (((contDiff_const.add regLogistic2D_p0.contDiff.neg.exp).log fun x ↦ by positivity).add
    (regLogistic2D_p0.contDiff.pow 2)).add (regLogistic2D_p1.contDiff.pow 2)

private lemma hasFDerivAt_regLogistic2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt regLogistic2D
      (logistic1D' (x.ofLp 0) • regLogistic2D_p0 + (2 * x.ofLp 1) • regLogistic2D_p1) x := by
  have hf0 : HasFDerivAt (logistic1D ∘ ⇑regLogistic2D_p0)
      (logistic1D' (x.ofLp 0) • regLogistic2D_p0) x :=
    (hasDerivAt_logistic1D (x.ofLp 0)).comp_hasFDerivAt x regLogistic2D_p0.hasFDerivAt
  have hf1 : HasFDerivAt ((fun t : ℝ ↦ t ^ 2) ∘ ⇑regLogistic2D_p1)
      ((2 * x.ofLp 1) • regLogistic2D_p1) x :=
    ((hasDerivAt_pow 2 (x.ofLp 1)).comp_hasFDerivAt x regLogistic2D_p1.hasFDerivAt).congr_fderiv
      (by ext v; simp)
  have heq : regLogistic2D =
      (logistic1D ∘ ⇑regLogistic2D_p0) + ((fun t : ℝ ↦ t ^ 2) ∘ ⇑regLogistic2D_p1) := by
    ext y; exact regLogistic2D_eq_split y
  rw [heq]; exact hf0.add hf1

private lemma hasGradientAt_regLogistic2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt regLogistic2D
      (WithLp.toLp 2 ![logistic1D' (x.ofLp 0), 2 * x.ofLp 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_regLogistic2D x).congr_fderiv ?_
  ext v
  simp [regLogistic2D_p0, regLogistic2D_p1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.isValue]
  ring

private lemma hessianMat_regLogistic2D (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMat regLogistic2D x =
      Matrix.of ![![logistic1D'' (x.ofLp 0), 0], ![0, 2]] := by
  have hfderiv_eq : fderiv ℝ regLogistic2D = fun y ↦
      logistic1D' (y.ofLp 0) • regLogistic2D_p0 + (2 * y.ofLp 1) • regLogistic2D_p1 :=
    funext fun y ↦ (hasFDerivAt_regLogistic2D y).fderiv
  have hg0 : HasFDerivAt (logistic1D' ∘ ⇑regLogistic2D_p0)
      (logistic1D'' (x.ofLp 0) • regLogistic2D_p0) x :=
    (hasDerivAt_logistic1D' (x.ofLp 0)).comp_hasFDerivAt x regLogistic2D_p0.hasFDerivAt
  have hg1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * regLogistic2D_p1 y)
      ((2 : ℝ) • regLogistic2D_p1) x :=
    (regLogistic2D_p1.hasFDerivAt.const_mul (2 : ℝ)).congr_fderiv (by ext v; simp)
  have hfderiv2 : HasFDerivAt (fderiv ℝ regLogistic2D)
      ((logistic1D'' (x.ofLp 0) • regLogistic2D_p0).smulRight regLogistic2D_p0 +
        ((2 : ℝ) • regLogistic2D_p1).smulRight regLogistic2D_p1) x := by
    rw [hfderiv_eq]
    exact (hg0.smul_const regLogistic2D_p0).add (hg1.smul_const regLogistic2D_p1)
  ext i j
  rw [Optimization.hessianMat_apply, hfderiv2.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [regLogistic2D_p0, regLogistic2D_p1, EuclideanSpace.single, Fin.isValue]

private lemma logistic1D''_bounds (t : ℝ) :
    2 ≤ logistic1D'' t ∧ logistic1D'' t ≤ 9 / 4 := by
  dsimp only [logistic1D'']
  set s : ℝ := Real.exp (-t)
  have hs : 0 < s := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · have : 0 ≤ s / (1 + s) ^ 2 := by positivity
    linarith
  · have h4s : s / (1 + s) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (1 - s)]
    linarith

private lemma logistic1D''_lipschitz (a b : ℝ) :
    |logistic1D'' b - logistic1D'' a| ≤ (1 / 4 : ℝ) * |b - a| := by
  have hbound : ∀ t ∈ Set.univ, ‖logistic1D''' t‖ ≤ (1 / 4 : ℝ) := by
    intro t _
    rw [Real.norm_eq_abs]
    dsimp only [logistic1D''']
    set s : ℝ := Real.exp (-t)
    have hs : 0 < s := Real.exp_pos _
    have hden : 0 < 1 + s := by positivity
    rw [abs_div, abs_neg, abs_mul, abs_of_pos hs, abs_of_pos (pow_pos hden 3)]
    have habs_le : |1 - s| ≤ 1 + s := abs_le.mpr ⟨by linarith, by linarith⟩
    have h4s : s ≤ (1 + s) ^ 2 / 4 := by nlinarith [sq_nonneg (1 - s)]
    calc s * |1 - s| / (1 + s) ^ 3
        ≤ ((1 + s) ^ 2 / 4) * (1 + s) / (1 + s) ^ 3 :=
          div_le_div_of_nonneg_right
            (mul_le_mul h4s habs_le (abs_nonneg _) (by positivity)) (by positivity)
      _ = 1 / 4 := by field_simp [hden.ne']
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_logistic1D'' t).hasDerivWithinAt) hbound convex_univ
    (Set.mem_univ a) (Set.mem_univ b)
  simpa only [Real.norm_eq_abs]

/-- Non-quadratic `Fin 2` regularized logistic regression witness: `regLogistic2D` with
`M = 1 / 8`, `μ = 2`, `L = 9 / 4`, and `x₀ = 0` satisfies strong self-concordance (`0 < M`,
`IsStronglySelfConcordantNonneg regLogistic2D M`), uniform Hessian sandwich
`μ • 1 ≤ ∇²f(x) ≤ L • 1`, non-constant Hessian, positive initial Newton decrement
`0 < λ_f(0)`, and local initialization `M λ_f(0) ≤ ln(3 / 2) / (4 κ)`, jointly instantiating
`sr1CS_local_stability`, `sr1CS_superlinear_rate`, and `sr1CS_superlinear_rate_explicit`. -/
theorem regLogistic2D_sr1CS_witness :
    let M : ℝ := 1 / 8
    let μ : ℝ := 2
    let L : ℝ := 9 / 4
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    0 < M ∧ 0 < μ ∧
      IsStronglySelfConcordantNonneg regLogistic2D M ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Optimization.hessianMat regLogistic2D x ∧
          Optimization.hessianMat regLogistic2D x ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      Optimization.hessianMat regLogistic2D 0 ≠
        Optimization.hessianMat regLogistic2D (WithLp.toLp 2 ![1, 0]) ∧
      0 < Optimization.newtonDecrement regLogistic2D x₀ ∧
      M * Optimization.newtonDecrement regLogistic2D x₀ ≤
        Real.log (3 / 2) / (4 * conditionNumber μ L) ∧
      (∀ k : ℕ, 1 ≤ k →
        Optimization.newtonDecrement regLogistic2D (sr1CSIter regLogistic2D M L x₀ k) ≤
          (Real.exp ((2 * (Fintype.card (Fin 2) : ℝ) *
              Real.log (Real.exp 1 * conditionNumber μ L)) / (k : ℝ)) - 1) ^
              ((k : ℝ) / 2) *
            Real.sqrt (3 * conditionNumber μ L) *
            Optimization.newtonDecrement regLogistic2D x₀) ∧
      (∀ k : ℕ,
        (4 * (Fintype.card (Fin 2) : ℝ) *
            Real.log (Real.exp 1 * conditionNumber μ L)) / Real.log 2 < (k : ℝ) →
        Optimization.newtonDecrement regLogistic2D (sr1CSIter regLogistic2D M L x₀ k) ≤
          ((4 * (Fintype.card (Fin 2) : ℝ) *
              Real.log (Real.exp 1 * conditionNumber μ L)) / (k : ℝ)) ^
              ((k : ℝ) / 2) *
            Real.sqrt (3 * conditionNumber μ L) *
            Optimization.newtonDecrement regLogistic2D x₀) := by
  intro M μ L x₀
  have hH : ∀ x : EuclideanSpace ℝ (Fin 2),
      μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Optimization.hessianMat regLogistic2D x ∧
        Optimization.hessianMat regLogistic2D x ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro x
    obtain ⟨hlo0, hhi0⟩ := logistic1D''_bounds (x.ofLp 0)
    have hHx := hessianMat_regLogistic2D x
    have hHx_symm : (Optimization.hessianMat regLogistic2D x).IsSymm := by
      rw [hHx]; ext i j; fin_cases i <;> fin_cases j <;> simp
    refine ⟨?_, ?_⟩
    · rw [(Matrix.isSymm_one.smul μ).le_iff_dotProduct_mulVec hHx_symm]; intro v
      rw [hHx]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ite_true, ite_false,
        zero_ne_one, one_ne_zero, Fin.isValue]
      dsimp only [μ]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    · rw [hHx_symm.le_iff_dotProduct_mulVec (Matrix.isSymm_one.smul L)]; intro v
      rw [hHx]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ite_true, ite_false,
        zero_ne_one, one_ne_zero, Fin.isValue]
      dsimp only [L]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hstand := standing_hessian_bounds (by norm_num : (0 : ℝ) < μ) contDiff_regLogistic2D hH
  have hsc : IsStronglySelfConcordantNonneg regLogistic2D M := by
    refine ⟨by norm_num [M], contDiff_regLogistic2D, hstand.2.2.2.2.1.convexOn, ?_⟩
    intro x y z w
    have hHy := hessianMat_regLogistic2D y
    have hHx := hessianMat_regLogistic2D x
    have hHw := hessianMat_regLogistic2D w
    have hHz := hessianMat_regLogistic2D z
    have hdiff_symm : (Optimization.hessianMat regLogistic2D y -
        Optimization.hessianMat regLogistic2D x).IsSymm := by
      rw [hHy, hHx]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hHw_symm : (Optimization.hessianMat regLogistic2D w).IsSymm := by
      rw [hHw]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiff_symm.le_iff_dotProduct_mulVec (hHw_symm.smul _)]; intro v
    have hlip := logistic1D''_lipschitz (x.ofLp 0) (y.ofLp 0)
    have hnorm_z : Real.sqrt 2 * |y.ofLp 0 - x.ofLp 0| ≤
        Optimization.hessianLocalNorm regLogistic2D z (y - x) := by
      rw [Optimization.hessianLocalNorm_def]
      have hquad_z : 2 * (y.ofLp 0 - x.ofLp 0) ^ 2 ≤
          (y - x).ofLp ⬝ᵥ (Optimization.hessianMat regLogistic2D z *ᵥ (y - x).ofLp) := by
        have h2 := Matrix.dotProduct_mulVec_le_of_loewner (hH z).1 (y - x).ofLp
        have h2_lhs : (y - x).ofLp ⬝ᵥ ((μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (y - x).ofLp) =
            2 * ((y.ofLp 0 - x.ofLp 0) ^ 2 + (y.ofLp 1 - x.ofLp 1) ^ 2) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply,
            Matrix.one_apply, WithLp.ofLp_sub, Pi.sub_apply, smul_eq_mul, ite_true, ite_false,
            zero_ne_one, one_ne_zero, Fin.isValue, μ]
          ring
        rw [h2_lhs] at h2
        nlinarith [sq_nonneg (y.ofLp 1 - x.ofLp 1)]
      calc Real.sqrt 2 * |y.ofLp 0 - x.ofLp 0|
          = Real.sqrt (2 * (y.ofLp 0 - x.ofLp 0) ^ 2) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt ((y - x).ofLp ⬝ᵥ
              (Optimization.hessianMat regLogistic2D z *ᵥ (y - x).ofLp)) :=
              Real.sqrt_le_sqrt hquad_z
    have hquad_w : 2 * (v 0 ^ 2 + v 1 ^ 2) ≤
        v ⬝ᵥ (Optimization.hessianMat regLogistic2D w *ᵥ v) := by
      have h2 := Matrix.dotProduct_mulVec_le_of_loewner (hH w).1 v
      have h2_lhs : v ⬝ᵥ ((μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) =
          2 * (v 0 ^ 2 + v 1 ^ 2) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, ite_true, ite_false, zero_ne_one, one_ne_zero,
          Fin.isValue, μ]
        ring
      rwa [h2_lhs] at h2
    have hconst : (1 / 4 : ℝ) ≤ M * Real.sqrt 2 * 2 := by
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      dsimp only [M]; nlinarith
    have hstep1 : (1 / 4 : ℝ) * |y.ofLp 0 - x.ofLp 0| ≤
        M * Optimization.hessianLocalNorm regLogistic2D z (y - x) * 2 := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_z (by norm_num : (0 : ℝ) ≤ 2 * M)
      have habs_nn : 0 ≤ |y.ofLp 0 - x.ofLp 0| := abs_nonneg _
      nlinarith
    have hlhs : v ⬝ᵥ ((Optimization.hessianMat regLogistic2D y -
        Optimization.hessianMat regLogistic2D x) *ᵥ v) =
        (logistic1D'' (y.ofLp 0) - logistic1D'' (x.ofLp 0)) * v 0 ^ 2 := by
      rw [hHy, hHx]
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue]
      ring
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hlhs]
    have hdiff_le : logistic1D'' (y.ofLp 0) - logistic1D'' (x.ofLp 0) ≤
        (1 / 4 : ℝ) * |y.ofLp 0 - x.ofLp 0| :=
      (le_abs_self _).trans hlip
    have hdiff_v0 : (logistic1D'' (y.ofLp 0) - logistic1D'' (x.ofLp 0)) * v 0 ^ 2 ≤
        ((1 / 4 : ℝ) * |y.ofLp 0 - x.ofLp 0|) * v 0 ^ 2 :=
      mul_le_mul_of_nonneg_right hdiff_le (sq_nonneg (v 0))
    have hrhs_nn : 0 ≤ M * Optimization.hessianLocalNorm regLogistic2D z (y - x) :=
      mul_nonneg (by norm_num [M]) (Optimization.hessianLocalNorm_nonneg _ _ _)
    calc (logistic1D'' (y.ofLp 0) - logistic1D'' (x.ofLp 0)) * v 0 ^ 2
        ≤ ((1 / 4 : ℝ) * |y.ofLp 0 - x.ofLp 0|) * (v 0 ^ 2 + v 1 ^ 2) := by
          have habs_nn : 0 ≤ (1 / 4 : ℝ) * |y.ofLp 0 - x.ofLp 0| := by positivity
          nlinarith [sq_nonneg (v 1)]
      _ ≤ (M * Optimization.hessianLocalNorm regLogistic2D z (y - x) * 2) *
            (v 0 ^ 2 + v 1 ^ 2) :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
      _ = (M * Optimization.hessianLocalNorm regLogistic2D z (y - x)) *
            (2 * (v 0 ^ 2 + v 1 ^ 2)) := by ring
      _ ≤ (M * Optimization.hessianLocalNorm regLogistic2D z (y - x)) *
            (v ⬝ᵥ (Optimization.hessianMat regLogistic2D w *ᵥ v)) :=
          mul_le_mul_of_nonneg_left hquad_w hrhs_nn
  have hnonquad : Optimization.hessianMat regLogistic2D 0 ≠
      Optimization.hessianMat regLogistic2D (WithLp.toLp 2 ![1, 0]) := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [hessianMat_regLogistic2D, hessianMat_regLogistic2D] at h00
    simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Fin.isValue, logistic1D'', neg_zero, Real.exp_zero] at h00
    have hexp_ne : Real.exp (-1 : ℝ) ≠ 1 := fun h ↦ by
      have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
      linarith
    have hpos1 : 0 < 1 + Real.exp (-1 : ℝ) := by positivity
    field_simp [hpos1.ne'] at h00
    ring_nf at h00
    have hsq0 : (1 - Real.exp (-1 : ℝ)) ^ 2 = 0 := by linarith
    exact hexp_ne (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
  have hdec0_eq : Optimization.newtonDecrement regLogistic2D x₀ = 1 / 3 := by
    rw [Optimization.newtonDecrement_def, Optimization.hessianDualNorm_def,
      (hasGradientAt_regLogistic2D x₀).gradient]
    have hH0 : (Optimization.hessianMat regLogistic2D x₀)⁻¹ =
        Matrix.of ![![(4 / 9 : ℝ), 0], ![0, (1 / 2 : ℝ)]] := by
      rw [hessianMat_regLogistic2D]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [x₀, logistic1D'', Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [hH0]
    have hq : (WithLp.toLp 2 ![logistic1D' (x₀.ofLp 0), 2 * x₀.ofLp 1]).ofLp ⬝ᵥ
        ((Matrix.of ![![(4 / 9 : ℝ), 0], ![0, (1 / 2 : ℝ)]]) *ᵥ
          (WithLp.toLp 2 ![logistic1D' (x₀.ofLp 0), 2 * x₀.ofLp 1]).ofLp) = 1 / 9 := by
      norm_num [x₀, logistic1D', dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hq, Real.sqrt_div (by norm_num), Real.sqrt_one, h9]
  have hloc : M * Optimization.newtonDecrement regLogistic2D x₀ ≤
      Real.log (3 / 2) / (4 * conditionNumber μ L) := by
    rw [hdec0_eq]
    have hlog := log_three_div_two_gt_two_fifths
    have hcond : conditionNumber μ L = 9 / 8 := by norm_num [conditionNumber_def, μ, L]
    rw [hcond]
    have hdiv : (2 / 5 : ℝ) / (9 / 2) < Real.log (3 / 2) / (9 / 2) :=
      div_lt_div_of_pos_right hlog (by norm_num)
    have h4 : (4 : ℝ) * (9 / 8) = 9 / 2 := by norm_num
    rw [h4]
    dsimp only [M]
    linarith
  exact ⟨by norm_num [M], by norm_num [μ], hsc, hH, hnonquad,
    by rw [hdec0_eq]; norm_num, hloc,
    fun k hk ↦ sr1CS_superlinear_rate (by norm_num [μ]) hsc hH hloc hk,
    fun k hk ↦ sr1CS_superlinear_rate_explicit (by norm_num [μ]) hsc hH hloc hk⟩

/-- Explicit counterexample to two intermediate proof steps in the superlinear-rate derivation
under all standing and local initialization hypotheses on `Fin 2`:
1. On `regLogistic2D` with `M = 1 / 8`, `μ = 2`, `L = 9 / 4`, `x₀ = 0` (`n = 2`), and `k = 5 > n`,
   replacing `∑_{i < k} ln(2 a_i) = k ln 2 + ∑_{i < k} ln a_i` by
   `n ln 2 + ∑_{i < k} (a_i - 1)` yields a strictly smaller quantity than the summed potential
   bound.
2. On `Optimization.halfNormSq2D` (`n = 2`) with `M' = 1`, `μ' = 1`, `L' = 65 / 64`, and
   `x₀' = (1 / 16, 0)`, `μ' • 1 ≤ J_0` and `tildeG_0 ≤ (9 L' / 8) • 1` hold, yet
   `(9 n / 8) ln κ < V(J_0, tildeG_0)`. -/
theorem regLogistic2D_thm6_proof_step_counterexample :
    let M : ℝ := 1 / 8
    let μ : ℝ := 2
    let L : ℝ := 9 / 4
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let J : ℕ → Matrix (Fin 2) (Fin 2) ℝ := sr1CSAvgHessian regLogistic2D M L x₀
    let tG : ℕ → Matrix (Fin 2) (Fin 2) ℝ := sr1CSCorrMat regLogistic2D M L x₀
    let a : ℕ → ℝ := sr1CSFactor regLogistic2D M L x₀
    let n : ℝ := (Fintype.card (Fin 2) : ℝ)
    let k : ℕ := 5
    let M' : ℝ := 1
    let μ' : ℝ := 1
    let L' : ℝ := 65 / 64
    let x₀' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 16, 0]
    (0 < M ∧ 0 < μ ∧
      IsStronglySelfConcordantNonneg regLogistic2D M ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Optimization.hessianMat regLogistic2D x ∧
          Optimization.hessianMat regLogistic2D x ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      M * Optimization.newtonDecrement regLogistic2D x₀ ≤
        Real.log (3 / 2) / (4 * conditionNumber μ L) ∧
      Fintype.card (Fin 2) < k ∧
      (logDetPotential (J 0) (tG 0) - logDetPotential (J k) (tG k) +
          2 * n * ∑ i ∈ Finset.Ico 1 (k + 1), (a i - 1) +
          n * Real.log 2 + ∑ i ∈ Finset.range k, (a i - 1)) <
        ∑ i ∈ Finset.range k,
          (logDetPotential (J i) (tG i) - logDetPotential (J (i + 1)) (tG (i + 1)) +
            2 * n * Real.log (a (i + 1)) + Real.log (2 * a i))) ∧
    (0 < M' ∧ 0 < μ' ∧
      IsStronglySelfConcordantNonneg Optimization.halfNormSq2D M' ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        μ' • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
            Optimization.hessianMat Optimization.halfNormSq2D x ∧
          Optimization.hessianMat Optimization.halfNormSq2D x ≤
            L' • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      M' * Optimization.newtonDecrement Optimization.halfNormSq2D x₀' ≤
        Real.log (3 / 2) / (4 * conditionNumber μ' L') ∧
      μ' • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        sr1CSAvgHessian Optimization.halfNormSq2D M' L' x₀' 0 ∧
      sr1CSCorrMat Optimization.halfNormSq2D M' L' x₀' 0 ≤
        (9 * L' / 8) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (9 * (Fintype.card (Fin 2) : ℝ) / 8) * Real.log (conditionNumber μ' L') <
        logDetPotential (sr1CSAvgHessian Optimization.halfNormSq2D M' L' x₀' 0)
          (sr1CSCorrMat Optimization.halfNormSq2D M' L' x₀' 0)) := by
  intro M μ L x₀ J tG a n k M' μ' L' x₀'
  obtain ⟨hM, hμ, hsc, hH, -, -, hloc, -, -⟩ := regLogistic2D_sr1CS_witness
  have hn_eq : n = 2 := by norm_num [n]
  have hIco :
      (∑ i ∈ Finset.Ico 1 (k + 1), (a i - 1)) = ∑ i ∈ Finset.range k, (a (i + 1) - 1) := by
    dsimp only [k]; simp [Finset.sum_Ico_succ_top, Finset.sum_range_succ]
  have hlhs_bound :
      2 * n * ∑ i ∈ Finset.Ico 1 (k + 1), (a i - 1) + ∑ i ∈ Finset.range k, (a i - 1) < 2 := by
    have h1 := mul_le_mul_of_nonneg_left log_three_div_two_le_nine_div_twenty_two
      (by norm_num : (0 : ℝ) ≤ 99 / 32)
    have h_ai1 := sr1CSFactor_succ_sum_le hμ hsc hH hloc k
    have h_ai0 := sr1CSFactor_sum_le hμ hsc hH hloc (by decide : 1 ≤ k)
    rw [hIco, hn_eq]; linarith
  have h2_lt_3log2 : (2 : ℝ) < 3 * Real.log 2 := by
    have hexp2 : Real.exp (2 : ℝ) < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, (Real.exp_pos 1).le]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log 8 := Real.log_lt_log (Real.exp_pos 2) hexp2
      _ = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_ai1_nn : 0 ≤ 2 * n * ∑ i ∈ Finset.range k, Real.log (a (i + 1)) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (one_le_sr1CSFactor hM.le L x₀ (i + 1)))
  have hlog_2ai_ge : (5 : ℝ) * Real.log 2 ≤ ∑ i ∈ Finset.range k, Real.log (2 * a i) := by
    calc (5 : ℝ) * Real.log 2 = ∑ _i ∈ Finset.range k, Real.log 2 := by simp [k]
      _ ≤ ∑ i ∈ Finset.range k, Real.log (2 * a i) := Finset.sum_le_sum fun i _ ↦ by
          have hai : 1 ≤ a i := one_le_sr1CSFactor hM.le L x₀ i
          rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_nonneg hai]
  have hnorm_x₀' : ‖x₀'‖ = 1 / 16 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀', Fin.isValue])
  have hJ0' : sr1CSAvgHessian Optimization.halfNormSq2D M' L' x₀' 0 = 1 := by
    rw [sr1CSAvgHessian_def, Optimization.averageHessianMat_def]
    simp only [Optimization.hessianMat_halfNormSq2D]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have htG0' : sr1CSCorrMat Optimization.halfNormSq2D M' L' x₀' 0 =
      (67 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sr1CSCorrMat_def, sr1CSFactor_def, sr1CSPrevRadius_zero, sr1CSRadius_def,
      sr1CSIter_zero, Optimization.hessianLocalNorm_halfNormSq2D, sr1CSMat_zero]
    have hG0_inv : (L' • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        L'⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num [L']),
        one_smul, Matrix.mul_one])
    have hdir0 : sr1CSDir Optimization.halfNormSq2D M' L' x₀' 0 = -(L'⁻¹ • x₀') := by
      ext i; simp [sr1CSDir_def, sr1CSMat_zero, sr1CSIter_zero, Optimization.gradient_halfNormSq2D,
        hG0_inv, Matrix.smul_mulVec]
    have hrad0 : ‖sr1CSDir Optimization.halfNormSq2D M' L' x₀' 0‖ = 4 / 65 := by
      rw [hdir0, norm_neg, norm_smul, Real.norm_eq_abs, hnorm_x₀']; norm_num [L']
    rw [hrad0, smul_smul]; congr 1; norm_num [M', L']
  refine ⟨⟨hM, hμ, hsc, hH, hloc, by decide, ?_⟩,
    ⟨by norm_num [M'], by norm_num [μ'],
      IsStronglySelfConcordantNonneg.of_isStronglySelfConcordant
        Optimization.isStronglySelfConcordant_halfNormSq2D,
      fun x ↦ ?_, ?_, by rw [hJ0']; simp [μ'], ?_, ?_⟩⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_range_sub' (fun i ↦ logDetPotential (J i) (tG i)) k, hn_eq] at *; linarith
  · rw [Optimization.hessianMat_halfNormSq2D]
    refine ⟨by simp [μ'], ?_⟩
    rw [Matrix.le_iff,
      show L' • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = (L' - 1) • 1 by rw [sub_smul, one_smul]]
    exact Matrix.PosSemidef.one.smul (by norm_num [L'])
  · rw [Optimization.newtonDecrement_halfNormSq2D, hnorm_x₀',
      show conditionNumber μ' L' = 65 / 64 by norm_num [conditionNumber_def, μ', L']]
    have hdiv := div_lt_div_of_pos_right log_three_div_two_gt_two_fifths
      (by norm_num : (0 : ℝ) < 4 * (65 / 64))
    dsimp only [M']; linarith
  · rw [htG0', Matrix.le_iff, show (9 * L' / 8) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (67 / 64 : ℝ) • 1 = (9 * L' / 8 - 67 / 64) • 1 by rw [sub_smul]]
    exact Matrix.PosSemidef.one.smul (by norm_num [L'])
  · rw [hJ0', htG0', logDetPotential_smul_right Matrix.PosDef.one Matrix.PosDef.one (by norm_num),
      logDetPotential_self Matrix.PosDef.one, add_zero,
      show conditionNumber μ' L' = 65 / 64 by norm_num [conditionNumber_def, μ', L'],
      show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num]
    have hlog_lt := Real.log_lt_log (by positivity)
      (by norm_num : ((65 / 64 : ℝ) ^ (9 : ℕ)) < (67 / 64 : ℝ) ^ (8 : ℕ))
    rw [Real.log_pow, Real.log_pow] at hlog_lt; push_cast at hlog_lt; linarith

end RegularizedLogisticWitness

end Papers.arxiv_2105_07162
