module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Amat, David Levin, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Explicit multivariate approximations from cell-average
   data", arXiv:2112.10119v1, https://arxiv.org/abs/2112.10119v1. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10119.Defs
public import Papers.arxiv_2112_10119.UnivariateQuasiInterp
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multivariate $q$-Average Quasi-Interpolation Operators and Convergence

Formalizes Section 3.3 of Amat–Levin–Ruiz-Alvarez–Yáñez (`arXiv:2112.10119`) on canonical
`BSpline`, `MvPolynomial`, `ContDiffOn`, and product Bochner integral carriers under standard
Lean axioms:

* Tensor-product factorizations of `multiQKernelScaled`, `multiQAverage`, `multiSpeleersLinear`,
  `multiQuasiInterp`, and `multiQQuasiInterp`, plus B-spline partition of unity.
* Exactness of `multiQuasiInterp` (`Q_{\mathbf{p}}`) on tensor-product polynomials
  `\Pi^{\mathbf{p}}(\mathbb{R})`.
* Repaired multivariate coefficient invariance Corollary (Corollary 3.8,
  `multiSpeleersLinear_qAverage_eq`) and concrete counterexample
  (`exists_multiSpeleersLinear_paperLiteral_ne`) for the literal RHS `L_p(f^q_{n,p})` typo.
* Operator equivalence `multiQQuasiInterp_eq_multiQuasiInterp`
  (`Q^q_{\mathbf{p}}(P) = Q_{\mathbf{p}}(P)`), the 2D `(p = (2, 2), q = 1)` stencil example
  (Example 3.2 `example_multi_p2_q1`), polynomial exactness `multiQQuasiInterp_poly_eq`, and
  `O(h^{\min_l p_l + 1})` convergence (Corollary 3.10: `multiQQuasiInterp_error_bound`,
  `multiQQuasiInterp_isBigO`), plus a non-vacuity witness (`exists_multiQQuasiInterp_nonvacuous`).

## Source correspondence

`main.tex` (`arXiv:2112.10119v1`, Section 3.3, lines 754–815):
Equations (54)–(59), Corollaries 3.8–3.10, and Example 3.2.

## Formalization notes

In Corollary 3.8 (`main.tex:779`), the printed RHS writes
`L_{\mathbf{p}}(f^q_{\mathbf{n},\mathbf{p}})` instead of
`L_{\mathbf{p}}(f_{\mathbf{n},\mathbf{p}})`. `exists_multiSpeleersLinear_paperLiteral_ne`
refutes the literal statement at `k = 2`, `p = (2, 2)`, `q = 1`, `h = 1`, `n = (0, 0)` on
`P(x, y) = x^2 + y^2` (`-1/2 ≠ -1/3`), and `multiSpeleersLinear_qAverage_eq` proves the repaired
identity.
-/

public section

namespace Papers.arxiv_2112_10119

open Finset MeasureTheory MvPolynomial
open scoped Topology

/-! ### 1. Tensor-Product Factorizations and Partition of Unity -/

private lemma sum_piFinset_finSucc {k : ℕ} {α β : Type*} [AddCommMonoid β]
    (S : Fin (k + 1) → Finset α) (F : (Fin (k + 1) → α) → β) :
    ∑ x ∈ Fintype.piFinset S, F x =
      ∑ a ∈ S 0, ∑ y ∈ Fintype.piFinset (fun l : Fin k ↦ S l.succ), F (Fin.cons a y) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ (x 0, Fin.tail x))
    (fun x hx ↦ Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hx 0,
      Fintype.mem_piFinset.mpr fun l ↦ Fintype.mem_piFinset.mp hx l.succ⟩)
    (fun x₁ _ x₂ _ heq ↦ by
      have h0 : x₁ 0 = x₂ 0 := congrArg Prod.fst heq
      have ht : Fin.tail x₁ = Fin.tail x₂ := congrArg Prod.snd heq
      ext l
      refine Fin.cases h0 (fun j ↦ congrFun ht j) l)
    (fun p hp ↦ ⟨Fin.cons p.1 p.2, Fintype.mem_piFinset.mpr fun l ↦ by
        refine Fin.cases ?_ ?_ l
        · exact (Finset.mem_product.mp hp).1
        · intro j; exact Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2 j,
      Prod.ext rfl (by ext l; simp)⟩)
    (fun x _ ↦ by simp)

private lemma sum_piFinset_const_prod {k : ℕ} {α : Type*}
    (S : Fin k → Finset α) (F : Fin k → α → ℝ) :
    ∑ x ∈ Fintype.piFinset S, ∏ l : Fin k, F l (x l) = ∏ l : Fin k, ∑ a ∈ S l, F l a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_piFinset_finSucc]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih,
      ← Finset.sum_mul]

/-- Scaled multivariate kernel factors as the product of scaled univariate kernels. -/
theorem multiQKernelScaled_eq_prod {k : ℕ} (q : ℕ) (h : ℝ) (x : Fin k → ℝ) :
    multiQKernelScaled q h x = ∏ l : Fin k, qKernelScaled q h (x l) := by
  simp only [multiQKernelScaled_apply, multiQKernel_apply, qKernelScaled_apply,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

/-- Nonnegativity of `multiQKernelScaled` for `0 < h`. -/
theorem multiQKernelScaled_nonneg {k : ℕ} (q : ℕ) {h : ℝ} (hh : 0 < h) (x : Fin k → ℝ) :
    0 ≤ multiQKernelScaled q h x := by
  rw [multiQKernelScaled_eq_prod]
  exact Finset.prod_nonneg fun l _ ↦ qKernelScaled_nonneg q hh (x l)

/-- For `1 ≤ q` and `0 < h`, `multiQKernelScaled q h` integrates to `1` over `Fin k → ℝ`. -/
theorem integral_multiQKernelScaled_eq_one {k : ℕ} {q : ℕ} (hq : 1 ≤ q) {h : ℝ} (hh : 0 < h) :
    ∫ x : Fin k → ℝ, multiQKernelScaled q h x = 1 := by
  simp_rw [multiQKernelScaled_eq_prod]
  rw [integral_fin_nat_prod_volume_eq_prod (fun _ : Fin k ↦ qKernelScaled q h)]
  exact Finset.prod_eq_one fun _ _ ↦ integral_qKernelScaled_eq_one hq hh

/-- Tensor-product factorization of `multiQAverage` on separable product functions. -/
theorem multiQAverage_prod {k : ℕ} (q : ℕ) (g : Fin k → ℝ → ℝ) (h : ℝ) (n : Fin k → ℤ) :
    multiQAverage q (fun x ↦ ∏ l : Fin k, g l (x l)) h n =
      ∏ l : Fin k, qAverage q (g l) h (n l) := by
  cases q with
  | zero => simp [multiQAverage_zero, qAverage_zero]
  | succ r =>
    simp only [multiQAverage_succ, qAverage_succ, multiQKernelScaled_eq_prod,
      ← Finset.prod_mul_distrib]
    exact integral_fin_nat_prod_volume_eq_prod
      (fun l t ↦ g l t * qKernelScaled (r + 1) h (t - (n l : ℝ) * h))

/-- Tensor-product factorization of `multiSpeleersLinear` on separable index functions. -/
theorem multiSpeleersLinear_prod {k : ℕ} (p : Fin k → ℕ) (v : Fin k → ℤ → ℝ) :
    multiSpeleersLinear p (fun j ↦ ∏ l : Fin k, v l (j l)) =
      ∏ l : Fin k, BSpline.speleersLinear (p l) (v l) := by
  simp only [multiSpeleersLinear_apply, multiSpeleersWeight_apply, multiSpeleersNodes_def,
    ← Finset.prod_mul_distrib, BSpline.speleersLinear_apply]
  exact sum_piFinset_const_prod (fun l ↦ BSpline.speleersNodes (p l))
    (fun l j ↦ BSpline.speleersWeight (p l) j * v l j)

private noncomputable def activeMultiIndices {k : ℕ} (p : Fin k → ℕ) (x : Fin k → ℝ) (h : ℝ) :
    Finset (Fin k → ℤ) :=
  Fintype.piFinset fun l ↦ BSpline.activeCardinalIndices (p l) (x l / h)

private lemma mem_activeMultiIndices_of_ne_zero {k : ℕ} {p : Fin k → ℕ} {x : Fin k → ℝ}
    {h : ℝ} {n : Fin k → ℤ}
    (hn : multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) ≠ 0) :
    n ∈ activeMultiIndices p x h := by
  rw [activeMultiIndices, Fintype.mem_piFinset]
  intro l
  refine BSpline.mem_activeCardinalIndices_of_ne_zero fun hzero ↦ hn ?_
  rw [multiCardinalBasis_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ l) hzero

private lemma multiQuasiInterp_eq_sum_active {k : ℕ} (p : Fin k → ℕ) (f : (Fin k → ℝ) → ℝ)
    (h : ℝ) (x : Fin k → ℝ) :
    multiQuasiInterp p f h x = ∑ n ∈ activeMultiIndices p x h,
      multiSpeleersLinear p (fun j ↦ f (fun l ↦ ((n l + j l : ℤ) : ℝ) * h)) *
        multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) := by
  rw [multiQuasiInterp_apply]
  exact tsum_eq_sum fun n hn ↦ by
    by_contra hne
    exact hn (mem_activeMultiIndices_of_ne_zero (right_ne_zero_of_mul hne))

private lemma multiQQuasiInterp_eq_sum_active {k : ℕ} (p : Fin k → ℕ) (q : ℕ)
    (f : (Fin k → ℝ) → ℝ) (h : ℝ) (x : Fin k → ℝ) :
    multiQQuasiInterp p q f h x = ∑ n ∈ activeMultiIndices p x h,
      multiSpeleersLinear (fun l ↦ p l + q) (fun j ↦ multiQAverage q f h (fun l ↦ n l + j l)) *
        multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) := by
  rw [multiQQuasiInterp_apply]
  exact tsum_eq_sum fun n hn ↦ by
    by_contra hne
    exact hn (mem_activeMultiIndices_of_ne_zero (right_ne_zero_of_mul hne))

/-- Partition of unity for `multiCardinalBasis` over active index boxes. -/
theorem sum_multiCardinalBasis_active_eq_one {k : ℕ} (p : Fin k → ℕ) (x : Fin k → ℝ) (h : ℝ) :
    ∑ n ∈ Fintype.piFinset (fun l ↦ BSpline.activeCardinalIndices (p l) (x l / h)),
      multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) = 1 := by
  simp only [multiCardinalBasis_apply]
  rw [sum_piFinset_const_prod (fun l ↦ BSpline.activeCardinalIndices (p l) (x l / h))
    (fun l j ↦ BSpline.cardinalBasis (p l) (x l / h - (j : ℝ)))]
  exact Finset.prod_eq_one fun l _ ↦ BSpline.sum_cardinalBasis_active_eq_one (p l) (x l / h)

/-- Tensor-product factorization of `multiQuasiInterp` on separable product functions. -/
theorem multiQuasiInterp_prod {k : ℕ} (p : Fin k → ℕ) (g : Fin k → ℝ → ℝ) (h : ℝ)
    (x : Fin k → ℝ) :
    multiQuasiInterp p (fun y ↦ ∏ l : Fin k, g l (y l)) h x =
      ∏ l : Fin k, BSpline.speleersQuasiInterp (p l) (g l) h (x l) := by
  rw [multiQuasiInterp_eq_sum_active]
  have hterm : ∀ n ∈ activeMultiIndices p x h,
      multiSpeleersLinear p (fun j ↦ ∏ l : Fin k, g l (((n l + j l : ℤ) : ℝ) * h)) *
        multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) =
      ∏ l : Fin k,
        BSpline.speleersLinear (p l) (fun j ↦ g l (((n l + j : ℤ) : ℝ) * h)) *
          BSpline.cardinalBasis (p l) (x l / h - (n l : ℝ)) := by
    intro n _
    rw [multiSpeleersLinear_prod p (fun l z ↦ g l (((n l + z : ℤ) : ℝ) * h)),
      multiCardinalBasis_apply, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl hterm, activeMultiIndices,
    sum_piFinset_const_prod (fun l ↦ BSpline.activeCardinalIndices (p l) (x l / h))
      (fun l m ↦ BSpline.speleersLinear (p l) (fun j ↦ g l (((m + j : ℤ) : ℝ) * h)) *
        BSpline.cardinalBasis (p l) (x l / h - (m : ℝ)))]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [BSpline.speleersQuasiInterp_eq_sum_active]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [BSpline.speleersFunctional_apply]

/-- Tensor-product factorization of `multiQQuasiInterp` on separable product functions. -/
theorem multiQQuasiInterp_prod {k : ℕ} (p : Fin k → ℕ) (q : ℕ) (g : Fin k → ℝ → ℝ) (h : ℝ)
    (x : Fin k → ℝ) :
    multiQQuasiInterp p q (fun y ↦ ∏ l : Fin k, g l (y l)) h x =
      ∏ l : Fin k, qQuasiInterp (p l) q (g l) h (x l) := by
  rw [multiQQuasiInterp_eq_sum_active]
  have hterm : ∀ n ∈ activeMultiIndices p x h,
      multiSpeleersLinear (fun l ↦ p l + q)
          (fun j ↦ multiQAverage q (fun y ↦ ∏ l : Fin k, g l (y l)) h (fun l ↦ n l + j l)) *
        multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) =
      ∏ l : Fin k, BSpline.speleersLinear (p l + q) (fun j ↦ qAverage q (g l) h (n l + j)) *
        BSpline.cardinalBasis (p l) (x l / h - (n l : ℝ)) := by
    intro n _
    have havg : (fun j : Fin k → ℤ ↦
        multiQAverage q (fun y ↦ ∏ l : Fin k, g l (y l)) h (fun l ↦ n l + j l)) =
        fun j ↦ ∏ l : Fin k, qAverage q (g l) h (n l + j l) :=
      funext fun j ↦ multiQAverage_prod q g h (fun l ↦ n l + j l)
    rw [havg, multiSpeleersLinear_prod (fun l ↦ p l + q)
        (fun l z ↦ qAverage q (g l) h (n l + z)),
      multiCardinalBasis_apply, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl hterm, activeMultiIndices,
    sum_piFinset_const_prod (fun l ↦ BSpline.activeCardinalIndices (p l) (x l / h))
      (fun l m ↦ BSpline.speleersLinear (p l + q) (fun j ↦ qAverage q (g l) h (m + j)) *
        BSpline.cardinalBasis (p l) (x l / h - (m : ℝ)))]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [qQuasiInterp_apply]
  symm
  exact tsum_eq_sum fun n hn ↦ by
    by_contra hne
    exact hn (BSpline.mem_activeCardinalIndices_of_ne_zero (right_ne_zero_of_mul hne))

/-- Exact polynomial reproduction of `multiQuasiInterp` (`Q_{\mathbf{p}}`) on `\Pi^{\mathbf{p}}`. -/
theorem multiQuasiInterp_poly_eq {k : ℕ} (p : Fin k → ℕ) {h : ℝ} (hh : 0 < h)
    {P : MvPolynomial (Fin k) ℝ} (hP : ∀ l, P.degreeOf l ≤ p l) (x : Fin k → ℝ) :
    multiQuasiInterp p (fun y ↦ MvPolynomial.eval y P) h x = MvPolynomial.eval x P := by
  have heval : (fun y : Fin k → ℝ ↦ MvPolynomial.eval y P) =
      fun y ↦ ∑ d ∈ P.support, P.coeff d * ∏ l : Fin k, y l ^ (d l) :=
    funext fun y ↦ by rw [MvPolynomial.eval_eq']
  rw [heval, multiQuasiInterp_eq_sum_active]
  conv_rhs => rw [MvPolynomial.eval_eq']
  have hlin : ∀ n : Fin k → ℤ,
      multiSpeleersLinear p (fun j ↦
        ∑ d ∈ P.support, P.coeff d * ∏ l : Fin k, (((n l + j l : ℤ) : ℝ) * h) ^ (d l)) =
      ∑ d ∈ P.support, P.coeff d *
        multiSpeleersLinear p (fun j ↦ ∏ l : Fin k, (((n l + j l : ℤ) : ℝ) * h) ^ (d l)) := by
    intro n
    simp only [multiSpeleersLinear_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hlin, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [show (∑ n ∈ activeMultiIndices p x h,
      P.coeff d * multiSpeleersLinear p (fun j ↦ ∏ l : Fin k, (((n l + j l : ℤ) : ℝ) * h) ^ (d l)) *
        multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ))) =
    P.coeff d * ∑ n ∈ activeMultiIndices p x h,
      multiSpeleersLinear p (fun j ↦ ∏ l : Fin k, (((n l + j l : ℤ) : ℝ) * h) ^ (d l)) *
        multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [← multiQuasiInterp_eq_sum_active p (fun y ↦ ∏ l : Fin k, y l ^ (d l)) h x,
    multiQuasiInterp_prod p (fun l t ↦ t ^ (d l)) h x]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hdl : ((Polynomial.X : Polynomial ℝ) ^ (d l)).natDegree ≤ p l := by
    simpa [Polynomial.natDegree_X_pow] using (MvPolynomial.monomial_le_degreeOf l hd).trans (hP l)
  simpa [Polynomial.eval_pow, Polynomial.eval_X] using
    BSpline.speleersQuasiInterp_poly_eq (p l) hh.ne' hdl (x l)

/-! ### 2. Coefficient Invariance (Repaired Corollary 3.8) and Discrepancy #3 -/

private lemma integrable_pow_mul_qKernelScaled (d r : ℕ) {h : ℝ} (hh : 0 < h) (m : ℤ) :
    Integrable (fun t : ℝ ↦ t ^ d * qKernelScaled (r + 1) h (t - (m : ℝ) * h)) := by
  let a : ℝ := (m : ℝ) * h - (((r + 1 : ℕ) : ℝ) / 2) * h
  let b : ℝ := (m : ℝ) * h + (((r + 1 : ℕ) : ℝ) / 2) * h
  have hsupp : ∀ t : ℝ, qKernelScaled (r + 1) h (t - (m : ℝ) * h) ≠ 0 → t ∈ Set.Icc a b := by
    intro t ht
    have hmem := qKernelScaled_support_subset (r + 1) hh ht
    rw [Set.mem_Icc] at hmem ⊢
    exact ⟨by dsimp [a]; linarith [hmem.1], by dsimp [b]; linarith [hmem.2]⟩
  have hind : (Set.Icc a b).indicator
      (fun t : ℝ ↦ t ^ d * qKernelScaled (r + 1) h (t - (m : ℝ) * h)) =
      fun t : ℝ ↦ t ^ d * qKernelScaled (r + 1) h (t - (m : ℝ) * h) := by
    ext t; by_cases ht : t ∈ Set.Icc a b
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht]; by_contra hne
      exact ht (hsupp t (right_ne_zero_of_mul (Ne.symm hne)))
  rw [← hind, integrable_indicator_iff measurableSet_Icc]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_pow d).continuousOn (s := Set.Icc a b))
  have hae : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ d * qKernelScaled (r + 1) h (t - (m : ℝ) * h))
      (volume.restrict (Set.Icc a b)) :=
    ((continuous_pow d).measurable.mul (by
      simp_rw [qKernelScaled_apply, qKernel_succ]
      exact measurable_const.mul ((BSpline.measurable_cardinalBasis r).comp
        ((measurable_id.sub_const _).div_const h)))).aestronglyMeasurable
  refine IntegrableOn.of_bound measure_Icc_lt_top hae (M * h⁻¹) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hMt : |t ^ d| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht
  rw [Real.norm_eq_abs, abs_mul, qKernelScaled_apply, qKernel_succ, abs_mul,
    abs_of_pos (inv_pos.mpr hh), abs_of_nonneg (BSpline.cardinalBasis_nonneg r _)]
  calc |t ^ d| * (h⁻¹ * BSpline.cardinalBasis r ((t - (m : ℝ) * h) / h))
      ≤ M * (h⁻¹ * 1) := mul_le_mul hMt
        (mul_le_mul_of_nonneg_left (BSpline.cardinalBasis_le_one r _) (inv_nonneg.mpr hh.le))
        (mul_nonneg (inv_nonneg.mpr hh.le) (BSpline.cardinalBasis_nonneg r _))
        ((abs_nonneg _).trans hMt)
    _ = M * h⁻¹ := by ring

private lemma multiQAverage_mvPolynomial_eq {k : ℕ} (q : ℕ) (P : MvPolynomial (Fin k) ℝ)
    {h : ℝ} (hh : 0 < h) (m : Fin k → ℤ) :
    multiQAverage q (fun x ↦ MvPolynomial.eval x P) h m =
      ∑ d ∈ P.support, P.coeff d *
        multiQAverage q (fun x ↦ ∏ l : Fin k, x l ^ (d l)) h m := by
  have heval : (fun x : Fin k → ℝ ↦ MvPolynomial.eval x P) =
      fun x ↦ ∑ d ∈ P.support, P.coeff d * ∏ l : Fin k, x l ^ (d l) :=
    funext fun x ↦ by rw [MvPolynomial.eval_eq']
  rw [heval]
  cases q with
  | zero => simp only [multiQAverage_zero]
  | succ r =>
    simp only [multiQAverage_succ, Finset.sum_mul]
    have hint : ∀ d ∈ P.support, Integrable (fun x : Fin k → ℝ ↦
        (P.coeff d * ∏ l : Fin k, x l ^ (d l)) *
          multiQKernelScaled (r + 1) h (fun l ↦ x l - (m l : ℝ) * h)) := by
      intro d _
      rw [show (fun x : Fin k → ℝ ↦ (P.coeff d * ∏ l : Fin k, x l ^ (d l)) *
          multiQKernelScaled (r + 1) h (fun l ↦ x l - (m l : ℝ) * h)) =
          fun x ↦ P.coeff d * ∏ l : Fin k,
            (x l ^ (d l) * qKernelScaled (r + 1) h (x l - (m l : ℝ) * h)) from funext fun x ↦ by
        rw [multiQKernelScaled_eq_prod, mul_assoc, ← Finset.prod_mul_distrib]]
      exact (Integrable.fin_nat_prod fun l ↦
        integrable_pow_mul_qKernelScaled (d l) r hh (m l)).const_mul _
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- **Repaired Corollary 3.8** (Section 3.3, line 776): for any tensor-product
polynomial `P ∈ \Pi^{\mathbf{p}}` (`∀ l, P.degreeOf l ≤ p l`), `0 < h`, `q : ℕ`, and
`n : Fin k → ℤ`, `multiSpeleersLinear (p + q)` on the `q`-average data of `P` equals
`multiSpeleersLinear p` on the point-value data of `P`. -/
theorem multiSpeleersLinear_qAverage_eq {k : ℕ} (p : Fin k → ℕ) (q : ℕ) {h : ℝ} (hh : 0 < h)
    (n : Fin k → ℤ) {P : MvPolynomial (Fin k) ℝ} (hP : ∀ l, P.degreeOf l ≤ p l) :
    multiSpeleersLinear (fun l ↦ p l + q)
        (fun j ↦ multiQAverage q (fun x ↦ MvPolynomial.eval x P) h (fun l ↦ n l + j l)) =
      multiSpeleersLinear p
        (fun j ↦ MvPolynomial.eval (fun l ↦ ((n l + j l : ℤ) : ℝ) * h) P) := by
  have hlhs :
      multiSpeleersLinear (fun l ↦ p l + q)
          (fun j ↦ multiQAverage q (fun x ↦ MvPolynomial.eval x P) h (fun l ↦ n l + j l)) =
        ∑ d ∈ P.support, P.coeff d *
          multiSpeleersLinear (fun l ↦ p l + q)
            (fun j ↦ multiQAverage q (fun x ↦ ∏ l : Fin k, x l ^ (d l)) h
              (fun l ↦ n l + j l)) := by
    simp_rw [multiQAverage_mvPolynomial_eq q P hh, multiSpeleersLinear_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs :
      multiSpeleersLinear p
          (fun j ↦ MvPolynomial.eval (fun l ↦ ((n l + j l : ℤ) : ℝ) * h) P) =
        ∑ d ∈ P.support, P.coeff d *
          multiSpeleersLinear p
            (fun j ↦ ∏ l : Fin k, (((n l + j l : ℤ) : ℝ) * h) ^ (d l)) := by
    simp_rw [MvPolynomial.eval_eq', multiSpeleersLinear_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  have havg_prod : (fun j : Fin k → ℤ ↦
      multiQAverage q (fun x ↦ ∏ l : Fin k, x l ^ (d l)) h (fun l ↦ n l + j l)) =
      fun j ↦ ∏ l : Fin k, qAverage q (fun t : ℝ ↦ t ^ (d l)) h (n l + j l) :=
    funext fun j ↦ multiQAverage_prod q (fun l t ↦ t ^ (d l)) h (fun l ↦ n l + j l)
  rw [havg_prod,
    multiSpeleersLinear_prod (fun l ↦ p l + q)
      (fun l z ↦ qAverage q (fun t : ℝ ↦ t ^ (d l)) h (n l + z)),
    multiSpeleersLinear_prod p (fun l z ↦ (((n l + z : ℤ) : ℝ) * h) ^ (d l))]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hdl : ((Polynomial.X : Polynomial ℝ) ^ (d l)).natDegree ≤ p l := by
    simpa [Polynomial.natDegree_X_pow] using (MvPolynomial.monomial_le_degreeOf l hd).trans (hP l)
  simpa [Polynomial.eval_pow, Polynomial.eval_X, BSpline.speleersFunctional_apply] using
    speleersLinear_qAverage_poly_eq hh (n l) hdl

/-- Multivariate switch invariance across any two average orders `q₁, q₂ : ℕ` on
`\Pi^{\mathbf{p}}`. -/
theorem multiSpeleersLinear_qAverage_eq_qAverage {k : ℕ} (p : Fin k → ℕ) (q₁ q₂ : ℕ)
    {h : ℝ} (hh : 0 < h) (n : Fin k → ℤ) {P : MvPolynomial (Fin k) ℝ}
    (hP : ∀ l, P.degreeOf l ≤ p l) :
    multiSpeleersLinear (fun l ↦ p l + q₁)
        (fun j ↦ multiQAverage q₁ (fun x ↦ MvPolynomial.eval x P) h (fun l ↦ n l + j l)) =
      multiSpeleersLinear (fun l ↦ p l + q₂)
        (fun j ↦ multiQAverage q₂ (fun x ↦ MvPolynomial.eval x P) h (fun l ↦ n l + j l)) :=
  (multiSpeleersLinear_qAverage_eq p q₁ hh n hP).trans
    (multiSpeleersLinear_qAverage_eq p q₂ hh n hP).symm

private lemma sum_three_int (f : ℤ → ℝ) :
    ∑ a ∈ ({-1, 0, 1} : Finset ℤ), f a = f (-1) + f 0 + f 1 := by
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

private lemma sum_three_fin1 (f : (Fin 1 → ℤ) → ℝ) :
    ∑ y ∈ ({![-1], ![0], ![1]} : Finset (Fin 1 → ℤ)), f y = f ![-1] + f ![0] + f ![1] := by
  have h1 : (![-1] : Fin 1 → ℤ) ∉ ({![0], ![1]} : Finset (Fin 1 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> have := congrFun h 0 <;> norm_num at this
  have h2 : (![0] : Fin 1 → ℤ) ≠ ![1] := by
    intro h; have := congrFun h 0; norm_num at this
  rw [Finset.sum_insert h1, Finset.sum_pair h2]
  ring

private lemma multiSpeleersLinear_two_two_eq (v : (Fin 2 → ℤ) → ℝ) :
    multiSpeleersLinear ![2, 2] v =
      (25 / 16 : ℝ) * v ![0, 0] -
        (5 / 32 : ℝ) * (v ![-1, 0] + v ![1, 0] + v ![0, -1] + v ![0, 1]) +
        (1 / 64 : ℝ) * (v ![-1, -1] + v ![1, 1] + v ![1, -1] + v ![-1, 1]) := by
  rw [multiSpeleersLinear_apply, multiSpeleersNodes_def, sum_piFinset_finSucc]
  have hN2 : BSpline.speleersNodes 2 = {-1, 0, 1} := by decide
  have h20 : (![2, 2] (0 : Fin 2)) = 2 := rfl
  have h2s : (![2, 2] (0 : Fin 1).succ) = 2 := rfl
  have hN2_tail : (Fintype.piFinset fun l : Fin 1 ↦ BSpline.speleersNodes (![2, 2] l.succ)) =
      {![-1], ![0], ![1]} := by
    ext y
    simp only [Fintype.mem_piFinset, Fin.forall_fin_one, h2s, hN2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · left; ext i; fin_cases i; exact h
      · right; left; ext i; fin_cases i; exact h
      · right; right; ext i; fin_cases i; exact h
    · rintro (rfl | rfl | rfl) <;> simp
  simp only [h20, hN2, hN2_tail, sum_three_int, sum_three_fin1]
  have hc : ∀ a b : ℤ, Fin.cons a ![b] = ![a, b] := fun a b ↦ by
    ext i; fin_cases i <;> rfl
  simp only [multiSpeleersWeight_apply, Fin.prod_univ_two, hc, Matrix.cons_val_zero,
    Matrix.cons_val_one, BSpline.speleersWeight_neg, BSpline.speleersWeight_low_deg.2.1,
    BSpline.speleersWeight_low_deg.2.2.1]
  ring

private lemma multiQAverage_one_sumSq (j : Fin 2 → ℤ) :
    multiQAverage 1 (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) 1 j =
      (j 0 : ℝ) ^ 2 + (j 1 : ℝ) ^ 2 + 1 / 6 := by
  have hq_sq : ∀ m : ℤ, qAverage 1 (fun t : ℝ ↦ t ^ 2) 1 m = (m : ℝ) ^ 2 + 1 / 12 := fun m ↦ by
    rw [qAverage_one_eq_cellAverage _ zero_lt_one m, BSpline.cellAverage_apply, inv_one, one_mul]
    simp [integral_pow]; ring_nf
  have hq_one : ∀ m : ℤ, qAverage 1 (fun _ : ℝ ↦ 1) 1 m = 1 := fun m ↦ by
    rw [qAverage_one_eq_cellAverage _ zero_lt_one m, BSpline.cellAverage_apply, inv_one, one_mul]
    simp; norm_num
  let f0 : Fin 2 → ℝ → ℝ := fun l t ↦
    (if l = 0 then t ^ 2 else (1 : ℝ)) * qKernelScaled 1 1 (t - (j l : ℝ) * 1)
  let f1 : Fin 2 → ℝ → ℝ := fun l t ↦
    (if l = 1 then t ^ 2 else (1 : ℝ)) * qKernelScaled 1 1 (t - (j l : ℝ) * 1)
  have hf0_eq : (fun x : Fin 2 → ℝ ↦
      x 0 ^ 2 * multiQKernelScaled 1 1 (fun l ↦ x l - (j l : ℝ) * 1)) =
      fun x ↦ ∏ l : Fin 2, f0 l (x l) := funext fun x ↦ by
    simp only [f0, multiQKernelScaled_eq_prod, Fin.prod_univ_two, ite_true, Fin.isValue,
      one_ne_zero, ite_false]
    ring
  have hf1_eq : (fun x : Fin 2 → ℝ ↦
      x 1 ^ 2 * multiQKernelScaled 1 1 (fun l ↦ x l - (j l : ℝ) * 1)) =
      fun x ↦ ∏ l : Fin 2, f1 l (x l) := funext fun x ↦ by
    simp only [f1, multiQKernelScaled_eq_prod, Fin.prod_univ_two, Fin.isValue, zero_ne_one,
      ite_false, ite_true]
    ring
  have h1 : Integrable (fun x : Fin 2 → ℝ ↦
      x 0 ^ 2 * multiQKernelScaled 1 1 (fun l ↦ x l - (j l : ℝ) * 1)) := by
    rw [hf0_eq]
    refine Integrable.fin_nat_prod (μ := fun _ : Fin 2 ↦ volume) fun l ↦ ?_
    fin_cases l
    · simpa [f0] using integrable_pow_mul_qKernelScaled 2 0 zero_lt_one (j 0)
    · simpa [f0] using integrable_pow_mul_qKernelScaled 0 0 zero_lt_one (j 1)
  have h2 : Integrable (fun x : Fin 2 → ℝ ↦
      x 1 ^ 2 * multiQKernelScaled 1 1 (fun l ↦ x l - (j l : ℝ) * 1)) := by
    rw [hf1_eq]
    refine Integrable.fin_nat_prod (μ := fun _ : Fin 2 ↦ volume) fun l ↦ ?_
    fin_cases l
    · simpa [f1] using integrable_pow_mul_qKernelScaled 0 0 zero_lt_one (j 0)
    · simpa [f1] using integrable_pow_mul_qKernelScaled 2 0 zero_lt_one (j 1)
  rw [multiQAverage_succ, show (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 + x 1 ^ 2) *
      multiQKernelScaled 1 1 (fun l ↦ x l - (j l : ℝ) * 1)) =
      fun x ↦ x 0 ^ 2 * multiQKernelScaled 1 1 (fun l ↦ x l - (j l : ℝ) * 1) +
        x 1 ^ 2 * multiQKernelScaled 1 1 (fun l ↦ x l - (j l : ℝ) * 1) from
      funext fun x ↦ by ring, integral_add h1 h2]
  have h1_eq : (∫ x : Fin 2 → ℝ,
      x 0 ^ 2 * multiQKernelScaled 1 1 (fun l ↦ x l - (j l : ℝ) * 1)) =
      (j 0 : ℝ) ^ 2 + 1 / 12 := by
    rw [hf0_eq, integral_fin_nat_prod_volume_eq_prod f0, Fin.prod_univ_two]
    have ha0 : (∫ x : ℝ, f0 0 x) = (j 0 : ℝ) ^ 2 + 1 / 12 := by
      simpa [f0, qAverage_succ] using hq_sq (j 0)
    have ha1 : (∫ x : ℝ, f0 1 x) = 1 := by
      simpa [f0, qAverage_succ] using hq_one (j 1)
    rw [ha0, ha1, mul_one]
  have h2_eq : (∫ x : Fin 2 → ℝ,
      x 1 ^ 2 * multiQKernelScaled 1 1 (fun l ↦ x l - (j l : ℝ) * 1)) =
      (j 1 : ℝ) ^ 2 + 1 / 12 := by
    rw [hf1_eq, integral_fin_nat_prod_volume_eq_prod f1, Fin.prod_univ_two]
    have ha0 : (∫ x : ℝ, f1 0 x) = 1 := by
      simpa [f1, qAverage_succ] using hq_one (j 0)
    have ha1 : (∫ x : ℝ, f1 1 x) = (j 1 : ℝ) ^ 2 + 1 / 12 := by
      simpa [f1, qAverage_succ] using hq_sq (j 1)
    rw [ha0, ha1, one_mul]
  rw [h1_eq, h2_eq]
  ring

/-- **Discrepancy #3 counterexample** (Corollary 3.8, line 779): the printed RHS
`L_{\mathbf{p}}(f^q_{\mathbf{n},\mathbf{p}})` disagrees with
`L_{\mathbf{p}+\mathbf{q}}(f^q_{\mathbf{n},\mathbf{p}+\mathbf{q}})` already for `k = 2`,
`p = ![2, 2]`, `q = 1`, `h = 1`, `n = ![0, 0]` on `P(x, y) = x^2 + y^2` (`-1/2 ≠ -1/3`). -/
theorem exists_multiSpeleersLinear_paperLiteral_ne :
    ∃ (p : Fin 2 → ℕ) (q : ℕ) (h : ℝ) (n : Fin 2 → ℤ) (P : MvPolynomial (Fin 2) ℝ),
      0 < h ∧ (∀ l, P.degreeOf l ≤ p l) ∧
      multiSpeleersLinear (fun l ↦ p l + q)
          (fun j ↦ multiQAverage q (fun x ↦ MvPolynomial.eval x P) h (fun l ↦ n l + j l)) ≠
        multiSpeleersLinear p
          (fun j ↦ multiQAverage q (fun x ↦ MvPolynomial.eval x P) h (fun l ↦ n l + j l)) := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  have hP0 : P.degreeOf 0 ≤ 2 := by
    refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
    · simp
    · simp [MvPolynomial.degreeOf_X_pow_of_ne]
  have hP1 : P.degreeOf 1 ≤ 2 := by
    refine (MvPolynomial.degreeOf_add_le 1 _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.degreeOf_X_pow_of_ne]
    · simp
  have hP : ∀ l : Fin 2, P.degreeOf l ≤ ![2, 2] l := fun l ↦ by
    fin_cases l <;> [exact hP0; exact hP1]
  have heval_eq : ∀ x : Fin 2 → ℝ, MvPolynomial.eval x P = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    simp [P]
  have havg : ∀ j : Fin 2 → ℤ,
      multiQAverage 1 (fun x ↦ MvPolynomial.eval x P) 1 (fun l ↦ ![0, 0] l + j l) =
        ((j 0 : ℝ) ^ 2 + (j 1 : ℝ) ^ 2 + 1 / 6) := fun j ↦ by
    simp_rw [heval_eq]
    simpa using multiQAverage_one_sumSq (fun l ↦ ![0, 0] l + j l)
  have hlhs_val :
      multiSpeleersLinear (fun l ↦ ![2, 2] l + 1)
          (fun j ↦ multiQAverage 1 (fun x ↦ MvPolynomial.eval x P) 1 (fun l ↦ ![0, 0] l + j l)) =
        -(1 / 2 : ℝ) := by
    rw [multiSpeleersLinear_qAverage_eq ![2, 2] 1 zero_lt_one ![0, 0] hP]
    simp_rw [heval_eq]
    rw [multiSpeleersLinear_two_two_eq]
    norm_num
  have hrhs_val :
      multiSpeleersLinear ![2, 2]
          (fun j ↦ multiQAverage 1 (fun x ↦ MvPolynomial.eval x P) 1 (fun l ↦ ![0, 0] l + j l)) =
        -(1 / 3 : ℝ) := by
    simp_rw [havg]
    rw [multiSpeleersLinear_two_two_eq]
    norm_num
  refine ⟨![2, 2], 1, 1, ![0, 0], P, zero_lt_one, hP, ?_⟩
  rw [hlhs_val, hrhs_val]
  norm_num

/-! ### 3. Multivariate Operator Equivalence, 2D `(2, 2)` Example, and Reproduction -/

/-- Corollary (Section 3.3, line 792): for `P ∈ \Pi^{\mathbf{p}}` (`∀ l, P.degreeOf l ≤ p l`)
and `0 < h`, `Q^q_{\mathbf{p}}(P) = Q_{\mathbf{p}}(P)`. -/
theorem multiQQuasiInterp_eq_multiQuasiInterp {k : ℕ} (p : Fin k → ℕ) (q : ℕ)
    {h : ℝ} (hh : 0 < h) {P : MvPolynomial (Fin k) ℝ} (hP : ∀ l, P.degreeOf l ≤ p l)
    (x : Fin k → ℝ) :
    multiQQuasiInterp p q (fun y ↦ MvPolynomial.eval y P) h x =
      multiQuasiInterp p (fun y ↦ MvPolynomial.eval y P) h x := by
  rw [multiQQuasiInterp_apply, multiQuasiInterp_apply]
  refine tsum_congr fun n ↦ ?_
  rw [multiSpeleersLinear_qAverage_eq p q hh n hP]

/-- Exact polynomial reproduction for `multiQQuasiInterp` on `\Pi^{\mathbf{p}}`. -/
theorem multiQQuasiInterp_poly_eq {k : ℕ} (p : Fin k → ℕ) (q : ℕ) {h : ℝ} (hh : 0 < h)
    {P : MvPolynomial (Fin k) ℝ} (hP : ∀ l, P.degreeOf l ≤ p l) (x : Fin k → ℝ) :
    multiQQuasiInterp p q (fun y ↦ MvPolynomial.eval y P) h x = MvPolynomial.eval x P := by
  rw [multiQQuasiInterp_eq_multiQuasiInterp p q hh hP x]
  exact multiQuasiInterp_poly_eq p hh hP x

private lemma multiSpeleersLinear_three_three_eq (v : (Fin 2 → ℤ) → ℝ) :
    multiSpeleersLinear ![3, 3] v =
      (16 / 9 : ℝ) * v ![0, 0] -
        (2 / 9 : ℝ) * (v ![-1, 0] + v ![1, 0] + v ![0, -1] + v ![0, 1]) +
        (1 / 36 : ℝ) * (v ![-1, -1] + v ![1, 1] + v ![1, -1] + v ![-1, 1]) := by
  rw [multiSpeleersLinear_apply, multiSpeleersNodes_def, sum_piFinset_finSucc]
  have hN3 : BSpline.speleersNodes 3 = {-1, 0, 1} := by decide
  have h30 : (![3, 3] (0 : Fin 2)) = 3 := rfl
  have h3s : (![3, 3] (0 : Fin 1).succ) = 3 := rfl
  have hN3_tail : (Fintype.piFinset fun l : Fin 1 ↦ BSpline.speleersNodes (![3, 3] l.succ)) =
      {![-1], ![0], ![1]} := by
    ext y
    simp only [Fintype.mem_piFinset, Fin.forall_fin_one, h3s, hN3, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · left; ext i; fin_cases i; exact h
      · right; left; ext i; fin_cases i; exact h
      · right; right; ext i; fin_cases i; exact h
    · rintro (rfl | rfl | rfl) <;> simp
  simp only [h30, hN3, hN3_tail, sum_three_int, sum_three_fin1]
  have hc : ∀ a b : ℤ, Fin.cons a ![b] = ![a, b] := fun a b ↦ by
    ext i; fin_cases i <;> rfl
  simp only [multiSpeleersWeight_apply, Fin.prod_univ_two, hc, Matrix.cons_val_zero,
    Matrix.cons_val_one, BSpline.speleersWeight_neg, BSpline.speleersWeight_low_deg.2.2.2.1,
    BSpline.speleersWeight_low_deg.2.2.2.2]
  ring

/-- Section 3.3 Example (lines 799–810): explicit 2D `(p = (2, 2), q = 1)` 9-point stencil
coefficients `16/9, -2/9, 1/36` and `25/16, -5/32, 1/64` and their exact equality on biquadratic
polynomials `P` (`degreeOf 0 ≤ 2`, `degreeOf 1 ≤ 2`). -/
theorem example_multi_p2_q1 {h : ℝ} (hh : 0 < h) (n₁ n₂ : ℤ) {P : MvPolynomial (Fin 2) ℝ}
    (hP₀ : P.degreeOf 0 ≤ 2) (hP₁ : P.degreeOf 1 ≤ 2) :
    let fbar : ℤ → ℤ → ℝ := fun a b ↦ multiQAverage 1 (fun x ↦ MvPolynomial.eval x P) h ![a, b]
    let fval : ℤ → ℤ → ℝ := fun a b ↦ MvPolynomial.eval ![((a : ℝ) * h), ((b : ℝ) * h)] P
    let lhsExp : ℝ :=
      (16 / 9 : ℝ) * fbar n₁ n₂ -
        (2 / 9 : ℝ) * (fbar (n₁ - 1) n₂ + fbar (n₁ + 1) n₂ + fbar n₁ (n₂ - 1) + fbar n₁ (n₂ + 1)) +
        (1 / 36 : ℝ) * (fbar (n₁ - 1) (n₂ - 1) + fbar (n₁ + 1) (n₂ + 1) +
          fbar (n₁ + 1) (n₂ - 1) + fbar (n₁ - 1) (n₂ + 1))
    let rhsExp : ℝ :=
      (25 / 16 : ℝ) * fval n₁ n₂ -
        (5 / 32 : ℝ) * (fval (n₁ - 1) n₂ + fval (n₁ + 1) n₂ + fval n₁ (n₂ - 1) + fval n₁ (n₂ + 1)) +
        (1 / 64 : ℝ) * (fval (n₁ - 1) (n₂ - 1) + fval (n₁ + 1) (n₂ + 1) +
          fval (n₁ + 1) (n₂ - 1) + fval (n₁ - 1) (n₂ + 1))
    multiSpeleersLinear (fun l ↦ ![2, 2] l + 1)
        (fun j ↦ multiQAverage 1 (fun x ↦ MvPolynomial.eval x P) h (fun l ↦ ![n₁, n₂] l + j l)) =
      lhsExp ∧
    lhsExp = rhsExp ∧
    rhsExp =
      multiSpeleersLinear ![2, 2]
        (fun j ↦ MvPolynomial.eval (fun l ↦ ((![n₁, n₂] l + j l : ℤ) : ℝ) * h) P) := by
  intro fbar fval lhsExp rhsExp
  have hP : ∀ l : Fin 2, P.degreeOf l ≤ ![2, 2] l := fun l ↦ by
    fin_cases l <;> [exact hP₀; exact hP₁]
  have hlhs_eq :
      multiSpeleersLinear (fun l ↦ ![2, 2] l + 1)
          (fun j ↦ multiQAverage 1 (fun x ↦ MvPolynomial.eval x P) h
            (fun l ↦ ![n₁, n₂] l + j l)) = lhsExp := by
    rw [show (fun l : Fin 2 ↦ ![2, 2] l + 1) = ![3, 3] from by ext i; fin_cases i <;> rfl,
      multiSpeleersLinear_three_three_eq]
    have hs : ∀ a b : ℤ,
        (fun l : Fin 2 ↦ ![n₁, n₂] l + ![a, b] l) = ![n₁ + a, n₂ + b] := fun a b ↦ by
      ext i; fin_cases i <;> rfl
    simp only [hs, show n₁ + -1 = n₁ - 1 by omega, show n₁ + 0 = n₁ by omega,
      show n₂ + -1 = n₂ - 1 by omega, show n₂ + 0 = n₂ by omega]
    rfl
  have hrhs_eq :
      multiSpeleersLinear ![2, 2]
          (fun j ↦ MvPolynomial.eval (fun l ↦ ((![n₁, n₂] l + j l : ℤ) : ℝ) * h) P) = rhsExp := by
    rw [multiSpeleersLinear_two_two_eq]
    have hs : ∀ a b : ℤ,
        (fun l : Fin 2 ↦ ((![n₁, n₂] l + ![a, b] l : ℤ) : ℝ) * h) =
          ![((n₁ + a : ℤ) : ℝ) * h, ((n₂ + b : ℤ) : ℝ) * h] := fun a b ↦ by
      ext i; fin_cases i <;> rfl
    simp only [hs, show n₁ + -1 = n₁ - 1 by omega, show n₁ + 0 = n₁ by omega,
      show n₂ + -1 = n₂ - 1 by omega, show n₂ + 0 = n₂ by omega]
    rfl
  have heq := multiSpeleersLinear_qAverage_eq ![2, 2] 1 hh ![n₁, n₂] hP
  refine ⟨hlhs_eq, ?_, hrhs_eq.symm⟩
  linarith [hlhs_eq, hrhs_eq, heq]

/-! ### 4. Multivariate `O(h^{\min_l p_l + 1})` Error Bound and Asymptotics -/

private noncomputable def multiTaylorPoly {k : ℕ} (f : (Fin k → ℝ) → ℝ) (r : ℕ)
    (Ω : Set (Fin k → ℝ)) (x₀ : Fin k → ℝ) : MvPolynomial (Fin k) ℝ :=
  ∑ j ∈ Finset.range (r + 1), ((j.factorial : ℝ)⁻¹) •
    ∑ σ : Fin j → Fin k,
      MvPolynomial.C (iteratedFDerivWithin ℝ j f Ω x₀ (fun i ↦ Pi.single (σ i) 1)) *
        ∏ i : Fin j, (MvPolynomial.X (σ i) - MvPolynomial.C (x₀ (σ i)))

private lemma totalDegree_multiTaylorPoly_le {k : ℕ} (f : (Fin k → ℝ) → ℝ) (r : ℕ)
    (Ω : Set (Fin k → ℝ)) (x₀ : Fin k → ℝ) :
    (multiTaylorPoly f r Ω x₀).totalDegree ≤ r := by
  rw [multiTaylorPoly]
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hdeg1 : ∀ i : Fin j,
      (MvPolynomial.X (σ i) - MvPolynomial.C (x₀ (σ i)) :
        MvPolynomial (Fin k) ℝ).totalDegree ≤ 1 := fun i ↦ by
    rw [sub_eq_add_neg, ← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
  calc (∏ i : Fin j,
          (MvPolynomial.X (σ i) - MvPolynomial.C (x₀ (σ i)) :
            MvPolynomial (Fin k) ℝ)).totalDegree
      ≤ ∑ i : Fin j,
          (MvPolynomial.X (σ i) - MvPolynomial.C (x₀ (σ i)) :
            MvPolynomial (Fin k) ℝ).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin j, (1 : ℕ) := Finset.sum_le_sum fun i _ ↦ hdeg1 i
    _ = j := by simp
    _ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

private lemma degreeOf_multiTaylorPoly_le {k : ℕ} (f : (Fin k → ℝ) → ℝ) (r : ℕ)
    (Ω : Set (Fin k → ℝ)) (x₀ : Fin k → ℝ) (l : Fin k) :
    (multiTaylorPoly f r Ω x₀).degreeOf l ≤ r :=
  (MvPolynomial.degreeOf_le_totalDegree _ l).trans (totalDegree_multiTaylorPoly_le f r Ω x₀)

private lemma iteratedDerivWithin_affine_line_multi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {Ω : Set E} {x₀ v : E} {I : Set ℝ} {n : ℕ}
    (huI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω)
    (hmaps : Set.MapsTo (fun t : ℝ ↦ x₀ + t • v) I Ω) (hf : ContDiffOn ℝ n f Ω) :
    ∀ j ≤ n, ∀ t ∈ I,
      iteratedDerivWithin j (fun u ↦ f (x₀ + u • v)) I t =
        iteratedFDerivWithin ℝ j f Ω (x₀ + t • v) (fun _ ↦ v) := by
  intro j hj
  induction j with
  | zero => intro t _; simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply]
  | succ j ih =>
    intro t ht
    have hj_le : j ≤ n := by omega
    have hcongr : Set.EqOn (iteratedDerivWithin j (fun u ↦ f (x₀ + u • v)) I)
        (fun u ↦ iteratedFDerivWithin ℝ j f Ω (x₀ + u • v) (fun _ ↦ v)) I :=
      fun u hu ↦ ih hj_le u hu
    rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (ih hj_le t ht)]
    have hft : HasFTaylorSeriesUpToOn n f (ftaylorSeriesWithin ℝ f Ω) Ω :=
      hf.ftaylorSeriesWithin hΩ
    have hfderiv : HasFDerivWithinAt (fun y ↦ iteratedFDerivWithin ℝ j f Ω y)
        (iteratedFDerivWithin ℝ (j + 1) f Ω (x₀ + t • v)).curryLeft Ω (x₀ + t • v) :=
      hft.fderivWithin j (by exact_mod_cast (by omega : j < n)) _ (hmaps ht)
    have hline : HasDerivWithinAt (fun u : ℝ ↦ x₀ + u • v) v I t := by
      simpa using ((hasDerivWithinAt_id t I).smul_const v).const_add x₀
    have hcomp : HasDerivWithinAt (fun u ↦ iteratedFDerivWithin ℝ j f Ω (x₀ + u • v))
        ((iteratedFDerivWithin ℝ (j + 1) f Ω (x₀ + t • v)).curryLeft v) I t :=
      hfderiv.comp_hasDerivWithinAt t hline hmaps
    let ev : (E [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      { toFun := fun L ↦ L (fun _ ↦ v)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (LinearMap.mkContinuous
          ({ toFun := fun L : E [×j]→L[ℝ] ℝ ↦ L (fun _ ↦ v)
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } : (E [×j]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (‖v‖ ^ j) fun L ↦ by
            change ‖L fun _ ↦ v‖ ≤ ‖v‖ ^ j * ‖L‖
            simpa only [mul_comm (‖v‖ ^ j)] using
              L.le_opNorm_mul_pow_of_le
                ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun _ ↦ le_rfl)).continuous }
    have hev : HasDerivWithinAt (fun u ↦ iteratedFDerivWithin ℝ j f Ω (x₀ + u • v) (fun _ ↦ v))
        (iteratedFDerivWithin ℝ (j + 1) f Ω (x₀ + t • v) (fun _ ↦ v)) I t := by
      have hev_eq : (ev ((iteratedFDerivWithin ℝ (j + 1) f Ω (x₀ + t • v)).curryLeft v)) =
          iteratedFDerivWithin ℝ (j + 1) f Ω (x₀ + t • v) (fun _ ↦ v) := by
        change iteratedFDerivWithin ℝ (j + 1) f Ω (x₀ + t • v) (Fin.cons v (fun _ ↦ v)) = _
        congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [← hev_eq]
      exact ev.hasFDerivAt.comp_hasDerivWithinAt t hcomp
    exact hev.derivWithin (huI t ht)

private lemma eval_multiTaylorPoly_eq_taylorWithinEval {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {r : ℕ} {Ω : Set (Fin k → ℝ)} (hΩ : UniqueDiffOn ℝ Ω) (hconv : Convex ℝ Ω)
    (hf : ContDiffOn ℝ (r + 1) f Ω) {x₀ y : Fin k → ℝ} (hx₀ : x₀ ∈ Ω) (hy : y ∈ Ω) :
    MvPolynomial.eval y (multiTaylorPoly f r Ω x₀) =
      taylorWithinEval (fun u ↦ f (x₀ + u • (y - x₀))) r (Set.Icc 0 1) 0 1 := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ x₀ + t • (y - x₀)) (Set.Icc 0 1) Ω := by
    intro t ht
    dsimp only
    rw [show x₀ + t • (y - x₀) = (1 - t) • x₀ + t • y by
      ext l; simp; ring]
    exact hconv hx₀ hy (by linarith [ht.2]) ht.1 (by ring)
  have hder := iteratedDerivWithin_affine_line_multi (uniqueDiffOn_Icc zero_lt_one) hΩ hmaps hf
  rw [multiTaylorPoly, map_sum, taylor_within_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ r)
  rw [MvPolynomial.smul_eval, map_sum]
  simp only [smul_eq_mul, sub_zero, one_pow, mul_one]
  congr 1
  rw [hder j hjr 0 ⟨le_rfl, zero_le_one⟩, zero_smul, add_zero]
  have hdecomp : y - x₀ = ∑ l : Fin k, (y l - x₀ l) • Pi.single l (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  let L := (iteratedFDerivWithin ℝ j f Ω x₀).toMultilinearMap
  have hL : iteratedFDerivWithin ℝ j f Ω x₀ (fun _ ↦ y - x₀) =
      L (fun _ ↦ ∑ l : Fin k, (y l - x₀ l) • Pi.single l (1 : ℝ)) := by
    dsimp [L]; rw [← hdecomp]
  rw [hL, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [show (fun i : Fin j ↦ (y (σ i) - x₀ (σ i)) • Pi.single (σ i) (1 : ℝ)) =
      fun i ↦ (y (σ i) - x₀ (σ i)) • (fun i' ↦ Pi.single (σ i') (1 : ℝ)) i from rfl,
    L.map_smul_univ, smul_eq_mul, mul_comm]
  rfl

private lemma multiTaylorPoly_remainder_bound {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {r : ℕ} {Ω : Set (Fin k → ℝ)} (hΩ : UniqueDiffOn ℝ Ω) (hconv : Convex ℝ Ω)
    (hf : ContDiffOn ℝ (r + 1) f Ω) {x₀ y : Fin k → ℝ} (hx₀ : x₀ ∈ Ω) (hy : y ∈ Ω)
    {M_f δ : ℝ} (hMf : 0 ≤ M_f) (hδ : 0 ≤ δ)
    (hbd : ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ (r + 1) f Ω z‖ ≤ M_f)
    (hdist : ∀ l : Fin k, |y l - x₀ l| ≤ δ) :
    |f y - MvPolynomial.eval y (multiTaylorPoly f r Ω x₀)| ≤
      (M_f * δ ^ (r + 1) / (r.factorial : ℝ)) := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ x₀ + t • (y - x₀)) (Set.Icc 0 1) Ω := by
    intro t ht
    dsimp only
    rw [show x₀ + t • (y - x₀) = (1 - t) • x₀ + t • y by ext l; simp; ring]
    exact hconv hx₀ hy (by linarith [ht.2]) ht.1 (by ring)
  let g : ℝ → ℝ := fun t ↦ f (x₀ + t • (y - x₀))
  have hg_cd : ContDiffOn ℝ (r + 1) g (Set.Icc 0 1) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn hmaps
  have hnorm_v : ‖y - x₀‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ]
    intro l
    simpa [Real.norm_eq_abs] using hdist l
  have hder_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (r + 1) g (Set.Icc 0 1) t‖ ≤ M_f * δ ^ (r + 1) := by
    intro t ht
    rw [iteratedDerivWithin_affine_line_multi (uniqueDiffOn_Icc zero_lt_one) hΩ hmaps hf
      (r + 1) le_rfl t ht]
    calc ‖iteratedFDerivWithin ℝ (r + 1) f Ω (x₀ + t • (y - x₀)) (fun _ ↦ y - x₀)‖
        ≤ ‖iteratedFDerivWithin ℝ (r + 1) f Ω (x₀ + t • (y - x₀))‖ * ‖y - x₀‖ ^ (r + 1) :=
          (iteratedFDerivWithin ℝ (r + 1) f Ω _).le_opNorm_mul_pow_of_le
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl)
      _ ≤ M_f * δ ^ (r + 1) :=
          mul_le_mul (hbd _ (hmaps ht)) (pow_le_pow_left₀ (norm_nonneg _) hnorm_v _)
            (pow_nonneg (norm_nonneg _) _) hMf
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hg_uIcc : ContDiffOn ℝ (r + 1) g (Set.uIcc 0 1) := by rwa [huIcc]
  have hg'_uIcc : DifferentiableOn ℝ (iteratedDerivWithin r g (Set.uIcc 0 1)) (Set.uIoo 0 1) :=
    (hg_uIcc.differentiableOn_iteratedDerivWithin (by norm_cast; exact Nat.lt_succ_self r)
      (uniqueDiffOn_uIcc (zero_ne_one : (0 : ℝ) ≠ 1))).mono Set.Ioo_subset_Icc_self
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange (zero_ne_one : (0 : ℝ) ≠ 1)
    hg_uIcc.of_succ hg'_uIcc
  rw [huIcc] at hrem
  have hx'_mem : x' ∈ Set.Icc (0 : ℝ) 1 := by rw [← huIcc]; exact Set.Ioo_subset_Icc_self hx'
  have hg1 : g 1 = f y := congrArg f (by
    ext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring)
  rw [eval_multiTaylorPoly_eq_taylorWithinEval hΩ hconv hf hx₀ hy, ← hg1]
  change |g 1 - taylorWithinEval g r (Set.Icc 0 1) 0 1| ≤ _
  rw [hrem]
  simp only [sub_zero, one_pow, mul_one, abs_div, Nat.abs_cast]
  have h1 : |iteratedDerivWithin (r + 1) g (Set.Icc 0 1) x'| ≤ M_f * δ ^ (r + 1) := by
    simpa only [Real.norm_eq_abs] using hder_bd x' hx'_mem
  have hfac : (r.factorial : ℝ) ≤ ((r + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ r)
  calc |iteratedDerivWithin (r + 1) g (Set.Icc 0 1) x'| / ((r + 1).factorial : ℝ)
      ≤ (M_f * δ ^ (r + 1)) / ((r + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ ≤ (M_f * δ ^ (r + 1)) / (r.factorial : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg hMf (pow_nonneg hδ _))
          (Nat.cast_pos.mpr (Nat.factorial_pos r)) hfac

private lemma abs_sub_div_le_of_mem_active {p : ℕ} {y : ℝ} {n : ℤ}
    (hn : n ∈ BSpline.activeCardinalIndices p y) :
    |(n : ℝ) - y| ≤ ((p : ℝ) + 1) / 2 := by
  rw [BSpline.activeCardinalIndices_def, Finset.mem_Icc] at hn
  have h1 := Int.floor_le (y + ((p : ℝ) + 1) / 2)
  have h2 := Int.lt_floor_add_one (y + ((p : ℝ) + 1) / 2)
  have hn1 : (⌊y + ((p : ℝ) + 1) / 2⌋ : ℝ) - (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hn2 : (n : ℝ) ≤ (⌊y + ((p : ℝ) + 1) / 2⌋ : ℝ) := by exact_mod_cast hn.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integrable_mul_multiQKernelScaled {k r : ℕ} {h : ℝ} (hh : 0 < h)
    {c : Fin k → ℤ} {a b : Fin k → ℝ} (_hab : ∀ l, a l ≤ b l)
    {g : (Fin k → ℝ) → ℝ} (hg : ContinuousOn g (Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)))
    (hsupp : ∀ y : Fin k → ℝ,
      multiQKernelScaled (r + 1) h (fun l ↦ y l - (c l : ℝ) * h) ≠ 0 →
        y ∈ Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)) :
    Integrable (fun y : Fin k → ℝ ↦
      g y * multiQKernelScaled (r + 1) h (fun l ↦ y l - (c l : ℝ) * h)) := by
  let S : Set (Fin k → ℝ) := Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hind : S.indicator
      (fun y : Fin k → ℝ ↦ g y * multiQKernelScaled (r + 1) h (fun l ↦ y l - (c l : ℝ) * h)) =
      fun y ↦ g y * multiQKernelScaled (r + 1) h (fun l ↦ y l - (c l : ℝ) * h) := by
    ext y; by_cases hy : y ∈ S
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy]; by_contra hne
      exact hy (hsupp y (right_ne_zero_of_mul (Ne.symm hne)))
  rw [← hind, integrable_indicator_iff hS_meas]
  obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hg
  have hae : AEStronglyMeasurable
      (fun y : Fin k → ℝ ↦ g y * multiQKernelScaled (r + 1) h (fun l ↦ y l - (c l : ℝ) * h))
      (volume.restrict S) :=
    (hg.aestronglyMeasurable hS_meas).mul (Measurable.aestronglyMeasurable (by
      simp_rw [multiQKernelScaled_eq_prod, qKernelScaled_apply, qKernel_succ]
      exact Finset.measurable_prod Finset.univ fun l _ ↦
        measurable_const.mul ((BSpline.measurable_cardinalBasis r).comp
          (((continuous_apply l : Continuous fun y : Fin k → ℝ ↦ y l).measurable.sub_const
            ((c l : ℝ) * h : ℝ)).div_const (h : ℝ)))))
  refine IntegrableOn.of_bound hS_comp.measure_lt_top hae (M * (h⁻¹) ^ k) ?_
  filter_upwards [ae_restrict_mem hS_meas] with y hy
  have hMy : |g y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
  have hker_le : multiQKernelScaled (r + 1) h (fun l ↦ y l - (c l : ℝ) * h) ≤ (h⁻¹) ^ k := by
    rw [multiQKernelScaled_eq_prod]
    calc ∏ l : Fin k, qKernelScaled (r + 1) h (y l - (c l : ℝ) * h)
        ≤ ∏ _l : Fin k, h⁻¹ := Finset.prod_le_prod₀
          (fun l _ ↦ qKernelScaled_nonneg (r + 1) hh _)
          (fun l _ ↦ by
            rw [qKernelScaled_apply, qKernel_succ]
            exact mul_le_of_le_one_right (inv_nonneg.mpr hh.le) (BSpline.cardinalBasis_le_one r _))
      _ = (h⁻¹) ^ k := by simp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multiQKernelScaled_nonneg (r + 1) hh _)]
  exact mul_le_mul hMy hker_le (multiQKernelScaled_nonneg (r + 1) hh _) ((abs_nonneg _).trans hMy)

private lemma continuous_mvPolynomial_eval {k : ℕ} (P : MvPolynomial (Fin k) ℝ) :
    Continuous fun x : Fin k → ℝ ↦ MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; fun_prop
  | mul_X p l hp => simp only [map_mul, MvPolynomial.eval_X]; fun_prop

/-- **Pointwise multivariate error estimate**: on `Ω = [-A, A]^k` (`0 < k`, `0 ≤ A`, `0 < δ`,
`R_max * h ≤ δ`), for `f ∈ C^{r+1}(tildeΩ)` with `r = min_l p_l`, `multiQQuasiInterp p q f h`
satisfies the explicit `O(h^{r+1})` bound. -/
theorem multiQQuasiInterp_error_bound {k : ℕ} (hk : 0 < k) (p : Fin k → ℕ) (q : ℕ)
    {A δ h : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hh : 0 < h) (f : (Fin k → ℝ) → ℝ) :
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let r : ℕ := Finset.univ.inf' hne p
    let R_max : ℝ := Finset.univ.sup' hne
      (fun l ↦ (q : ℝ) / 2 + ((p l : ℝ) + 1) / 2 + (((p l + q) / 2 : ℕ) : ℝ))
    let Ω : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-A) A
    let tildeΩ : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-(A + δ)) (A + δ)
    let M_f : ℝ := sSup ((fun z ↦ ‖iteratedFDerivWithin ℝ (r + 1) f tildeΩ z‖) '' tildeΩ)
    R_max * h ≤ δ → ContDiffOn ℝ (r + 1) f tildeΩ →
      ∀ x ∈ Ω, |f x - multiQQuasiInterp p q f h x| ≤
        (∏ l : Fin k, speleersNorm (p l + q)) *
          (M_f * R_max ^ (r + 1) / (r.factorial : ℝ)) * h ^ (r + 1) := by
  intro hne r R_max Ω tildeΩ M_f hRh hf x₀ hx₀
  have hR_pos : 0 < R_max := by
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun l ↦ (q : ℝ) / 2 + ((p l : ℝ) + 1) / 2 +
      (((p l + q) / 2 : ℕ) : ℝ)) (Finset.mem_univ ⟨0, hk⟩))
    positivity
  have htilde_lt : -(A + δ) < A + δ := by linarith
  have hΩ_tilde : UniqueDiffOn ℝ tildeΩ := UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc htilde_lt
  have hconv_tilde : Convex ℝ tildeΩ := convex_pi fun _ _ ↦ convex_Icc _ _
  have htilde_comp : IsCompact tildeΩ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbdd : BddAbove ((fun z ↦ ‖iteratedFDerivWithin ℝ (r + 1) f tildeΩ z‖) '' tildeΩ) :=
    htilde_comp.bddAbove_image (hf.continuousOn_iteratedFDerivWithin le_rfl hΩ_tilde).norm
  have hx₀_tilde : x₀ ∈ tildeΩ := fun l _ ↦
    ⟨by linarith [(hx₀ l (Set.mem_univ l)).1], by linarith [(hx₀ l (Set.mem_univ l)).2]⟩
  have hMf0 : 0 ≤ M_f :=
    le_csSup_of_le hbdd ⟨x₀, hx₀_tilde, rfl⟩ (norm_nonneg _)
  have hMf_bd : ∀ z ∈ tildeΩ, ‖iteratedFDerivWithin ℝ (r + 1) f tildeΩ z‖ ≤ M_f := fun z hz ↦
    le_csSup hbdd ⟨z, hz, rfl⟩
  let P : MvPolynomial (Fin k) ℝ := multiTaylorPoly f r tildeΩ x₀
  have hP_deg : ∀ l : Fin k, P.degreeOf l ≤ p l := fun l ↦
    (degreeOf_multiTaylorPoly_le f r tildeΩ x₀ l).trans (Finset.inf'_le p (Finset.mem_univ l))
  have hPx₀ : MvPolynomial.eval x₀ P = f x₀ := by
    dsimp [P, multiTaylorPoly]
    rw [map_sum, Finset.sum_eq_single 0]
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_sum, map_mul,
        MvPolynomial.eval_C, map_prod, iteratedFDerivWithin_zero_apply]
      rw [Fintype.sum_unique, Fin.prod_univ_zero, mul_one]
    · intro j _ hj0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      rw [MvPolynomial.smul_eval, map_sum]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
      rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (by simp)]
      exact mul_zero _
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h0
  let C_rem : ℝ := M_f * R_max ^ (r + 1) / (r.factorial : ℝ)
  have hC_nn : 0 ≤ C_rem := by dsimp [C_rem]; positivity
  have hR_bd : ∀ y ∈ tildeΩ, (∀ l : Fin k, |y l - x₀ l| ≤ R_max * h) →
      |f y - MvPolynomial.eval y P| ≤ C_rem * h ^ (r + 1) := by
    intro y hy hdist
    have h1 := multiTaylorPoly_remainder_bound hΩ_tilde hconv_tilde hf hx₀_tilde hy hMf0
      (mul_nonneg hR_pos.le hh.le) hMf_bd hdist
    refine h1.trans_eq ?_
    dsimp [C_rem]; rw [mul_pow]; ring
  have havg_diff : ∀ n ∈ activeMultiIndices p x₀ h,
      ∀ j ∈ multiSpeleersNodes (fun l ↦ p l + q),
        |multiQAverage q f h (fun l ↦ n l + j l) -
          multiQAverage q (fun y ↦ MvPolynomial.eval y P) h (fun l ↦ n l + j l)| ≤
          C_rem * h ^ (r + 1) := by
    intro n hn j hj
    rw [activeMultiIndices, Fintype.mem_piFinset] at hn
    rw [mem_multiSpeleersNodes] at hj
    have hRl : ∀ l : Fin k,
        (q : ℝ) / 2 + ((p l : ℝ) + 1) / 2 + (((p l + q) / 2 : ℕ) : ℝ) ≤ R_max := fun l ↦
      Finset.le_sup' (fun i ↦ (q : ℝ) / 2 + ((p i : ℝ) + 1) / 2 + (((p i + q) / 2 : ℕ) : ℝ))
        (Finset.mem_univ l)
    have hnj_le : ∀ l : Fin k,
        |(n l : ℝ) + (j l : ℝ) - x₀ l / h| ≤
          ((p l : ℝ) + 1) / 2 + (((p l + q) / 2 : ℕ) : ℝ) := fun l ↦ by
      have hn_l := abs_sub_div_le_of_mem_active (hn l)
      have hj_l : |(j l : ℝ)| ≤ (((p l + q) / 2 : ℕ) : ℝ) := by
        have hmem := (BSpline.mem_speleersNodes (p l + q) (j l)).mp (hj l)
        exact abs_le.mpr
          ⟨by simpa only [Int.cast_neg, Int.cast_natCast] using Int.cast_le (R := ℝ).mpr hmem.1,
           by simpa only [Int.cast_natCast] using Int.cast_le (R := ℝ).mpr hmem.2⟩
      calc |(n l : ℝ) + (j l : ℝ) - x₀ l / h|
          = |((n l : ℝ) - x₀ l / h) + (j l : ℝ)| := by ring_nf
        _ ≤ |(n l : ℝ) - x₀ l / h| + |(j l : ℝ)| := abs_add_le _ _
        _ ≤ ((p l : ℝ) + 1) / 2 + (((p l + q) / 2 : ℕ) : ℝ) := add_le_add hn_l hj_l
    cases q with
    | zero =>
      simp only [multiQAverage_zero, Nat.cast_zero, zero_div, zero_add, add_zero] at *
      let y : Fin k → ℝ := fun l ↦ ((n l + j l : ℤ) : ℝ) * h
      have hdist : ∀ l : Fin k, |y l - x₀ l| ≤ R_max * h := fun l ↦ by
        have h1 : |y l - x₀ l| = |(n l : ℝ) + (j l : ℝ) - x₀ l / h| * h := by
          rw [show y l - x₀ l = ((n l : ℝ) + (j l : ℝ) - x₀ l / h) * h by
            dsimp [y]; push_cast; field_simp [hh.ne'], abs_mul, abs_of_pos hh]
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ hh.le
        exact (hnj_le l).trans (by linarith [hRl l])
      have hy_mem : y ∈ tildeΩ := fun l _ ↦ by
        have hxl := hx₀ l (Set.mem_univ l)
        have hdl := abs_le.mp ((hdist l).trans hRh)
        exact ⟨by linarith [hxl.1, hdl.1], by linarith [hxl.2, hdl.2]⟩
      exact hR_bd y hy_mem hdist
    | succ r' =>
      have hk_loc : ∀ y : Fin k → ℝ,
          multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l + j l : ℤ) : ℝ) * h) ≠ 0 →
            (∀ l : Fin k, |y l - x₀ l| ≤ R_max * h) ∧ y ∈ tildeΩ := by
        intro y hy
        rw [multiQKernelScaled_eq_prod] at hy
        have hker : ∀ l : Fin k,
            qKernelScaled (r' + 1) h (y l - ((n l + j l : ℤ) : ℝ) * h) ≠ 0 := by
          intro l hl
          exact hy (Finset.prod_eq_zero (Finset.mem_univ l) hl)
        have hdist : ∀ l : Fin k, |y l - x₀ l| ≤ R_max * h := by
          intro l
          have hb := qKernelScaled_support_subset (r' + 1) hh (hker l)
          rw [Set.mem_Icc] at hb
          have hz_le : |y l / h - ((n l : ℝ) + (j l : ℝ))| ≤ ((r' + 1 : ℕ) : ℝ) / 2 := by
            have heq : y l / h - ((n l : ℝ) + (j l : ℝ)) =
                (y l - ((n l + j l : ℤ) : ℝ) * h) / h := by
              push_cast; field_simp [hh.ne']
            rw [heq]
            exact abs_le.mpr ⟨(le_div_iff₀ hh).mpr (by linarith [hb.1]),
              (div_le_iff₀ hh).mpr (by linarith [hb.2])⟩
          have hfrac : |y l / h - x₀ l / h| ≤ R_max := by
            calc |y l / h - x₀ l / h|
                = |(y l / h - ((n l : ℝ) + (j l : ℝ))) +
                    (((n l : ℝ) + (j l : ℝ)) - x₀ l / h)| := by ring_nf
              _ ≤ |y l / h - ((n l : ℝ) + (j l : ℝ))| +
                    |((n l : ℝ) + (j l : ℝ)) - x₀ l / h| := abs_add_le _ _
              _ ≤ ((r' + 1 : ℕ) : ℝ) / 2 +
                    (((p l : ℝ) + 1) / 2 + (((p l + (r' + 1)) / 2 : ℕ) : ℝ)) :=
                  add_le_add hz_le (hnj_le l)
              _ ≤ R_max := by linarith [hRl l]
          rw [show y l - x₀ l = (y l / h - x₀ l / h) * h by field_simp [hh.ne'],
            abs_mul, abs_of_pos hh]
          exact mul_le_mul_of_nonneg_right hfrac hh.le
        refine ⟨hdist, fun l _ ↦ ?_⟩
        have hxl := hx₀ l (Set.mem_univ l)
        have hdl := abs_le.mp ((hdist l).trans hRh)
        exact ⟨by linarith [hxl.1, hdl.1], by linarith [hxl.2, hdl.2]⟩
      have hsupp_t : ∀ y : Fin k → ℝ,
          multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l + j l : ℤ) : ℝ) * h) ≠ 0 →
            y ∈ tildeΩ := fun y hy ↦ (hk_loc y hy).2
      have hf_int := integrable_mul_multiQKernelScaled hh (fun _ ↦ htilde_lt.le)
        hf.continuousOn hsupp_t
      have hP_int := integrable_mul_multiQKernelScaled hh (fun _ ↦ htilde_lt.le)
        (continuous_mvPolynomial_eval P).continuousOn hsupp_t
      have h1_int : Integrable
          (fun y : Fin k → ℝ ↦
            multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l + j l : ℤ) : ℝ) * h)) := by
        simpa only [one_mul] using integrable_mul_multiQKernelScaled hh (fun _ ↦ htilde_lt.le)
          (continuousOn_const (c := (1 : ℝ))) hsupp_t
      rw [multiQAverage_succ, multiQAverage_succ]
      simp only [Int.cast_add] at hf_int hP_int h1_int hk_loc ⊢
      rw [← integral_sub hf_int hP_int,
        show (fun y : Fin k → ℝ ↦
            f y * multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h) -
            MvPolynomial.eval y P *
              multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h)) =
          fun y ↦ (f y - MvPolynomial.eval y P) *
            multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h) from
          funext fun y ↦ by ring]
      have hnorm_le : ∀ y : Fin k → ℝ,
          ‖(f y - MvPolynomial.eval y P) *
              multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h)‖ ≤
            (C_rem * h ^ (r + 1)) *
              multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h) := by
        intro y
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (multiQKernelScaled_nonneg (r' + 1) hh _)]
        by_cases hker0 :
            multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h) = 0
        · rw [hker0, mul_zero, mul_zero]
        · obtain ⟨hdist, hy_tilde⟩ := hk_loc y (by simpa [Int.cast_add] using hker0)
          exact mul_le_mul_of_nonneg_right (hR_bd y hy_tilde hdist)
            (multiQKernelScaled_nonneg (r' + 1) hh _)
      have hdiff_int : Integrable (fun y : Fin k → ℝ ↦ (f y - MvPolynomial.eval y P) *
          multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h)) :=
        (hf_int.sub hP_int).congr (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
      have hker_one :
          ∫ y : Fin k → ℝ,
            multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h) = 1 := by
        simp_rw [multiQKernelScaled_eq_prod]
        rw [integral_fin_nat_prod_volume_eq_prod
          (fun l t ↦ qKernelScaled (r' + 1) h (t - ((n l : ℝ) + (j l : ℝ)) * h))]
        refine Finset.prod_eq_one fun l _ ↦ ?_
        rw [integral_sub_right_eq_self (qKernelScaled (r' + 1) h),
          integral_qKernelScaled_eq_one (Nat.succ_pos r') hh]
      calc |∫ y : Fin k → ℝ, (f y - MvPolynomial.eval y P) *
              multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h)|
          = ‖∫ y : Fin k → ℝ, (f y - MvPolynomial.eval y P) *
              multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ y : Fin k → ℝ, ‖(f y - MvPolynomial.eval y P) *
              multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : Fin k → ℝ, (C_rem * h ^ (r + 1)) *
              multiQKernelScaled (r' + 1) h (fun l ↦ y l - ((n l : ℝ) + (j l : ℝ)) * h) :=
            integral_mono hdiff_int.norm (h1_int.const_mul _) hnorm_le
        _ = C_rem * h ^ (r + 1) := by rw [integral_const_mul, hker_one, mul_one]
  have hnorm_eq :
      ∑ j ∈ multiSpeleersNodes (fun l ↦ p l + q), |multiSpeleersWeight (fun l ↦ p l + q) j| =
        ∏ l : Fin k, speleersNorm (p l + q) := by
    simp_rw [multiSpeleersNodes_def, multiSpeleersWeight_apply, Finset.abs_prod, speleersNorm_def]
    exact sum_piFinset_const_prod (fun l ↦ BSpline.speleersNodes (p l + q))
      (fun l j ↦ |BSpline.speleersWeight (p l + q) j|)
  have hlin_diff : ∀ n ∈ activeMultiIndices p x₀ h,
      |multiSpeleersLinear (fun l ↦ p l + q) (fun j ↦ multiQAverage q f h (fun l ↦ n l + j l)) -
        multiSpeleersLinear (fun l ↦ p l + q)
          (fun j ↦ multiQAverage q (fun y ↦ MvPolynomial.eval y P) h (fun l ↦ n l + j l))| ≤
        (∏ l : Fin k, speleersNorm (p l + q)) * (C_rem * h ^ (r + 1)) := by
    intro n hn
    rw [multiSpeleersLinear_apply, multiSpeleersLinear_apply, ← Finset.sum_sub_distrib,
      ← hnorm_eq, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (havg_diff n hn j hj) (abs_nonneg _)
  rw [abs_sub_comm, ← hPx₀, ← multiQQuasiInterp_poly_eq p q hh hP_deg x₀,
    multiQQuasiInterp_eq_sum_active, multiQQuasiInterp_eq_sum_active, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ activeMultiIndices p x₀ h,
        |multiSpeleersLinear (fun l ↦ p l + q)
            (fun j ↦ multiQAverage q f h (fun l ↦ n l + j l)) *
            multiCardinalBasis p (fun l ↦ x₀ l / h - (n l : ℝ)) -
          multiSpeleersLinear (fun l ↦ p l + q)
            (fun j ↦ multiQAverage q (fun y ↦ MvPolynomial.eval y P) h (fun l ↦ n l + j l)) *
            multiCardinalBasis p (fun l ↦ x₀ l / h - (n l : ℝ))|
      ≤ ∑ n ∈ activeMultiIndices p x₀ h,
          ((∏ l : Fin k, speleersNorm (p l + q)) * (C_rem * h ^ (r + 1))) *
            multiCardinalBasis p (fun l ↦ x₀ l / h - (n l : ℝ)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hbasis_nn : 0 ≤ multiCardinalBasis p (fun l ↦ x₀ l / h - (n l : ℝ)) := by
          rw [multiCardinalBasis_apply]
          exact Finset.prod_nonneg fun l _ ↦ BSpline.cardinalBasis_nonneg (p l) _
        rw [← sub_mul, abs_mul, abs_of_nonneg hbasis_nn]
        exact mul_le_mul_of_nonneg_right (hlin_diff n hn) hbasis_nn
    _ = (∏ l : Fin k, speleersNorm (p l + q)) * (C_rem * h ^ (r + 1)) := by
        rw [← Finset.mul_sum, activeMultiIndices, sum_multiCardinalBasis_active_eq_one, mul_one]
    _ = (∏ l : Fin k, speleersNorm (p l + q)) * C_rem * h ^ (r + 1) := by ring

/-- **Final Corollary (Section 3.3, line 812)**: `multiQQuasiInterp p q f h` achieves
`O(h^{\min_l p_l + 1})` approximation order on compact boxes `[-A, A]^k` as `h → 0⁺`. -/
theorem multiQQuasiInterp_isBigO {k : ℕ} (hk : 0 < k) (p : Fin k → ℕ) (q : ℕ)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) {f : (Fin k → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p + 1) f
      (Set.pi Set.univ fun _ ↦ Set.Icc (-(A + δ)) (A + δ))) :
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let r : ℕ := Finset.univ.inf' hne p
    let Ω : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-A) A
    (fun h : ℝ ↦ sSup ((fun x ↦ |f x - multiQQuasiInterp p q f h x|) '' Ω))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ (r + 1)) := by
  intro hne r Ω
  let R_max : ℝ := Finset.univ.sup' hne
    (fun l ↦ (q : ℝ) / 2 + ((p l : ℝ) + 1) / 2 + (((p l + q) / 2 : ℕ) : ℝ))
  have hR_pos : 0 < R_max := by
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun l ↦ (q : ℝ) / 2 + ((p l : ℝ) + 1) / 2 +
      (((p l + q) / 2 : ℕ) : ℝ)) (Finset.mem_univ ⟨0, hk⟩))
    positivity
  let tildeΩ : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-(A + δ)) (A + δ)
  let M_f : ℝ := sSup ((fun z ↦ ‖iteratedFDerivWithin ℝ (r + 1) f tildeΩ z‖) '' tildeΩ)
  let K₀ : ℝ := (∏ l : Fin k, speleersNorm (p l + q)) *
    (M_f * R_max ^ (r + 1) / (r.factorial : ℝ))
  refine Asymptotics.IsBigO.of_bound K₀ ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hδ hR_pos)),
    self_mem_nhdsWithin] with h hh_lt hh_pos
  change h < δ / R_max at hh_lt
  change 0 < h at hh_pos
  have hRh : R_max * h ≤ δ := by
    have := mul_le_mul_of_nonneg_left hh_lt.le hR_pos.le
    rwa [mul_div_cancel₀ _ hR_pos.ne'] at this
  have hpt : ∀ x ∈ Ω, |f x - multiQQuasiInterp p q f h x| ≤ K₀ * h ^ (r + 1) :=
    multiQQuasiInterp_error_bound hk p q hA hδ hh_pos f hRh hf
  have h0_mem : (0 : Fin k → ℝ) ∈ Ω := fun _ _ ↦ ⟨by simp [hA], by simp [hA]⟩
  have hsup_le : sSup ((fun x ↦ |f x - multiQQuasiInterp p q f h x|) '' Ω) ≤
      K₀ * h ^ (r + 1) :=
    csSup_le ⟨|f 0 - multiQQuasiInterp p q f h 0|, 0, h0_mem, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx)
  have hsup_nn : 0 ≤ sSup ((fun x ↦ |f x - multiQQuasiInterp p q f h x|) '' Ω) :=
    le_csSup_of_le ⟨K₀ * h ^ (r + 1), by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx⟩
      ⟨0, h0_mem, rfl⟩ (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hh_pos.le _)]
  exact hsup_le

/-- Classical point-value multivariate Speleers quasi-interpolation (`Q_{\mathbf{p}}`)
reproduces `\Pi^{\mathbf{p}}` and achieves `O(h^{\min_l p_l + 1})` approximation order. -/
theorem multiQuasiInterp_poly_and_error {k : ℕ} (hk : 0 < k) (p : Fin k → ℕ) :
    (∀ {P : MvPolynomial (Fin k) ℝ}, (∀ l, P.degreeOf l ≤ p l) →
      ∀ {h : ℝ}, 0 < h → ∀ x : Fin k → ℝ,
        multiQuasiInterp p (fun y ↦ MvPolynomial.eval y P) h x = MvPolynomial.eval x P) ∧
    (∀ {A δ : ℝ}, 0 ≤ A → 0 < δ → ∀ {f : (Fin k → ℝ) → ℝ},
      ContDiffOn ℝ (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p + 1) f
        (Set.pi Set.univ fun _ ↦ Set.Icc (-(A + δ)) (A + δ)) →
      (fun h : ℝ ↦ sSup ((fun x ↦ |f x - multiQuasiInterp p f h x|) ''
        (Set.pi Set.univ fun _ ↦ Set.Icc (-A) A)))
        =O[𝓝[>] (0 : ℝ)]
          (fun h : ℝ ↦ h ^ (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p + 1))) := by
  refine ⟨fun {_} hP {_} hh x ↦ multiQuasiInterp_poly_eq p hh hP x, ?_⟩
  intro A δ hA hδ f hf
  simpa only [multiQQuasiInterp_zero] using multiQQuasiInterp_isBigO hk p 0 hA hδ hf

/-- Non-vacuity witness for `multiQQuasiInterp_error_bound`: for `k = 2`, `p = ![1, 1]`, `q = 1`,
`A = 0`, `δ = 3`, `h = 1`, and `f(x, y) = x^2 + y^2`, all hypotheses hold jointly with
`|f ![0, 0] - multiQQuasiInterp ![1, 1] 1 f 1 ![0, 0]| = 1 / 3 > 0` inside the bound. -/
theorem exists_multiQQuasiInterp_nonvacuous :
    let k : ℕ := 2
    let hk : 0 < k := by decide
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let p : Fin k → ℕ := ![1, 1]
    let r : ℕ := Finset.univ.inf' hne p
    let R_max : ℝ := Finset.univ.sup' hne
      (fun l ↦ (1 : ℝ) / 2 + ((p l : ℝ) + 1) / 2 + (((p l + 1) / 2 : ℕ) : ℝ))
    let tildeΩ : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-(0 + 3 : ℝ)) (0 + 3)
    let M_f : ℝ := sSup ((fun z ↦ ‖iteratedFDerivWithin ℝ (r + 1)
      (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) tildeΩ z‖) '' tildeΩ)
    R_max * 1 ≤ 3 ∧
      ContDiffOn ℝ (r + 1) (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) tildeΩ ∧
      (0 : Fin 2 → ℝ) ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-(0 : ℝ)) 0) ∧
      |(0 : ℝ) - multiQQuasiInterp p 1 (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) 1 ![0, 0]| =
        1 / 3 ∧
      (0 : ℝ) <
        |(0 : ℝ) - multiQQuasiInterp p 1 (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) 1 ![0, 0]| ∧
      |(0 : ℝ) - multiQQuasiInterp p 1 (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) 1 ![0, 0]| ≤
        (∏ l : Fin k, speleersNorm (p l + 1)) *
          (M_f * R_max ^ (r + 1) / (r.factorial : ℝ)) * (1 : ℝ) ^ (r + 1) := by
  intro k hk hne p r R_max tildeΩ M_f
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
  have hr_eq : r = 1 := by decide
  have hR_eq : R_max = 5 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun l _ ↦ ?_) ?_
    · fin_cases l <;> simp [p] <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' (fun l ↦ (1 : ℝ) / 2 + ((p l : ℝ) + 1) / 2 +
        (((p l + 1) / 2 : ℕ) : ℝ)) (Finset.mem_univ (0 : Fin 2)))
      simp [p]; norm_num
  have hRh : R_max * 1 ≤ 3 := by rw [hR_eq]; norm_num
  have hf_cd : ContDiffOn ℝ (r + 1) f tildeΩ := by
    have hcd : ContDiff ℝ (r + 1) f := by fun_prop
    exact hcd.contDiffOn
  have h0_mem : (0 : Fin 2 → ℝ) ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-(0 : ℝ)) 0) :=
    fun _ _ ↦ ⟨by simp, by simp⟩
  have hRh' : (Finset.univ.sup' hne
      (fun l ↦ ((1 : ℕ) : ℝ) / 2 + ((p l : ℝ) + 1) / 2 + (((p l + 1) / 2 : ℕ) : ℝ))) * 1 ≤ 3 := by
    simpa only [Nat.cast_one] using hRh
  have hbd := multiQQuasiInterp_error_bound hk p 1 le_rfl (by norm_num) one_pos f hRh' hf_cd
    (0 : Fin 2 → ℝ) h0_mem
  have h0_eq : (0 : Fin 2 → ℝ) = ![0, 0] := by ext i; fin_cases i <;> rfl
  have hf0 : f (0 : Fin 2 → ℝ) = 0 := by simp [f]
  have hval : multiQQuasiInterp p 1 f 1 ![0, 0] = -(1 / 3 : ℝ) := by
    rw [multiQQuasiInterp_eq_sum_active]
    have hact1 : BSpline.activeCardinalIndices 1 (0 : ℝ) = {0, 1} := by
      rw [BSpline.activeCardinalIndices_def,
        show (0 : ℝ) + ((1 : ℕ) + 1 : ℝ) / 2 = ((1 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
      decide
    have hact : activeMultiIndices p ![0, 0] 1 = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
      ext n
      simp only [activeMultiIndices, Fintype.mem_piFinset, k, Fin.forall_fin_two, p,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_div, hact1,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h0 | h0, h1 | h1⟩ <;> [left; right; right; right]
        · ext i; fin_cases i <;> assumption
        · left; ext i; fin_cases i <;> assumption
        · right; left; ext i; fin_cases i <;> assumption
        · right; right; ext i; fin_cases i <;> assumption
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hsum4 : ∀ g : (Fin 2 → ℤ) → ℝ,
        ∑ n ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ℤ)), g n =
          g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
      intro g
      have h00 :
          (![0, 0] : Fin 2 → ℤ) ∉ ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · have := congrFun h 1; norm_num at this
        · have := congrFun h 0; norm_num at this
        · have := congrFun h 0; norm_num at this
      have h01 : (![0, 1] : Fin 2 → ℤ) ∉ ({![1, 0], ![1, 1]} : Finset (Fin 2 → ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> have := congrFun h 0 <;> norm_num at this
      have h10 : (![1, 0] : Fin 2 → ℤ) ≠ ![1, 1] := by
        intro h; have := congrFun h 1; norm_num at this
      rw [Finset.sum_insert h00, Finset.sum_insert h01, Finset.sum_pair h10]
      ring
    rw [hact, hsum4]
    have hb0 : BSpline.cardinalBasis 1 (0 : ℝ) = 1 := by
      rw [BSpline.cardinalBasis_one_apply]; norm_num
    have hb1 : BSpline.cardinalBasis 1 (-1 : ℝ) = 0 := by
      rw [BSpline.cardinalBasis_one_apply]; norm_num
    have hbm : ∀ a b : ℤ, multiCardinalBasis p (fun l ↦ ![0, 0] l / 1 - (![a, b] l : ℝ)) =
        BSpline.cardinalBasis 1 (-(a : ℝ)) * BSpline.cardinalBasis 1 (-(b : ℝ)) := by
      intro a b
      rw [multiCardinalBasis_apply, Fin.prod_univ_two]
      simp [p]
    simp only [hbm, Int.cast_zero, neg_zero, Int.cast_one, hb0, hb1, mul_one, mul_zero, add_zero]
    rw [show (fun l : Fin 2 ↦ p l + 1) = ![2, 2] from by ext i; fin_cases i <;> rfl]
    rw [multiSpeleersLinear_two_two_eq]
    have havg : ∀ j : Fin 2 → ℤ, multiQAverage 1 f 1 (fun l ↦ ![0, 0] l + j l) =
        (j 0 : ℝ) ^ 2 + (j 1 : ℝ) ^ 2 + 1 / 6 := fun j ↦ by
      simpa [f] using multiQAverage_one_sumSq (fun l ↦ ![0, 0] l + j l)
    simp only [k, havg]
    norm_num
  have herr : |(0 : ℝ) - multiQQuasiInterp p 1 f 1 ![0, 0]| = 1 / 3 := by
    rw [hval]; norm_num
  rw [hf0, h0_eq] at hbd
  have hbd' : |(0 : ℝ) - multiQQuasiInterp p 1 f 1 ![0, 0]| ≤
      (∏ l : Fin k, speleersNorm (p l + 1)) *
        (M_f * R_max ^ (r + 1) / (r.factorial : ℝ)) * (1 : ℝ) ^ (r + 1) := by
    simpa only [Nat.cast_one] using hbd
  refine ⟨hRh, hf_cd, h0_mem, herr, by rw [herr]; norm_num, hbd'⟩

end Papers.arxiv_2112_10119
