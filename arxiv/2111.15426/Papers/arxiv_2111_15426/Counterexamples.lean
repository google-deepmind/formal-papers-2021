module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Darbon, Gabriel P. Langlois,
   "Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual
   hybrid gradient algorithms", arXiv:2111.15426, https://arxiv.org/abs/2111.15426. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_15426.Convergence
public import Papers.arxiv_2111_15426.ExplicitAlgorithm
public import Papers.arxiv_2111_15426.LassoConvergence
public import Papers.arxiv_2111_15426.Problem
public import Papers.arxiv_2111_15426.SaddlePoint

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Counterexamples to Source Discrepancies

Constructs explicit, compiling counterexamples on the genuine paper carriers for the mathematical
discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2111_15426.counterexample_pinsker_l1_m5`:
  counterexample showing the unscaled Pinsker inequality $D_H(s, s') \ge \frac{1}{2}\|s - s'\|_1^2$
  claimed in Section 3 (`2_methodology.tex`) fails already for $m = 5$ (the sharp modulus on
  $[0, 1]^m$ is $4/m$, giving $D_H(s, s') \ge (2/m)\|s - s'\|_1^2$).
- `Papers.arxiv_2111_15426.counterexample_elasticNet_rate_m20`:
  counterexample for $m = 20, n = 1$ showing that the paper's unscaled elastic-net parameters
  ($\rho, \sigma, \tau$ built using $\|A\|_{\mathrm{op}}^2$ instead of $(m/4)\|A\|_{\mathrm{op}}^2$)
  violate the claimed contraction inequality Eq. (9) at $k = 1$ even when $\rho$
  happens to equal $1/2$.
- `Papers.arxiv_2111_15426.counterexample_elasticNet_nonconvergence_m100`:
  counterexample for $m = 100, n = 1$ showing that the paper's unscaled elastic-net PDHG
  sequence fails to converge to the unique saddle point $\theta^* = 0$ (oscillating between
  $[31, 45]$ and $[-35, -26]$ for all $k \ge 2$).
- `Papers.arxiv_2111_15426.counterexample_lasso_nonconvergence_m100`:
  counterexample for $m = 100, n = 1$ showing that the paper's unscaled adaptive Lasso
  initialization $\sigma^{(0)} = 1 / (\tau^{(0)}\|A\|_{\mathrm{op}}^2)$ fails to keep the
  ergodic saddle-point gap bounded by the initial Lyapunov energy at $N = 1$.
- `Papers.arxiv_2111_15426.counterexample_lasso_rate_formula`:
  counterexample showing that the quadratic rate expression
  $\frac{2\tau^{(0)}\|A\|_{\mathrm{op}}^2}{1 + 2\tau^{(0)}\|A\|_{\mathrm{op}}^2}k +
  \frac{2\tau^{(0)}}{(1 + 2\tau^{(0)}\|A\|_{\mathrm{op}}^2)^2}k^2$ in Section 3 exceeds the
  actual ergodic weight denominator $\sum_{j=0}^{k-1} w_j$ and violates the ergodic saddle-point
  bound for $m = 2, n = 1$.

## Source correspondence

- `2_methodology.tex`, Section 3:
  unnumbered Pinsker claim (line 49), unscaled elastic-net parameter choice & Eq. (9)
  (lines 61–65), unscaled Lasso $\sigma^{(0)}$ (line 115), and Lasso polynomial rate lower bound
  (line 134).
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2111_15426

section ErrataCounterexamples

/-! ### 1. Counterexample to the unscaled Pinsker inequality ($m = 5$) -/

/-- Counterexample vector $s = (3/4, \dots, 3/4) \in [0, 1]^5$ and $s' = (1/2, \dots, 1/2) \in
(0, 1)^5$ for the unscaled $\ell_1$-Pinsker claim in Section 3 (`2_methodology.tex`, line 49).
Here $D_H(s, s') = 5 \left(\frac{3}{4}\log\frac{3}{2} + \frac{1}{4}\log\frac{1}{2}\right)
\approx 0.654 < \frac{25}{32} = 0.78125 = \frac{1}{2}\|s - s'\|_1^2$. -/
theorem counterexample_pinsker_l1_m5 :
    ∃ s s' : EuclideanSpace ℝ (Fin 5),
      (∀ i : Fin 5, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 5, s' i ∈ Set.Ioo (0 : ℝ) 1) ∧
      klBregmanDivReal 5 s s' < (1 / 2 : ℝ) * l1Norm (s - s') ^ 2 := by
  let s : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun _ : Fin 5 ↦ (3 / 4 : ℝ))
  let s' : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 / 2 : ℝ))
  have hs : ∀ i : Fin 5, s i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hs' : ∀ i : Fin 5, s' i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨s, s', hs, hs', ?_⟩
  have hkl : klBregmanDivReal 5 s s' =
      (5 : ℝ) * ((3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)) := by
    rw [klBregmanDivReal_eq_sum_log hs hs']
    have hconst : ∀ i : Fin 5, s i * Real.log (s i / s' i) +
        (1 - s i) * Real.log ((1 - s i) / (1 - s' i)) =
        (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := fun _ ↦ by
      simp only [s, s']
      norm_num
    simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  have hlog32 : Real.log (3 / 2 : ℝ) ≤ 41 / 100 := by
    have hexp : (3 / 2 : ℝ) ≤ Real.exp (41 / 100) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 41 / 100) 4
      have hpoly : (3 / 2 : ℝ) ≤
          ∑ j ∈ Finset.range 4, (41 / 100 : ℝ) ^ j / (j.factorial : ℝ) := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      exact hpoly.trans hsum
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp
  have hlog12 : Real.log (1 / 2 : ℝ) ≤ -(69 / 100 : ℝ) := by
    have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have h2 : (69 / 100 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (69 / 100 : ℝ) ≤ 2 := by
        have hb := Real.exp_bound (x := (69 / 100 : ℝ)) (n := 4) (by norm_num) (by positivity)
        have hsum : ∑ m ∈ Finset.range 4, (69 / 100 : ℝ) ^ m / (m.factorial : ℝ) =
            1 + 69 / 100 + (69 / 100) ^ 2 / 2 + (69 / 100) ^ 3 / 6 := by
          simp [Finset.sum_range_succ, Nat.factorial]
        have hrem : |(69 / 100 : ℝ)| ^ 4 * (((Nat.succ 4 : ℕ) : ℝ) /
            ((4 : ℕ).factorial * (4 : ℕ))) = (69 / 100 : ℝ) ^ 4 * (5 / 96) := by
          norm_num
        have hle := (abs_le.mp hb).2
        rw [hsum, hrem] at hle
        linarith
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
    linarith
  have hl1 : l1Norm (s - s') = 5 / 4 := by
    rw [l1Norm_def]
    have hterm : ∀ i : Fin 5, |(s - s') i| = (1 / 4 : ℝ) := fun _ ↦ by
      simp only [s, s', PiLp.sub_apply]
      norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [hkl, hl1]
  linarith

/-! ### 2. Unscaled paper formulas and balanced $m \times 1$ logistic regression setup -/

/-- Unscaled contraction parameter formula from Section 3 (`2_methodology.tex`, line 61),
which omits the factor $m/4$ on $\|A\|_{\mathrm{op}}^2$. -/
@[expose] noncomputable def paperElasticNetRho (opA lam2 : ℝ) : ℝ :=
  1 - (lam2 / (2 * opA ^ 2)) * (Real.sqrt (1 + 4 * opA ^ 2 / lam2) - 1)

/-- Unscaled Lasso initial dual step-size $\sigma^{(0)} = 1 / (\tau^{(0)}\|A\|_{\mathrm{op}}^2)$
from Section 3 (`2_methodology.tex`, line 115), missing the factor $2/m$. -/
@[expose] noncomputable def paperLassoSigma0 (opA τ0 : ℝ) : ℝ :=
  1 / (τ0 * opA ^ 2)

/-- Polynomial rate lower bound expression from Section 3 (`2_methodology.tex`, line 134):
$\frac{2\tau^{(0)}\|A\|_{\mathrm{op}}^2}{1 + 2\tau^{(0)}\|A\|_{\mathrm{op}}^2}k +
\frac{2\tau^{(0)}}{(1 + 2\tau^{(0)}\|A\|_{\mathrm{op}}^2)^2}k^2$. -/
@[expose] noncomputable def paperLassoRatePoly (opA τ0 : ℝ) (k : ℕ) : ℝ :=
  (2 * τ0 * opA ^ 2 / (1 + 2 * τ0 * opA ^ 2)) * (k : ℝ) +
    (2 * τ0 / (1 + 2 * τ0 * opA ^ 2) ^ 2) * (k : ℝ) ^ 2

/-- All-ones $m \times 1$ feature matrix used in the balanced logistic regression
counterexamples. -/
@[expose] noncomputable def onesMatrix (m : ℕ) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Alternating binary label vector $(1, 0, 1, 0, \dots) \in \{0, 1\}^m$ used in the balanced
counterexamples. -/
@[expose] noncomputable def altLabels (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ if i.1 % 2 = 0 then (1 : ℝ) else 0)

private lemma altLabels_zero_or_one (m : ℕ) (i : Fin m) :
    altLabels m i = 0 ∨ altLabels m i = 1 := by
  simp only [altLabels, WithLp.ofLp_toLp]
  split_ifs <;> simp

private lemma onesMatrix_toEuclideanLin (m : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) (i : Fin m) :
    (onesMatrix m).toEuclideanLin θ i = θ 0 := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  simp [onesMatrix]

private lemma onesMatrix_transpose_toEuclideanLin (m : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    (onesMatrix m)ᵀ.toEuclideanLin v 0 = ∑ i : Fin m, v i := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  simp [onesMatrix]

private lemma onesMatrix_matOpNorm {m : ℕ} (hm : 0 < m) :
    matOpNorm (onesMatrix m) = 1 := by
  rw [matOpNorm_def]
  have hrow : ∀ i : Fin m, ‖(WithLp.toLp 2 (onesMatrix m i) : EuclideanSpace ℝ (Fin 1))‖₊ =
      (1 : ℝ≥0) := by
    intro i
    apply NNReal.coe_injective
    change ‖(WithLp.toLp 2 (onesMatrix m i) : EuclideanSpace ℝ (Fin 1))‖ = (1 : ℝ)
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
    simp [onesMatrix]
  have hsup : (Finset.univ : Finset (Fin m)).sup
      (fun i : Fin m ↦ ‖(WithLp.toLp 2 (onesMatrix m i) : EuclideanSpace ℝ (Fin 1))‖₊) = 1 :=
    le_antisymm (Finset.sup_le fun i _ ↦ (hrow i).le)
      ((hrow ⟨0, hm⟩).symm.le.trans
        (Finset.le_sup
          (f := fun i : Fin m ↦ ‖(WithLp.toLp 2 (onesMatrix m i) : EuclideanSpace ℝ (Fin 1))‖₊)
          (Finset.mem_univ (⟨0, hm⟩ : Fin m))))
  rw [hsup]
  rfl

private lemma sum_altLabels_two_mul (k : ℕ) :
    ∑ i : Fin (2 * k), altLabels (2 * k) i = (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let f : ℕ → ℝ := fun n ↦ if n % 2 = 0 then (1 : ℝ) else 0
    have hlhs : ∑ i : Fin (2 * (k + 1)), altLabels (2 * (k + 1)) i =
        ∑ j ∈ Finset.range (2 * (k + 1)), f j := by
      simpa [altLabels, f] using (Fin.sum_univ_eq_sum_range f (2 * (k + 1)))
    have hrhs : ∑ i : Fin (2 * k), altLabels (2 * k) i =
        ∑ j ∈ Finset.range (2 * k), f j := by
      simpa [altLabels, f] using (Fin.sum_univ_eq_sum_range f (2 * k))
    rw [hlhs, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have h0 : f (2 * k) = 1 := by simp [f]
    have h1 : f (2 * k + 1) = 0 := by
      simp [f, show (2 * k + 1) % 2 = 1 by omega]
    rw [← hrhs, ih, h0, h1]
    push_cast
    ring

private lemma isSaddlePoint_onesMatrix_balanced {k : ℕ} (hk : 0 < k) {α lam : ℝ}
    (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsSaddlePoint (2 * k) 1 (onesMatrix (2 * k)) (altLabels (2 * k)) α lam 0
      (WithLp.toLp 2 (fun _ : Fin (2 * k) ↦ (1 / 2 : ℝ))) := by
  have hm : 0 < 2 * k := by omega
  let sHalf : EuclideanSpace ℝ (Fin (2 * k)) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  refine (isSaddlePoint_iff_optCond hm (onesMatrix (2 * k)) (altLabels (2 * k))
    hlam hα0 hα1 0 sHalf).mpr ⟨?_, ?_⟩
  · have hsum_y : ∑ i : Fin (2 * k), altLabels (2 * k) i = (k : ℝ) :=
      sum_altLabels_two_mul k
    have hsum_s : ∑ i : Fin (2 * k), sHalf i = (k : ℝ) := by
      simp only [sHalf, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hzero : ((2 * k : ℕ) : ℝ)⁻¹ •
        (onesMatrix (2 * k))ᵀ.toEuclideanLin (altLabels (2 * k) - sHalf) -
        (lam * (1 - α)) • (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext j
      fin_cases j
      simp only [PiLp.smul_apply, smul_eq_mul, smul_zero, sub_zero, PiLp.zero_apply]
      change ((2 * k : ℕ) : ℝ)⁻¹ *
        ((onesMatrix (2 * k))ᵀ.toEuclideanLin (altLabels (2 * k) - sHalf) 0) = 0
      rw [onesMatrix_transpose_toEuclideanLin]
      have hd : ∑ i : Fin (2 * k), (altLabels (2 * k) - sHalf) i = 0 := by
        simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hsum_y, hsum_s, sub_self]
      rw [hd, mul_zero]
    rw [hzero]
    exact (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (Optimization.weightedL1 (lam * α))).mpr fun θ ↦ by
      simp only [innerₗ_apply_apply]
      rw [inner_zero_right, add_zero, Optimization.weightedL1_zero]
      exact Optimization.weightedL1_nonneg (mul_nonneg hlam hα0) θ
  · intro i
    simp [sHalf, Real.sigmoid_zero]

private lemma sigmoid_ge_half_add_div_of_ge_half {x : ℝ} (hx : x = 1 / 2) :
    (3 / 5 : ℝ) ≤ Real.sigmoid x := by
  subst hx
  rw [Real.sigmoid_def]
  have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have hexp : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have h := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hpos : 0 < 1 + Real.exp (-(1 / 2 : ℝ)) := by positivity
  rw [show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by norm_num) hpos]
  linarith

private lemma sigmoid_bounds_of_ge_nine {x : ℝ} (hx : 9 ≤ x) :
    (999 / 1000 : ℝ) < Real.sigmoid x := by
  have hexp6 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤
      Real.exp x := by
    have hnn : 0 ≤ x := by linarith
    have hsum := Real.sum_le_exp_of_nonneg hnn 7
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hx_nonneg : 0 ≤ x := by linarith
  have hx2 : 81 ≤ x ^ 2 := by nlinarith
  have hx3 : 729 ≤ x ^ 3 := by nlinarith
  have hx4 : 6561 ≤ x ^ 4 := by nlinarith
  have hx5 : 59049 ≤ x ^ 5 := by nlinarith
  have hx6 : 531441 ≤ x ^ 6 := by nlinarith
  have hexp_gt : (1000 : ℝ) < Real.exp x := by linarith
  have hneg : Real.exp (-x) < 1 / 1000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos x) (by norm_num)]
    linarith
  have hpos : 0 < 1 + Real.exp (-x) := by positivity
  rw [Real.sigmoid_def, show (999 / 1000 : ℝ) = (1000 / 999 : ℝ)⁻¹ by norm_num,
    inv_lt_inv₀ (by norm_num) hpos]
  linarith

private lemma sigmoid_bounds_of_le_neg_six {x : ℝ} (hx : x ≤ -6) :
    Real.sigmoid x < (1 / 400 : ℝ) := by
  have hexp_gt : (400 : ℝ) < Real.exp (-x) := by
    have hpos : (6 : ℝ) ≤ -x := by linarith
    have hexp3 : (20 : ℝ) < Real.exp (3 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 9
      have hpoly : (20 : ℝ) < ∑ j ∈ Finset.range 9, (3 : ℝ) ^ j / (j.factorial : ℝ) := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      exact hpoly.trans_le hsum
    have hexp6 : (400 : ℝ) < Real.exp (6 : ℝ) := by
      rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.exp_add]
      nlinarith
    exact lt_of_lt_of_le hexp6 (Real.exp_le_exp.mpr hpos)
  have hpos : 0 < 1 + Real.exp (-x) := by positivity
  rw [Real.sigmoid_def, show (1 / 400 : ℝ) = (400 : ℝ)⁻¹ by norm_num,
    inv_lt_inv₀ hpos (by norm_num)]
  linarith

private lemma sigmoid_two_thirds_lo : (5 / 8 : ℝ) ≤ Real.sigmoid (2 / 3 : ℝ) := by
  have hexp_le : Real.exp (-(2 / 3 : ℝ)) ≤ 3 / 5 := by
    have h1 : (5 / 3 : ℝ) ≤ Real.exp (2 / 3 : ℝ) := by linarith [Real.add_one_le_exp (2 / 3 : ℝ)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hpos : 0 < 1 + Real.exp (-(2 / 3 : ℝ)) := by positivity
  rw [Real.sigmoid_def, show (5 / 8 : ℝ) = (8 / 5 : ℝ)⁻¹ by norm_num,
    inv_le_inv₀ (by norm_num) hpos]
  linarith

private lemma sigmoid_two_thirds_hi : Real.sigmoid (2 / 3 : ℝ) ≤ 9 / 13 := by
  have hexp_le : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hb := Real.exp_bound (x := (1 / 3 : ℝ)) (n := 4) (by norm_num) (by positivity)
    have hsum : ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ j / (j.factorial : ℝ) =
        1 + 1 / 3 + 1 / 18 + 1 / 162 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have hrem : |(1 / 3 : ℝ)| ^ 4 * (((Nat.succ 4 : ℕ) : ℝ) /
        ((4 : ℕ).factorial * (4 : ℕ))) = 5 / 7776 := by norm_num
    have hle := (abs_le.mp hb).2
    rw [hsum, hrem] at hle
    linarith
  have hexp23 : Real.exp (2 / 3 : ℝ) ≤ 9 / 4 := by
    rw [show (2 / 3 : ℝ) = 1 / 3 + 1 / 3 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 3 : ℝ)]
  have hneg : (4 / 9 : ℝ) ≤ Real.exp (-(2 / 3 : ℝ)) := by
    rw [Real.exp_neg, show (4 / 9 : ℝ) = (9 / 4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (Real.exp_pos _) hexp23
  have hpos : 0 < 1 + Real.exp (-(2 / 3 : ℝ)) := by positivity
  rw [Real.sigmoid_def, show (9 / 13 : ℝ) = (13 / 9 : ℝ)⁻¹ by norm_num,
    inv_le_inv₀ hpos (by norm_num)]
  linarith

private lemma softThreshold_of_pos_gt {t θ : ℝ} (ht : 0 ≤ t) (h : t < θ) :
    Real.softThreshold t θ = θ - t :=
  Real.softThreshold_of_ge ht h.le

private lemma softThreshold_of_neg_lt {t θ : ℝ} (ht : 0 ≤ t) (h : θ < -t) :
    Real.softThreshold t θ = θ + t :=
  Real.softThreshold_of_le_neg ht h.le

private lemma explicitPrimalNext_onesMatrix {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin 1)) (sNext : EuclideanSpace ℝ (Fin m)) :
    explicitPrimalNext m 1 (onesMatrix m) y lam1 lam2 τ θPrev sNext 0 =
      Real.softThreshold ((lam1 * τ) / (1 + lam2 * τ))
        ((1 + lam2 * τ)⁻¹ *
          (θPrev 0 - τ * ∑ i : Fin m, (sNext i - y i))) := by
  rw [explicitPrimalNext_def, EuclideanSpace.softThreshold_apply, PiLp.smul_apply,
    explicitPrimalPreThresh_def, PiLp.sub_apply, PiLp.smul_apply,
    onesMatrix_transpose_toEuclideanLin]
  rfl

private lemma pdhgStep_onesMatrix_balanced {k : ℕ}
    (lam1 lam2 ρ σ τ : ℝ) (θPrev θCurr vCurr : ℝ) :
    let m := 2 * k
    let A := onesMatrix m
    let y := altLabels m
    let sCurr : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun _ : Fin m ↦ Real.sigmoid vCurr)
    let st : PDHGState m 1 :=
      ⟨WithLp.toLp 2 (fun _ ↦ θPrev), WithLp.toLp 2 (fun _ ↦ θCurr), sCurr⟩
    let vNext := (1 + σ)⁻¹ * (σ * (θCurr + ρ * (θCurr - θPrev)) + vCurr)
    let sNext := Real.sigmoid vNext
    let θNext := Real.softThreshold ((lam1 * τ) / (1 + lam2 * τ))
      ((1 + lam2 * τ)⁻¹ * (θCurr - τ * ((m : ℝ) * (sNext - 1 / 2))))
    pdhgStep m 1 A y lam1 lam2 ρ σ τ st =
      ⟨WithLp.toLp 2 (fun _ ↦ θCurr), WithLp.toLp 2 (fun _ ↦ θNext),
        WithLp.toLp 2 (fun _ ↦ Real.sigmoid vNext)⟩ := by
  intro m A y sCurr st vNext sNext θNext
  have hgrad : ∀ i : Fin m, gradPsi m sCurr i = vCurr := fun i ↦ by
    rw [gradPsi_apply]
    change Real.log (Real.sigmoid vCurr / (1 - Real.sigmoid vCurr)) = vCurr
    have hs1 : Real.sigmoid vCurr / (1 - Real.sigmoid vCurr) = Real.exp vCurr := by
      have hpos : 0 < 1 - Real.sigmoid vCurr := sub_pos.mpr (Real.sigmoid_lt_one vCurr)
      rw [div_eq_iff hpos.ne', Real.sigmoid_def]
      have hexp : 0 < 1 + Real.exp (-vCurr) := by positivity
      field_simp [hexp.ne']
      have he : Real.exp vCurr * Real.exp (-vCurr) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    rw [hs1, Real.log_exp]
  have hsNext_eq :
      (pdhgStep m 1 A y lam1 lam2 ρ σ τ st).sCurr =
        WithLp.toLp 2 (fun _ : Fin m ↦ Real.sigmoid vNext) := by
    rw [pdhgStep_sCurr]
    ext i
    rw [explicitDualNext_apply, explicitDualLogit_apply]
    change Real.sigmoid ((1 + σ)⁻¹ * (σ *
      (A.toEuclideanLin (st.θCurr + ρ • (st.θCurr - st.θPrev)) i) + gradPsi m st.sCurr i)) =
      Real.sigmoid vNext
    have hA_ext : A.toEuclideanLin (st.θCurr + ρ • (st.θCurr - st.θPrev)) i =
        θCurr + ρ * (θCurr - θPrev) := by
      dsimp only [A]
      rw [onesMatrix_toEuclideanLin]
      rfl
    rw [hA_ext, hgrad i]
  have hθPrev_eq :
      (pdhgStep m 1 A y lam1 lam2 ρ σ τ st).θPrev =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ θCurr) := rfl
  have hθNext_eq :
      (pdhgStep m 1 A y lam1 lam2 ρ σ τ st).θCurr =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ θNext) := by
    rw [pdhgStep_θCurr, hsNext_eq]
    ext j
    fin_cases j
    change explicitPrimalNext m 1 (onesMatrix m) y lam1 lam2 τ st.θCurr
      (WithLp.toLp 2 fun _ ↦ sNext) 0 = θNext
    rw [explicitPrimalNext_onesMatrix]
    have hsum_s : ∑ i : Fin m, (WithLp.toLp 2 (fun _ : Fin m ↦ sNext)) i = (m : ℝ) * sNext := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_y : ∑ i : Fin m, y i = (m : ℝ) * (1 / 2 : ℝ) := by
      have h := sum_altLabels_two_mul k
      dsimp only [y, m] at h ⊢
      rw [h]
      push_cast
      ring
    have hdiff : ∑ i : Fin m,
        ((WithLp.toLp 2 (fun _ : Fin m ↦ sNext)) i - y i) =
        (m : ℝ) * (sNext - 1 / 2) := by
      rw [Finset.sum_sub_distrib, hsum_s, hsum_y]
      ring
    rw [hdiff]
  cases hstep_eq : pdhgStep m 1 A y lam1 lam2 ρ σ τ st
  rw [hstep_eq] at hθPrev_eq hθNext_eq hsNext_eq
  dsimp only at hθPrev_eq hθNext_eq hsNext_eq
  subst hθPrev_eq hθNext_eq hsNext_eq
  rfl


/-! ### 3. Counterexample to the unscaled elastic-net rate Eq. (9) ($m = 20$) -/

/-- Counterexample for $m = 20, n = 1$, $A = (1, \dots, 1)^T$ ($\|A\|_{\mathrm{op}} = 1$),
$y = (1, 0, 1, 0, \dots)^T$, $\lambda = 1/20$, $\alpha = 1/2$, showing that the paper's unscaled
parameters $\rho = \mathrm{paperElasticNetRho}(1, \lambda_2) = 1/2$, $\sigma = 1$, $\tau = 2$
violate the claimed inequality Eq. (9) already at $k = 1$. -/
theorem counterexample_elasticNet_rate_m20 :
    let m : ℕ := 20
    let n : ℕ := 1
    let A := onesMatrix m
    let y := altLabels m
    let α : ℝ := 1 / 2
    let lam : ℝ := 1 / 20
    let lam1 : ℝ := (m : ℝ) * lam * α
    let lam2 : ℝ := (m : ℝ) * lam * (1 - α)
    let ρ := paperElasticNetRho (matOpNorm A) lam2
    let σ := elasticNetSigma ρ
    let τ := elasticNetTau lam2 ρ
    let θStar : EuclideanSpace ℝ (Fin n) := 0
    let sStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let θ0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let s0 : EuclideanSpace ℝ (Fin m) := sStar
    (∀ i : Fin m, y i = 0 ∨ y i = 1) ∧
      IsSaddlePoint m n A y α lam θStar sStar ∧
      ρ = 1 / 2 ∧
      ρ ^ 1 * ((1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0) <
        (1 / 2 : ℝ) * ‖θStar - (elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 1).θCurr‖ ^ 2 := by
  intro m n A y α lam lam1 lam2 ρ σ τ θStar sStar θ0 s0
  have hy : ∀ i : Fin m, y i = 0 ∨ y i = 1 := fun i ↦ altLabels_zero_or_one m i
  have hsp : IsSaddlePoint m n A y α lam θStar sStar :=
    isSaddlePoint_onesMatrix_balanced (k := 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hopA : matOpNorm A = 1 := onesMatrix_matOpNorm (by norm_num)
  have hlam1_val : lam1 = 1 / 2 := by dsimp only [lam1, m, lam, α]; norm_num
  have hlam2_val : lam2 = 1 / 2 := by dsimp only [lam2, m, lam, α]; norm_num
  have hρ_val : ρ = 1 / 2 := by
    dsimp only [ρ, paperElasticNetRho]
    rw [hopA, hlam2_val]
    have h9 : Real.sqrt (1 + 4 * (1 : ℝ) ^ 2 / (1 / 2)) = 3 := by
      rw [show (1 + 4 * (1 : ℝ) ^ 2 / (1 / 2)) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h9]
    norm_num
  have hσ_val : σ = 1 := by
    rw [show σ = elasticNetSigma ρ from rfl, elasticNetSigma_def, hρ_val]; norm_num
  have hτ_val : τ = 2 := by
    rw [show τ = elasticNetTau lam2 ρ from rfl, elasticNetTau_def, hρ_val, hlam2_val]; norm_num
  refine ⟨hy, hsp, hρ_val, ?_⟩
  have hs0_sig : s0 = WithLp.toLp 2 (fun _ : Fin m ↦ Real.sigmoid (0 : ℝ)) := by
    ext i; simp [s0, sStar, Real.sigmoid_zero]
  have hseq1 : elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 1 =
      pdhgStep m n A y lam1 lam2 ρ σ τ
        ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
          WithLp.toLp 2 (fun _ ↦ Real.sigmoid (0 : ℝ))⟩ := by
    rw [elasticNetSeq_succ, elasticNetSeq_zero, ← hs0_sig]
  have hstep1 := pdhgStep_onesMatrix_balanced (k := 10) lam1 lam2 ρ σ τ 1 1 0
  dsimp only at hstep1
  change elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 1 = _ at hseq1
  rw [hstep1] at hseq1
  have hv1 : (1 + σ)⁻¹ * (σ * (1 + ρ * (1 - 1)) + 0) = (1 / 2 : ℝ) := by
    rw [hσ_val]; norm_num
  have hs1 : (3 / 5 : ℝ) ≤ Real.sigmoid ((1 + σ)⁻¹ * (σ * (1 + ρ * (1 - 1)) + 0)) := by
    rw [hv1]
    exact sigmoid_ge_half_add_div_of_ge_half rfl
  have hθhat1 : (1 + lam2 * τ)⁻¹ * (1 - τ * ((m : ℝ) *
      (Real.sigmoid ((1 + σ)⁻¹ * (σ * (1 + ρ * (1 - 1)) + 0)) - 1 / 2))) ≤ -(3 / 2 : ℝ) := by
    rw [hlam2_val, hτ_val]
    have hm20 : (m : ℝ) = 20 := by norm_num
    rw [hm20]
    linarith
  have hthresh : (lam1 * τ) / (1 + lam2 * τ) = (1 / 2 : ℝ) := by
    rw [hlam1_val, hlam2_val, hτ_val]; norm_num
  have hθ1_val :
      Real.softThreshold ((lam1 * τ) / (1 + lam2 * τ))
          ((1 + lam2 * τ)⁻¹ * (1 - τ * ((m : ℝ) *
            (Real.sigmoid ((1 + σ)⁻¹ * (σ * (1 + ρ * (1 - 1)) + 0)) - 1 / 2)))) ≤ -(1 : ℝ) := by
    rw [hthresh]
    rw [softThreshold_of_neg_lt (by norm_num) (by linarith)]
    linarith
  have hnorm0 : ‖θStar - θ0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [θStar, θ0]
  have hkl0 : klBregmanDivReal m sStar s0 = 0 := by
    exact klBregmanDivReal_self (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  have hnorm1 : (1 : ℝ) ≤ ‖θStar - (elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 1).θCurr‖ ^ 2 := by
    rw [hseq1, EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, θStar]
    change (1 : ℝ) ≤ (0 - Real.softThreshold ((lam1 * τ) / (1 + lam2 * τ))
      ((1 + lam2 * τ)⁻¹ * (1 - τ * ((2 * 10 : ℕ) *
        (Real.sigmoid ((1 + σ)⁻¹ * (σ * (1 + ρ * (1 - 1)) + 0)) - 1 / 2))))) ^ 2
    have hm_eq : ((2 * 10 : ℕ) : ℝ) = (m : ℝ) := by norm_num
    rw [hm_eq]
    nlinarith [hθ1_val]
  have hnorm1' :
      (1 : ℝ) ≤ ‖θStar - (elasticNetSeq m n A y lam1 lam2 (1 / 2) σ τ θ0 s0 1).θCurr‖ ^ 2 := by
    simpa [hρ_val] using hnorm1
  rw [hρ_val, hnorm0, hkl0]
  linarith [hnorm1']

/-! ### 4. Counterexample to convergence of unscaled elastic-net PDHG ($m = 100$) -/

/-- Counterexample for $m = 100, n = 1$, $A = (1, \dots, 1)^T$, $y = (1, 0, \dots)^T$,
$\lambda = 1/100$, $\alpha = 1/2$: the paper's unscaled parameters give $\rho = 1/2, \sigma = 1,
\tau = 2$, and starting from $\theta^{(0)} = 1, s^{(0)} = (1/2, \dots, 1/2)$, the iterates
oscillate permanently with $|\theta^{(k)}| \ge 26$ for all $k \ge 2$, never converging to the
unique saddle point $\theta^* = 0$. -/
theorem counterexample_elasticNet_nonconvergence_m100 :
    let m : ℕ := 100
    let n : ℕ := 1
    let A := onesMatrix m
    let y := altLabels m
    let α : ℝ := 1 / 2
    let lam : ℝ := 1 / 100
    let lam1 : ℝ := (m : ℝ) * lam * α
    let lam2 : ℝ := (m : ℝ) * lam * (1 - α)
    let ρ := paperElasticNetRho (matOpNorm A) lam2
    let σ := elasticNetSigma ρ
    let τ := elasticNetTau lam2 ρ
    let θStar : EuclideanSpace ℝ (Fin n) := 0
    let sStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let θ0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let s0 : EuclideanSpace ℝ (Fin m) := sStar
    (∀ i : Fin m, y i = 0 ∨ y i = 1) ∧
      IsSaddlePoint m n A y α lam θStar sStar ∧
      ∀ k : ℕ, 2 ≤ k →
        (26 : ℝ) ≤ ‖(elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 k).θCurr - θStar‖ := by
  intro m n A y α lam lam1 lam2 ρ σ τ θStar sStar θ0 s0
  have hy : ∀ i : Fin m, y i = 0 ∨ y i = 1 := fun i ↦ altLabels_zero_or_one m i
  have hsp : IsSaddlePoint m n A y α lam θStar sStar :=
    isSaddlePoint_onesMatrix_balanced (k := 50) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hopA : matOpNorm A = 1 := onesMatrix_matOpNorm (by norm_num)
  have hlam1_val : lam1 = 1 / 2 := by dsimp only [lam1, m, lam, α]; norm_num
  have hlam2_val : lam2 = 1 / 2 := by dsimp only [lam2, m, lam, α]; norm_num
  have hρ_val : ρ = 1 / 2 := by
    dsimp only [ρ, paperElasticNetRho]
    rw [hopA, hlam2_val]
    have h9 : Real.sqrt (1 + 4 * (1 : ℝ) ^ 2 / (1 / 2)) = 3 := by
      rw [show (1 + 4 * (1 : ℝ) ^ 2 / (1 / 2)) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h9]
    norm_num
  have hσ_val : σ = 1 := by
    rw [show σ = elasticNetSigma ρ from rfl, elasticNetSigma_def, hρ_val]; norm_num
  have hτ_val : τ = 2 := by
    rw [show τ = elasticNetTau lam2 ρ from rfl, elasticNetTau_def, hρ_val, hlam2_val]; norm_num
  refine ⟨hy, hsp, ?_⟩
  let invSt (k : ℕ) : Prop :=
    ∃ (θp θc vc : ℝ),
      elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 k =
        ⟨WithLp.toLp 2 (fun _ ↦ θp), WithLp.toLp 2 (fun _ ↦ θc),
          WithLp.toLp 2 (fun _ ↦ Real.sigmoid vc)⟩ ∧
      ((k = 0 ∧ θp = 1 ∧ θc = 1 ∧ vc = 0) ∨
       (k = 1 ∧ (-20 : ℝ) ≤ θc ∧ θc ≤ -9 ∧ θp = 1 ∧ vc = 1 / 2) ∨
       (2 ≤ k ∧ k % 2 = 0 ∧ (31 : ℝ) ≤ θc ∧ θc ≤ 45 ∧
         (-35 : ℝ) ≤ θp ∧ θp ≤ -9 ∧ (-33 : ℝ) ≤ vc ∧ vc ≤ -6) ∨
       (2 ≤ k ∧ k % 2 = 1 ∧ (-35 : ℝ) ≤ θc ∧ θc ≤ -26 ∧
         (31 : ℝ) ≤ θp ∧ θp ≤ 45 ∧ (9 : ℝ) ≤ vc ∧ vc ≤ 40))
  have hinv : ∀ k : ℕ, invSt k := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, 1, 0, ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      rw [elasticNetSeq_zero]
      have hs0_sig : s0 = WithLp.toLp 2 (fun _ : Fin m ↦ Real.sigmoid (0 : ℝ)) := by
        ext i; simp [s0, sStar, Real.sigmoid_zero]
      rw [hs0_sig]
    | succ k ih =>
      obtain ⟨θp, θc, vc, hseq_k, hcase⟩ := ih
      have hstep := pdhgStep_onesMatrix_balanced (k := 50) lam1 lam2 ρ σ τ θp θc vc
      dsimp only at hstep
      have hseq_succ : elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 (k + 1) =
          ⟨WithLp.toLp 2 (fun _ ↦ θc),
            WithLp.toLp 2 (fun _ ↦ Real.softThreshold ((lam1 * τ) / (1 + lam2 * τ))
              ((1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
                (Real.sigmoid ((1 + σ)⁻¹ * (σ * (θc + ρ * (θc - θp)) + vc)) - 1 / 2))))),
            WithLp.toLp 2 (fun _ ↦
              Real.sigmoid ((1 + σ)⁻¹ * (σ * (θc + ρ * (θc - θp)) + vc)))⟩ := by
        rw [elasticNetSeq_succ, hseq_k]
        exact hstep
      set vn := (1 + σ)⁻¹ * (σ * (θc + ρ * (θc - θp)) + vc)
      set θn := Real.softThreshold ((lam1 * τ) / (1 + lam2 * τ))
        ((1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) * (Real.sigmoid vn - 1 / 2))))
      have hthresh : (lam1 * τ) / (1 + lam2 * τ) = (1 / 2 : ℝ) := by
        rw [hlam1_val, hlam2_val, hτ_val]; norm_num
      have hdenom : (1 + lam2 * τ)⁻¹ = (1 / 2 : ℝ) := by
        rw [hlam2_val, hτ_val]; norm_num
      have hm100 : (m : ℝ) = 100 := by norm_num
      refine ⟨θc, θn, vn, hseq_succ, ?_⟩
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hθc0, hθc1, rfl, rfl⟩ |
          ⟨hk2, hpar, hθc0, hθc1, hθp0, hθp1, hvc0, hvc1⟩ |
          ⟨hk2, hpar, hθc0, hθc1, hθp0, hθp1, hvc0, hvc1⟩
      · have hvn : vn = 1 / 2 := by dsimp only [vn]; rw [hσ_val]; norm_num
        have hs_lo : (3 / 5 : ℝ) ≤ Real.sigmoid vn := by
          rw [hvn]; exact sigmoid_ge_half_add_div_of_ge_half rfl
        have hs_hi : Real.sigmoid vn ≤ 2 / 3 := by
          rw [hvn]
          have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 4) (by norm_num) (by positivity)
            have hsum : ∑ j ∈ Finset.range 4, (1 / 2 : ℝ) ^ j / (j.factorial : ℝ) =
                1 + 1 / 2 + 1 / 8 + 1 / 48 := by
              simp [Finset.sum_range_succ, Nat.factorial]; norm_num
            have hrem : |(1 / 2 : ℝ)| ^ 4 * (((Nat.succ 4 : ℕ) : ℝ) /
                ((4 : ℕ).factorial * (4 : ℕ))) = 5 / 1536 := by norm_num
            have hle := (abs_le.mp hb).2
            rw [hsum, hrem] at hle
            linarith
          have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
            exact inv_anti₀ (Real.exp_pos _) (by simpa using hexp_le)
          have hpos : 0 < 1 + Real.exp (-(1 / 2 : ℝ)) := by positivity
          rw [Real.sigmoid_def, show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num,
            inv_le_inv₀ hpos (by norm_num)]
          linarith
        have hhat_lo : (-20 : ℝ) ≤ (1 + lam2 * τ)⁻¹ * (1 - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) := by
          rw [hdenom, hτ_val, hm100]; linarith
        have hhat_hi : (1 + lam2 * τ)⁻¹ * (1 - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) ≤ -(19 / 2 : ℝ) := by
          rw [hdenom, hτ_val, hm100]; linarith
        have hθn_eq : θn = (1 + lam2 * τ)⁻¹ * (1 - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) + 1 / 2 := by
          dsimp only [θn]
          rw [hthresh]
          exact softThreshold_of_neg_lt (by norm_num) (by linarith)
        right; left
        exact ⟨rfl, by linarith, by linarith, rfl, hvn⟩
      · have hvn_lo : (-33 : ℝ) ≤ vn := by
          dsimp only [vn]; rw [hσ_val, hρ_val]; linarith
        have hvn_hi : vn ≤ -(27 / 4 : ℝ) := by
          dsimp only [vn]; rw [hσ_val, hρ_val]; linarith
        have hs_lo : (0 : ℝ) ≤ Real.sigmoid vn := Real.sigmoid_nonneg vn
        have hs_hi : Real.sigmoid vn < 1 / 400 := sigmoid_bounds_of_le_neg_six (by linarith)
        have hhat_lo : (37 : ℝ) ≤ (1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) := by
          rw [hdenom, hτ_val, hm100]; linarith
        have hhat_hi : (1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) ≤ 91 / 2 := by
          rw [hdenom, hτ_val, hm100]; linarith
        have hθn_eq : θn = (1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) - 1 / 2 := by
          dsimp only [θn]
          rw [hthresh]
          exact softThreshold_of_pos_gt (by norm_num) (by linarith)
        right; right; left
        exact ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, hθc1,
          hvn_lo, by linarith⟩
      · have hvn_lo : (9 : ℝ) ≤ vn := by
          dsimp only [vn]; rw [hσ_val, hρ_val]; linarith
        have hvn_hi : vn ≤ 40 := by
          dsimp only [vn]; rw [hσ_val, hρ_val]; linarith
        have hs_lo : (999 / 1000 : ℝ) < Real.sigmoid vn :=
          sigmoid_bounds_of_ge_nine hvn_lo
        have hs_hi : Real.sigmoid vn ≤ 1 := Real.sigmoid_le_one vn
        have hhat_lo : (-345 : ℝ) / 10 ≤ (1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) := by
          rw [hdenom, hτ_val, hm100]; linarith
        have hhat_hi : (1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) ≤ -(27 : ℝ) := by
          rw [hdenom, hτ_val, hm100]; linarith
        have hθn_eq : θn = (1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) + 1 / 2 := by
          dsimp only [θn]
          rw [hthresh]
          exact softThreshold_of_neg_lt (by norm_num) (by linarith)
        right; right; right
        exact ⟨by omega, by omega, by linarith, by linarith, hθc0, hθc1, hvn_lo, hvn_hi⟩
      · have hvn_lo : (-33 : ℝ) ≤ vn := by
          dsimp only [vn]; rw [hσ_val, hρ_val]; linarith
        have hvn_hi : vn ≤ -6 := by
          dsimp only [vn]; rw [hσ_val, hρ_val]; linarith
        have hs_lo : (0 : ℝ) ≤ Real.sigmoid vn := Real.sigmoid_nonneg vn
        have hs_hi : Real.sigmoid vn < 1 / 400 := sigmoid_bounds_of_le_neg_six hvn_hi
        have hhat_lo : (32 : ℝ) ≤ (1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) := by
          rw [hdenom, hτ_val, hm100]; linarith
        have hhat_hi : (1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) ≤ 37 := by
          rw [hdenom, hτ_val, hm100]; linarith
        have hθn_eq : θn = (1 + lam2 * τ)⁻¹ * (θc - τ * ((m : ℝ) *
            (Real.sigmoid vn - 1 / 2))) - 1 / 2 := by
          dsimp only [θn]
          rw [hthresh]
          exact softThreshold_of_pos_gt (by norm_num) (by linarith)
        right; right; left
        exact ⟨by omega, by omega, by linarith, by linarith, by linarith, by linarith,
          by linarith, hvn_hi⟩
  intro k hk
  obtain ⟨θp, θc, vc, hseq_k, hcase⟩ := hinv k
  have hnorm_eq : ‖(elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 k).θCurr - θStar‖ = |θc| := by
    rw [hseq_k, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp [θStar, sq_abs]
  rw [hnorm_eq]
  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, h0, _, _⟩ | ⟨_, _, _, h1, _⟩
  · omega
  · omega
  · exact le_trans (by linarith) (le_abs_self θc)
  · have hneg : (26 : ℝ) ≤ -θc := by linarith
    exact hneg.trans (neg_le_abs θc)

/-! ### 5. Counterexamples to the unscaled Lasso initialization and rate formula -/

/-- Counterexample for $m = 100, n = 1$ showing that the paper's unscaled Lasso initialization
$\sigma^{(0)} = 1 / (\tau^{(0)}\|A\|_{\mathrm{op}}^2) = 2$ (at $\tau^{(0)} = 1/2$,
$\rho^{(0)} = 1/2$, $\lambda = 1/100$) violates the $N = 1$ ergodic saddle-gap bound:
$m W_1 (L(\bar{\theta}^{(1)}, s^*) - L(\theta^*, \bar{s}^{(1)})) >
\frac{1}{2\tau^{(0)}}\|\theta^* - \theta^{(0)}\|_2^2 + \frac{1}{\sigma^{(0)}} D_H(s^*, s^{(0)})$. -/
theorem counterexample_lasso_nonconvergence_m100 :
    let m : ℕ := 100
    let n : ℕ := 1
    let A := onesMatrix m
    let y := altLabels m
    let lam : ℝ := 1 / 100
    let ρ0 : ℝ := 1 / 2
    let τ0 : ℝ := (2 * matOpNorm A ^ 2)⁻¹
    let σ0 := paperLassoSigma0 (matOpNorm A) τ0
    let θStar : EuclideanSpace ℝ (Fin n) := 0
    let sStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let θ0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let s0 : EuclideanSpace ℝ (Fin m) := sStar
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    (∀ i : Fin m, y i = 0 ∨ y i = 1) ∧
      IsSaddlePoint m n A y 1 lam θStar sStar ∧
      (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 <
        (m : ℝ) * lassoWeight ρ0 σ0 τ0 0 *
          (saddleLagrangian m n A y 1 lam (seq 1).θCurr sStar -
            saddleLagrangian m n A y 1 lam θStar (seq 1).sCurr) := by
  intro m n A y lam ρ0 τ0 σ0 θStar sStar θ0 s0 seq
  have hy : ∀ i : Fin m, y i = 0 ∨ y i = 1 := fun i ↦ altLabels_zero_or_one m i
  have hsp : IsSaddlePoint m n A y 1 lam θStar sStar :=
    isSaddlePoint_onesMatrix_balanced (k := 50) (by norm_num) (by norm_num) zero_le_one le_rfl
  have hopA : matOpNorm A = 1 := onesMatrix_matOpNorm (by norm_num)
  have hτ0_val : τ0 = 1 / 2 := by dsimp only [τ0]; rw [hopA]; norm_num
  have hσ0_val : σ0 = 2 := by dsimp only [σ0, paperLassoSigma0]; rw [hopA, hτ0_val]; norm_num
  have hlam1_val : (m : ℝ) * lam = 1 := by dsimp only [m, lam]; norm_num
  refine ⟨hy, hsp, ?_⟩
  have hrhs : (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 = 1 := by
    have hnorm0 : ‖θStar - θ0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [θStar, θ0]
    have hkl0 : klBregmanDivReal m sStar s0 = 0 :=
      klBregmanDivReal_self (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    rw [hτ0_val, hnorm0, hkl0]; norm_num
  have hs0_sig : s0 = WithLp.toLp 2 (fun _ : Fin m ↦ Real.sigmoid (0 : ℝ)) := by
    ext i; simp [s0, sStar, Real.sigmoid_zero]
  have hseq1 : seq 1 =
      ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
        WithLp.toLp 2 (fun _ ↦ Real.softThreshold (1 / 2 : ℝ)
          (1 - (1 / 2 : ℝ) * (100 * (Real.sigmoid (2 / 3 : ℝ) - 1 / 2)))),
        WithLp.toLp 2 (fun _ ↦ Real.sigmoid (2 / 3 : ℝ))⟩ := by
    have hstep := pdhgStep_onesMatrix_balanced (k := 50)
      ((m : ℝ) * lam) 0 ρ0 σ0 τ0 1 1 0
    dsimp only at hstep
    have h0 : lassoStepParams ρ0 σ0 τ0 0 = (ρ0, σ0, τ0) := lassoStepParams_zero ρ0 σ0 τ0
    have h1 : seq 1 = pdhgStep m n A y ((m : ℝ) * lam) 0 ρ0 σ0 τ0
        ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
          WithLp.toLp 2 (fun _ ↦ Real.sigmoid (0 : ℝ))⟩ := by
      dsimp only [seq]
      rw [lassoSeq_succ, lassoSeq_zero, h0, ← hs0_sig]
    rw [h1]
    change pdhgStep (2 * 50) 1 (onesMatrix (2 * 50)) (altLabels (2 * 50))
        ((m : ℝ) * lam) 0 ρ0 σ0 τ0 _ = _
    rw [hstep, hσ0_val, hτ0_val, hlam1_val]
    have hv : (1 + (2 : ℝ))⁻¹ * (2 * (1 + ρ0 * (1 - 1)) + 0) = (2 / 3 : ℝ) := by ring
    have hm100 : ((2 * 50 : ℕ) : ℝ) = 100 := by norm_num
    rw [hv, hm100]
    simp only [inv_one, zero_mul, add_zero, one_mul]
    rw [show (1 / 2 : ℝ) / 1 = 1 / 2 by norm_num]
  have hs1_lo : (5 / 8 : ℝ) ≤ Real.sigmoid (2 / 3 : ℝ) := sigmoid_two_thirds_lo
  have hs1_hi : Real.sigmoid (2 / 3 : ℝ) ≤ 9 / 13 := sigmoid_two_thirds_hi
  have htheta1_le : (seq 1).θCurr 0 ≤ -(19 / 4 : ℝ) := by
    rw [hseq1]
    have hhat : (1 - (1 / 2 : ℝ) * (100 * (Real.sigmoid (2 / 3 : ℝ) - 1 / 2))) ≤ -(21 / 4 : ℝ) := by
      linarith
    change Real.softThreshold (1 / 2 : ℝ)
        (1 - (1 / 2 : ℝ) * (100 * (Real.sigmoid (2 / 3 : ℝ) - 1 / 2))) ≤ -(19 / 4 : ℝ)
    rw [softThreshold_of_neg_lt (by norm_num) (by linarith)]
    linarith
  have hgap_eq : (m : ℝ) * (saddleLagrangian m n A y 1 lam (seq 1).θCurr sStar -
      saddleLagrangian m n A y 1 lam θStar (seq 1).sCurr) =
      l1Norm (seq 1).θCurr + klBregmanDivReal m (seq 1).sCurr sStar := by
    have hs1_oo : ∀ i : Fin m, (seq 1).sCurr i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by
      rw [hseq1]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    have hs1_cc : ∀ i : Fin m, (seq 1).sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (hs1_oo i)
    have hsStar_oo : ∀ i : Fin m, sStar i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦
      ⟨by norm_num, by norm_num⟩
    have hgrad_s : gradPsi m sStar = 0 := by
      ext i
      rw [gradPsi_apply]
      have hss : sStar i = 1 / 2 := rfl
      rw [hss]
      norm_num
    have hkl : klBregmanDivReal m (seq 1).sCurr sStar =
        psiFunReal m (seq 1).sCurr - psiFunReal m sStar := by
      rw [klBregmanDivReal_eq_bregman hs1_cc hsStar_oo, hgrad_s, inner_zero_right, sub_zero]
    have hin1 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar)
        (A.toEuclideanLin (seq 1).θCurr) = 0 := by
      rw [PiLp.inner_apply]
      have hsum_y : ∑ i : Fin m, y i = (50 : ℝ) := sum_altLabels_two_mul 50
      have hsum_s : ∑ i : Fin m, sStar i = (50 : ℝ) := by
        simp only [sStar, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        norm_num
      have hin_eq : ∑ x : Fin m,
          @inner ℝ ℝ _ ((y - sStar) x) (A.toEuclideanLin (seq 1).θCurr x) =
          (seq 1).θCurr 0 * ∑ x : Fin m, (y x - sStar x) := by
        simp only [RCLike.inner_apply, conj_trivial, A, onesMatrix_toEuclideanLin, PiLp.sub_apply]
        rw [Finset.mul_sum]
      change ∑ x : Fin m, @inner ℝ ℝ _ ((y - sStar) x) (A.toEuclideanLin (seq 1).θCurr x) = 0
      rw [hin_eq, Finset.sum_sub_distrib, hsum_y, hsum_s, sub_self, mul_zero]
    rw [saddleLagrangian_def, saddleLagrangian_def, hin1, hkl]
    have hθ0_eq : A.toEuclideanLin θStar = 0 := by simp [θStar]
    rw [hθ0_eq, inner_zero_right]
    have hm_ne : (m : ℝ) ≠ 0 := by norm_num
    have hm_inv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_ne
    have hl1_eq : (m : ℝ) * elasticNetPenalty 1 lam (seq 1).θCurr = l1Norm (seq 1).θCurr := by
      rw [elasticNetPenalty_def]
      calc
        (m : ℝ) * (lam * (1 * l1Norm (seq 1).θCurr + (1 - 1) / 2 * ‖(seq 1).θCurr‖ ^ 2))
            = ((m : ℝ) * lam) * l1Norm (seq 1).θCurr := by ring
        _ = l1Norm (seq 1).θCurr := by rw [hlam1_val, one_mul]
    have hl0_eq : elasticNetPenalty 1 lam θStar = 0 := by
      rw [elasticNetPenalty_def, l1Norm_zero, norm_zero]; ring
    rw [hl0_eq]
    calc
      (m : ℝ) * (-(m : ℝ)⁻¹ * psiFunReal m sStar - (m : ℝ)⁻¹ * 0 +
            elasticNetPenalty 1 lam (seq 1).θCurr -
          (-(m : ℝ)⁻¹ * psiFunReal m (seq 1).sCurr - (m : ℝ)⁻¹ * 0 + 0))
          = ((m : ℝ) * (m : ℝ)⁻¹) * (psiFunReal m (seq 1).sCurr - psiFunReal m sStar) +
              (m : ℝ) * elasticNetPenalty 1 lam (seq 1).θCurr := by ring
      _ = l1Norm (seq 1).θCurr + (psiFunReal m (seq 1).sCurr - psiFunReal m sStar) := by
            rw [hm_inv, one_mul, hl1_eq]; ring
  have hl1_ge : (19 / 4 : ℝ) ≤ l1Norm (seq 1).θCurr := by
    rw [l1Norm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact le_trans (by linarith [htheta1_le]) (neg_le_abs ((seq 1).θCurr 0))
  have hkl_nn : 0 ≤ klBregmanDivReal m (seq 1).sCurr sStar := klBregmanDivReal_nonneg m _ _
  have hw0 : lassoWeight ρ0 σ0 τ0 0 = 1 := lassoWeight_zero ρ0 σ0 τ0
  rw [hrhs, hw0, mul_one, hgap_eq]
  linarith

/-- Counterexample showing that the quadratic rate expression
`paperLassoRatePoly` (`2_methodology.tex`, line 134):
$\frac{2\tau^{(0)}\|A\|_{\mathrm{op}}^2}{1 + 2\tau^{(0)}\|A\|_{\mathrm{op}}^2}k +
\frac{2\tau^{(0)}}{(1 + 2\tau^{(0)}\|A\|_{\mathrm{op}}^2)^2}k^2$
is strictly larger than the $N = 1$ ergodic weight $w_0 = 1$ and violates the $N = 1$
ergodic saddle-point inequality for $m = 2, n = 1$, $A = (1/10, 1/10)^T$, $y = (1, 0)^T$,
$\lambda = 1/20$, $\tau^{(0)} = 50$. -/
theorem counterexample_lasso_rate_formula :
    let m : ℕ := 2
    let n : ℕ := 1
    let A : Matrix (Fin m) (Fin n) ℝ := (1 / 10 : ℝ) • onesMatrix m
    let y := altLabels m
    let lam : ℝ := 1 / 20
    let ρ0 : ℝ := 1 / 2
    let τ0 : ℝ := (2 * matOpNorm A ^ 2)⁻¹
    let σ0 := lassoSigma0 m (matOpNorm A) τ0
    let θStar : EuclideanSpace ℝ (Fin n) := 0
    let sStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let θ0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
    let s0 : EuclideanSpace ℝ (Fin m) := sStar
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    matOpNorm A = 1 / 10 ∧
      τ0 = 50 ∧
      σ0 = 2 ∧
      lassoWeight ρ0 σ0 τ0 0 < paperLassoRatePoly (matOpNorm A) τ0 1 ∧
      (∀ i : Fin m, y i = 0 ∨ y i = 1) ∧
      IsSaddlePoint m n A y 1 lam θStar sStar ∧
      (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 <
        (m : ℝ) * paperLassoRatePoly (matOpNorm A) τ0 1 *
          (saddleLagrangian m n A y 1 lam (seq 1).θCurr sStar -
            saddleLagrangian m n A y 1 lam θStar (seq 1).sCurr) := by
  intro m n A y lam ρ0 τ0 σ0 θStar sStar θ0 s0 seq
  have hA_lin : ∀ θ : EuclideanSpace ℝ (Fin n), ∀ i : Fin m,
      A.toEuclideanLin θ i = (1 / 10 : ℝ) * θ 0 := fun θ i ↦ by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    simp [A, onesMatrix]
  have hAT_lin : ∀ v : EuclideanSpace ℝ (Fin m),
      Aᵀ.toEuclideanLin v 0 = (1 / 10 : ℝ) * ∑ i : Fin m, v i := fun v ↦ by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    simp [A, onesMatrix, ← Finset.mul_sum]
  have hopA : matOpNorm A = 1 / 10 := by
    rw [matOpNorm_def]
    have hrow : ∀ i : Fin m, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖₊ =
        (1 / 10 : ℝ≥0) := by
      intro i
      apply NNReal.coe_injective
      change ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖ = (1 / 10 : ℝ)
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hAij : A i 0 = 1 / 10 := by simp [A, onesMatrix]
      rw [hAij]
    have hsup : (Finset.univ : Finset (Fin m)).sup
        (fun i : Fin m ↦ ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖₊) = 1 / 10 :=
      le_antisymm (Finset.sup_le fun i _ ↦ (hrow i).le)
        ((hrow (0 : Fin m)).symm.le.trans
          (Finset.le_sup
            (f := fun i : Fin m ↦ ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖₊)
            (Finset.mem_univ (0 : Fin m))))
    rw [hsup]
    norm_num
  have hτ0_val : τ0 = 50 := by dsimp only [τ0]; rw [hopA]; norm_num
  have hσ0_val : σ0 = 2 := by
    rw [show σ0 = lassoSigma0 m (matOpNorm A) τ0 from rfl, lassoSigma0_def, hopA, hτ0_val]
    norm_num
  have hpp_val : paperLassoRatePoly (matOpNorm A) τ0 1 = 51 / 2 := by
    dsimp only [paperLassoRatePoly]; rw [hopA, hτ0_val]; norm_num
  have hw0 : lassoWeight ρ0 σ0 τ0 0 = 1 := lassoWeight_zero ρ0 σ0 τ0
  have hy : ∀ i : Fin m, y i = 0 ∨ y i = 1 := fun i ↦ altLabels_zero_or_one m i
  have hsum_y : ∑ i : Fin m, y i = (1 : ℝ) := by
    simpa [y, m] using sum_altLabels_two_mul 1
  have hsp : IsSaddlePoint m n A y 1 lam θStar sStar := by
    refine (isSaddlePoint_iff_optCond (by norm_num) A y (by norm_num) zero_le_one le_rfl
      θStar sStar).mpr ⟨?_, ?_⟩
    · have hzero : (m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) -
          (lam * (1 - 1)) • θStar = 0 := by
        ext j
        fin_cases j
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_self, mul_zero,
          zero_mul, sub_zero, PiLp.zero_apply]
        change (m : ℝ)⁻¹ * (Aᵀ.toEuclideanLin (y - sStar) 0) = 0
        rw [hAT_lin]
        have hd : ∑ i : Fin m, (y - sStar) i = 0 := by
          have hsum_s : ∑ i : Fin m, sStar i = (1 : ℝ) := by
            simp only [sStar, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            norm_num
          simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hsum_y, hsum_s, sub_self]
        rw [hd, mul_zero, mul_zero]
      rw [hzero]
      exact (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin n)))
        (Optimization.weightedL1 (lam * 1))).mpr fun θ ↦ by
        simp only [innerₗ_apply_apply]
        rw [inner_zero_right, add_zero]
        have hθs : θStar = 0 := rfl
        rw [hθs, Optimization.weightedL1_zero]
        exact Optimization.weightedL1_nonneg (by norm_num : 0 ≤ lam * 1) θ
    · intro i
      simp [sStar, θStar, Real.sigmoid_zero]
  have hs0_grad : gradPsi m s0 = 0 := by
    ext i
    rw [gradPsi_apply]
    have hs : s0 i = 1 / 2 := rfl
    rw [hs]
    norm_num
  have hseq1_s : (seq 1).sCurr = WithLp.toLp 2 (fun _ : Fin m ↦ Real.sigmoid (2 / 3 : ℝ)) := by
    dsimp only [seq]
    rw [lassoSeq_succ, lassoSeq_zero, lassoStepParams_zero, pdhgStep_sCurr]
    ext i
    rw [explicitDualNext_apply, explicitDualLogit_apply]
    simp only [sub_self, smul_zero, add_zero, hA_lin, θ0, hs0_grad, PiLp.zero_apply, hσ0_val]
    congr 1
    norm_num
  have hs1_lo : (5 / 8 : ℝ) ≤ Real.sigmoid (2 / 3 : ℝ) := sigmoid_two_thirds_lo
  have hs1_hi : Real.sigmoid (2 / 3 : ℝ) ≤ 9 / 13 := sigmoid_two_thirds_hi
  have hseq1_θ : (seq 1).θCurr =
      WithLp.toLp 2 (fun _ : Fin n ↦ 5 - 10 * (Real.sigmoid (2 / 3 : ℝ) - 1 / 2)) := by
    dsimp only [seq]
    rw [lassoSeq_succ, lassoSeq_zero, lassoStepParams_zero, pdhgStep_θCurr]
    change explicitPrimalNext m n A y ((m : ℝ) * lam) 0 τ0 θ0 (seq 1).sCurr = _
    rw [hseq1_s]
    ext j
    fin_cases j
    rw [explicitPrimalNext_def, EuclideanSpace.softThreshold_apply, PiLp.smul_apply,
      explicitPrimalPreThresh_def, PiLp.sub_apply, PiLp.smul_apply]
    change Real.softThreshold (((m : ℝ) * lam * τ0) / (1 + 0 * τ0))
      ((1 + 0 * τ0)⁻¹ * (θ0 0 - τ0 * (Aᵀ.toEuclideanLin
        ((WithLp.toLp 2 (fun _ : Fin m ↦ Real.sigmoid (2 / 3 : ℝ))) - y) 0))) =
      (WithLp.toLp 2 (fun _ : Fin n ↦ 5 - 10 * (Real.sigmoid (2 / 3 : ℝ) - 1 / 2))) 0
    rw [hAT_lin]
    have hlam1_val : (m : ℝ) * lam = 1 / 10 := by dsimp only [m, lam]; norm_num
    have hdiff : ∑ i : Fin m,
        ((WithLp.toLp 2 (fun _ : Fin m ↦ Real.sigmoid (2 / 3 : ℝ))) - y) i =
        2 * (Real.sigmoid (2 / 3 : ℝ) - 1 / 2) := by
      have h1 : ∑ i : Fin m, (WithLp.toLp 2 (fun _ : Fin m ↦ Real.sigmoid (2 / 3 : ℝ))) i =
          2 * Real.sigmoid (2 / 3 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, m]
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib, h1, hsum_y]
      ring
    rw [hdiff, hlam1_val, hτ0_val]
    simp only [zero_mul, add_zero, inv_one, one_mul, θ0]
    have hgt : (5 : ℝ) < 10 - 50 * ((1 / 10 : ℝ) * (2 * (Real.sigmoid (2 / 3 : ℝ) - 1 / 2))) := by
      linarith
    change Real.softThreshold ((1 / 10 * 50) / 1)
        (10 - 50 * ((1 / 10 : ℝ) * (2 * (Real.sigmoid (2 / 3 : ℝ) - 1 / 2)))) =
      5 - 10 * (Real.sigmoid (2 / 3 : ℝ) - 1 / 2)
    have h5 : (1 / 10 * 50 : ℝ) / 1 = 5 := by norm_num
    rw [h5, softThreshold_of_pos_gt (by norm_num) hgt]
    ring
  have hrhs : (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 = 1 := by
    have hnorm0 : ‖θStar - θ0‖ ^ 2 = 100 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [θStar, θ0]; norm_num
    have hkl0 : klBregmanDivReal m sStar s0 = 0 :=
      klBregmanDivReal_self (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    rw [hτ0_val, hnorm0, hkl0]; norm_num
  have hgap_eq : (m : ℝ) * (saddleLagrangian m n A y 1 lam (seq 1).θCurr sStar -
      saddleLagrangian m n A y 1 lam θStar (seq 1).sCurr) =
      (1 / 10 : ℝ) * l1Norm (seq 1).θCurr + klBregmanDivReal m (seq 1).sCurr sStar := by
    have hs1_oo : ∀ i : Fin m, (seq 1).sCurr i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by
      rw [hseq1_s]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    have hs1_cc : ∀ i : Fin m, (seq 1).sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (hs1_oo i)
    have hsStar_oo : ∀ i : Fin m, sStar i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦
      ⟨by norm_num, by norm_num⟩
    have hgrad_s : gradPsi m sStar = 0 := by
      ext i
      rw [gradPsi_apply]
      have hss : sStar i = 1 / 2 := rfl
      rw [hss]
      norm_num
    have hkl : klBregmanDivReal m (seq 1).sCurr sStar =
        psiFunReal m (seq 1).sCurr - psiFunReal m sStar := by
      rw [klBregmanDivReal_eq_bregman hs1_cc hsStar_oo, hgrad_s, inner_zero_right, sub_zero]
    have hin1 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar)
        (A.toEuclideanLin (seq 1).θCurr) = 0 := by
      rw [PiLp.inner_apply]
      have hsum_s : ∑ i : Fin m, sStar i = (1 : ℝ) := by
        simp only [sStar, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        norm_num
      have hin_eq : ∑ x : Fin m,
          @inner ℝ ℝ _ ((y - sStar) x) (A.toEuclideanLin (seq 1).θCurr x) =
          ((1 / 10 : ℝ) * (seq 1).θCurr 0) * ∑ x : Fin m, (y x - sStar x) := by
        simp only [RCLike.inner_apply, conj_trivial, hA_lin, PiLp.sub_apply]
        rw [Finset.mul_sum]
      change ∑ x : Fin m, @inner ℝ ℝ _ ((y - sStar) x) (A.toEuclideanLin (seq 1).θCurr x) = 0
      rw [hin_eq, Finset.sum_sub_distrib, hsum_y, hsum_s, sub_self, mul_zero]
    rw [saddleLagrangian_def, saddleLagrangian_def, hin1, hkl]
    have hθ0_eq : A.toEuclideanLin θStar = 0 := by simp [θStar]
    rw [hθ0_eq, inner_zero_right]
    have hm_inv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := by norm_num
    have hl1_eq : (m : ℝ) * elasticNetPenalty 1 lam (seq 1).θCurr =
        (1 / 10 : ℝ) * l1Norm (seq 1).θCurr := by
      rw [elasticNetPenalty_def]
      calc
        (m : ℝ) * (lam * (1 * l1Norm (seq 1).θCurr + (1 - 1) / 2 * ‖(seq 1).θCurr‖ ^ 2))
            = ((m : ℝ) * lam) * l1Norm (seq 1).θCurr := by ring
        _ = (1 / 10 : ℝ) * l1Norm (seq 1).θCurr := by dsimp only [m, lam]; norm_num
    have hl0_eq : elasticNetPenalty 1 lam θStar = 0 := by
      rw [elasticNetPenalty_def, l1Norm_zero, norm_zero]; ring
    rw [hl0_eq]
    calc
      (m : ℝ) * (-(m : ℝ)⁻¹ * psiFunReal m sStar - (m : ℝ)⁻¹ * 0 +
            elasticNetPenalty 1 lam (seq 1).θCurr -
          (-(m : ℝ)⁻¹ * psiFunReal m (seq 1).sCurr - (m : ℝ)⁻¹ * 0 + 0))
          = ((m : ℝ) * (m : ℝ)⁻¹) * (psiFunReal m (seq 1).sCurr - psiFunReal m sStar) +
              (m : ℝ) * elasticNetPenalty 1 lam (seq 1).θCurr := by ring
      _ = (1 / 10 : ℝ) * l1Norm (seq 1).θCurr +
            (psiFunReal m (seq 1).sCurr - psiFunReal m sStar) := by
          rw [hm_inv, one_mul, hl1_eq]; ring
  have hl1_ge : (3 : ℝ) ≤ l1Norm (seq 1).θCurr := by
    rw [l1Norm_def, hseq1_θ]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact le_trans (by linarith [hs1_hi]) (le_abs_self _)
  have hkl_nn : 0 ≤ klBregmanDivReal m (seq 1).sCurr sStar := klBregmanDivReal_nonneg m _ _
  refine ⟨hopA, hτ0_val, hσ0_val, ?_, hy, hsp, ?_⟩
  · rw [hw0, hpp_val]; norm_num
  · rw [hrhs, hpp_val]
    have hmul_assoc : (m : ℝ) * (51 / 2 : ℝ) * (saddleLagrangian m n A y 1 lam (seq 1).θCurr sStar -
          saddleLagrangian m n A y 1 lam θStar (seq 1).sCurr) =
        (51 / 2 : ℝ) * ((m : ℝ) * (saddleLagrangian m n A y 1 lam (seq 1).θCurr sStar -
          saddleLagrangian m n A y 1 lam θStar (seq 1).sCurr)) := by ring
    rw [hmul_assoc, hgap_eq]
    nlinarith [hl1_ge, hkl_nn]

end ErrataCounterexamples

end Papers.arxiv_2111_15426
