module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, Paata Ivanisvili,
   "Learning low-degree functions from a logarithmic number of random queries", arXiv:2109.10162
   (v1), https://arxiv.org/abs/2109.10162. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10162.EmpiricalWalsh

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Low-Degree Learning Theorems via Discrete Bohnenblust–Hille Fourier Growth

Formalizes the main learning-theoretic results from Section 1 and Section 2 (Equations (18)–(20),
Theorem 2, the Low-Degree Algorithm of Linial, Mansour, and Nisan, and Theorem 1) of Eskenazis and
Ivanisvili (`arXiv:2109.10162v3`), together with boundary counterexamples at $n = 1$ and $d = 1$
and an intended-domain non-vacuity witness.

## Main declarations

- `Papers.arxiv_2109_10162.rpow_two_div_sqrt_add_one_le`, `rpow_sqrt_two_add_one_le`,
  `one_add_three_div_le_exp_sub`, `technical_rpow_add_rpow_le`: technical exponent inequality
  $(d + 1)^{-d/(d+1)} + (2 + \sqrt{d + 1})^{2/(d+1)} \le (e^4 (d + 1))^{1/(d+1)}$ for $d \ge 1$.
- `Papers.arxiv_2109_10162.cubeExpect_thresholdHypothesis_opt_sub_sq_lt_of_sq_le`,
  `bhThresholdParam`, `bhThresholdLearner`,
  `bhThresholdLearner_cubeExpect_lt_prob_ge_of_sum_choose`: strict $L_2$-error bound $< \varepsilon$
  on $G_b$ and the Eq. (20) binomial-sum guarantee.
- `Papers.arxiv_2109_10162.sum_choose_le_sum_pow_div_factorial`,
  `sum_pow_div_factorial_le_exp_mul_div_pow`, `sum_choose_le_exp_mul_div_pow`: binomial sum bounds.
- `Papers.arxiv_2109_10162.bhThresholdLearner_cubeExpect_lt_prob_ge`,
  `exists_queryLearner_cubeExpect_lt_of_discreteBohnenblustHilleConst`,
  `not_log_sum_choose_reduction_at_dim_one`, `exists_unitBounded_degOne_queryLearner_fails_dim_one`:
  Bohnenblust–Hille logarithmic sample-complexity learning theorem ($n \ge 2$) and $n = 1$
  counterexample.
- `Papers.arxiv_2109_10162.lowDegreeLearner`, `cubeExpect_lowDegreeHypothesis_sub_sq`,
  `lowDegreeLearner_cubeExpect_lt_prob_ge_four`, `lowDegreeLearner_cubeExpect_lt_prob_ge`: the
  Low-Degree Algorithm and its $O(d n^d \varepsilon^{-1} \log(n/\delta))$ sample complexity.
- `Papers.arxiv_2109_10162.combinedQueryLearner`, `exists_queryLearner_cubeExpect_lt_min_bh`,
  `exists_const_queryLearner_cubeExpect_lt_min_exp_of_subexponential`,
  `exists_const_queryLearner_cubeExpect_lt_min_exp`,
  `exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ_of_subexponential`,
  `exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ`,
  `exp_subexponential_factor_at_deg_one`, `not_exists_const_bh_majorization_at_deg_one`: combined
  $\min$-sample-complexity learning theorem, reduction to subexponential Bohnenblust–Hille
  growth ($d \ge 2$), unconditional Theorem 1 via
  `BooleanFunction.defant_mastylo_perez_bohnenblustHille`, and $d = 1$ analysis.
- `Papers.arxiv_2109_10162.avgCoordTwo`, `nonvacuous_bhThresholdLearner_avgCoordTwo`: concrete
  intended-domain non-vacuity witness on $n = 2, d = 1$.

## Source correspondence

- `BH-learning.tex`: Section 1 and Section 2 (inequality \eqref{uto1}, Eq. (19)–(20), binomial
  sum bounds).

## Formalization Notes

1. **Boundary case $n = 1$ in Theorem 2**: At $n = 1, d = 1$, the reduction
   from Eq. (20) to Eq. (4) fails (`not_log_sum_choose_reduction_at_dim_one`), and for $N = 1$,
   $\varepsilon = 1/8$, $\delta = \exp(-1/(64 e^8)) \in (0, 1)$, every deterministic $1$-query
   sample-map algorithm fails with probability $1$ on a unit-bounded degree-$\le 1$ function
   (`exists_unitBounded_degOne_queryLearner_fails_dim_one`; randomized learners with internal coin
   flips are not ruled out at $n = 1$). Equation (20) holds for all $n \ge 1$ and Theorem 2 holds
   for all $n \ge 2$ (`bhThresholdLearner_cubeExpect_lt_prob_ge`).
2. **Boundary case $d = 1$ in Theorem 1**: In Eq. (3),
   $\exp(C d^{3/2} \sqrt{\log d}) = 1$ at $d = 1$ (`exp_subexponential_factor_at_deg_one`), so
   majorizing $e^8 d^2 (B_d^{\{\pm 1\}})^{2d}$ fails at $d = 1$
   (`not_exists_const_bh_majorization_at_deg_one`). Theorem 1 holds with $\sqrt{\log d}$ for all
   $2 \le d \le n$ (`exists_const_queryLearner_cubeExpect_lt_min_exp`), and for all $1 \le d \le n$
   ($n \ge 2$) with $\log(d + 1)$ (`exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2109_10162

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### Section 1: Technical Exponent Inequality and Convexity Chain (`\label{uto1}`, Eq. 18–19) -/

/-- Monotonicity step for the shifted radical base: for $d \ge 1$,
$\bigl(\frac{2}{\sqrt{d+1}} + 1\bigr)^{2/(d+1)} \le (\sqrt{2} + 1)^{2/(d+1)}$. -/
theorem rpow_two_div_sqrt_add_one_le {d : ℕ} (hd : 1 ≤ d) :
    (2 / Real.sqrt ((d : ℝ) + 1) + 1) ^ (2 / ((d : ℝ) + 1)) ≤
      (Real.sqrt 2 + 1) ^ (2 / ((d : ℝ) + 1)) := by
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hdiv_le : 2 / Real.sqrt ((d : ℝ) + 1) ≤ Real.sqrt 2 := by
    calc 2 / Real.sqrt ((d : ℝ) + 1)
        ≤ 2 / Real.sqrt 2 :=
          div_le_div_of_nonneg_left zero_le_two hsqrt2_pos (Real.sqrt_le_sqrt (by linarith))
      _ = Real.sqrt 2 := by rw [div_eq_iff hsqrt2_pos.ne', Real.mul_self_sqrt zero_le_two]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)

/-- Convexity secant bound on $[0, 1]$: for $d \ge 1$,
$(\sqrt{2} + 1)^{2/(d+1)} \le 1 + \frac{3}{d + 1}$. -/
theorem rpow_sqrt_two_add_one_le {d : ℕ} (hd : 1 ≤ d) :
    (Real.sqrt 2 + 1) ^ (2 / ((d : ℝ) + 1)) ≤ 1 + 3 / ((d : ℝ) + 1) := by
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set t : ℝ := 2 / ((d : ℝ) + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one hd1_pos]; linarith
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hrpow_le : (Real.sqrt 2 + 1) ^ t ≤ (5 / 2 : ℝ) ^ t :=
    Real.rpow_le_rpow (by positivity) (by linarith) ht0
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - t) (w₂ := t)
    (p₁ := (1 : ℝ)) (p₂ := (5 / 2 : ℝ)) (sub_nonneg.mpr ht1) ht0 zero_le_one (by norm_num)
    (sub_add_cancel 1 t)
  rw [Real.one_rpow, one_mul] at hgm
  have hrhs : (1 - t) * 1 + t * (5 / 2 : ℝ) = 1 + 3 / ((d : ℝ) + 1) := by dsimp [t]; ring
  linarith

/-- Linear-to-exponential lower bound: for all $d \in \mathbb{N}$,
$1 + \frac{3}{d + 1} \le \exp\bigl(\frac{4}{d + 1}\bigr) - \frac{1}{d + 1}$. -/
theorem one_add_three_div_le_exp_sub (d : ℕ) :
    1 + 3 / ((d : ℝ) + 1) ≤ Real.exp (4 / ((d : ℝ) + 1)) - 1 / ((d : ℝ) + 1) := by
  have hsplit : 4 / ((d : ℝ) + 1) + 1 - 1 / ((d : ℝ) + 1) = 1 + 3 / ((d : ℝ) + 1) := by ring
  linarith [Real.add_one_le_exp (4 / ((d : ℝ) + 1))]

/-- Combined fractional-power exponential bound: for $d \ge 1$,
$\bigl(\frac{2}{\sqrt{d+1}} + 1\bigr)^{2/(d+1)} \le \exp\bigl(\frac{4}{d+1}\bigr) -
\frac{1}{d+1}$. -/
theorem rpow_two_div_sqrt_add_one_le_exp_sub {d : ℕ} (hd : 1 ≤ d) :
    (2 / Real.sqrt ((d : ℝ) + 1) + 1) ^ (2 / ((d : ℝ) + 1)) ≤
      Real.exp (4 / ((d : ℝ) + 1)) - 1 / ((d : ℝ) + 1) :=
  (rpow_two_div_sqrt_add_one_le hd).trans
    ((rpow_sqrt_two_add_one_le hd).trans (one_add_three_div_le_exp_sub d))

/-- Technical exponent sum inequality: for every $d \ge 1$,
$(d + 1)^{-d/(d+1)} + (2 + \sqrt{d + 1})^{2/(d+1)} \le (e^4 (d + 1))^{1/(d+1)}$. -/
theorem technical_rpow_add_rpow_le {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) + 1) ^ (-(d : ℝ) / ((d : ℝ) + 1)) +
        (2 + Real.sqrt ((d : ℝ) + 1)) ^ (2 / ((d : ℝ) + 1)) ≤
      (Real.exp 4 * ((d : ℝ) + 1)) ^ (1 / ((d : ℝ) + 1)) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr hd1_pos
  have hterm1 : ((d : ℝ) + 1) ^ (-(d : ℝ) / ((d : ℝ) + 1)) =
      ((d : ℝ) + 1) ^ (1 / ((d : ℝ) + 1)) * (1 / ((d : ℝ) + 1)) := by
    have hexp_eq : -(d : ℝ) / ((d : ℝ) + 1) = 1 / ((d : ℝ) + 1) + (-1 : ℝ) := by
      have hne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'; field_simp; ring
    rw [hexp_eq, Real.rpow_add hd1_pos, Real.rpow_neg_one, one_div]
  have hterm2 : (2 + Real.sqrt ((d : ℝ) + 1)) ^ (2 / ((d : ℝ) + 1)) =
      ((d : ℝ) + 1) ^ (1 / ((d : ℝ) + 1)) *
        (2 / Real.sqrt ((d : ℝ) + 1) + 1) ^ (2 / ((d : ℝ) + 1)) := by
    have hmul : 2 + Real.sqrt ((d : ℝ) + 1) =
        Real.sqrt ((d : ℝ) + 1) * (2 / Real.sqrt ((d : ℝ) + 1) + 1) := by
      have hne : Real.sqrt ((d : ℝ) + 1) ≠ 0 := hsqrt_pos.ne'; field_simp
    have hsqrt_rpow : (Real.sqrt ((d : ℝ) + 1)) ^ (2 / ((d : ℝ) + 1)) =
        ((d : ℝ) + 1) ^ (1 / ((d : ℝ) + 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd1_pos.le]; congr 1; ring
    rw [hmul, Real.mul_rpow hsqrt_pos.le (by positivity), hsqrt_rpow]
  have hrhs : (Real.exp 4 * ((d : ℝ) + 1)) ^ (1 / ((d : ℝ) + 1)) =
      ((d : ℝ) + 1) ^ (1 / ((d : ℝ) + 1)) * Real.exp (4 / ((d : ℝ) + 1)) := by
    rw [Real.mul_rpow (Real.exp_pos 4).le hd1_pos.le, mul_comm, ← Real.exp_mul]; congr 2; ring
  rw [hterm1, hterm2, hrhs, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hd1_pos.le _)
  linarith [rpow_two_div_sqrt_add_one_le_exp_sub hd]

/-- Simplified $L_2$-error bound at optimal threshold $a = b(1 + \sqrt{d + 1})$ on the event $G_b$:
$\|h_{b(1+\sqrt{d+1}), b} - f\|_{L_2}^2 \le
(B_d^{\{\pm 1\}})^{2d/(d+1)} b^{2/(d+1)} (e^4 (d + 1))^{1/(d+1)}$. -/
theorem cubeExpect_thresholdHypothesis_opt_sub_sq_le_exp_four {n N : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {b : ℝ} (hb : 0 < b) {f : (Fin n → Bool) → ℝ}
    (hf_deg : BooleanFunction.HasFourierDegreeLE d f) (hf : IsUnitBounded f)
    {X : SampleCube n N} (hX : X ∈ goodWalshEvent d b f) :
    BooleanFunction.cubeExpect
        (fun x ↦ (thresholdHypothesis d (b * (1 + Real.sqrt ((d : ℝ) + 1))) f X x - f x) ^ 2) ≤
      (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
        b ^ (2 / ((d : ℝ) + 1)) * (Real.exp 4 * ((d : ℝ) + 1)) ^ (1 / ((d : ℝ) + 1)) := by
  have hB_pos := BooleanFunction.discreteBohnenblustHilleConst_pos hd
  refine (cubeExpect_thresholdHypothesis_opt_sub_sq_le hd hb hf_deg hf hX).trans ?_
  exact mul_le_mul_of_nonneg_left (technical_rpow_add_rpow_le hd)
    (mul_nonneg (Real.rpow_nonneg hB_pos.le _) (Real.rpow_nonneg hb.le _))

/-! ### Section 2: Strict $L_2$-Error Bound and Eq. (20) Exact Binomial-Sum Guarantee -/

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

/-- When $b^2 \le e^{-5} d^{-1} \varepsilon^{d+1} (B_d^{\{\pm 1\}})^{-2d}$ with $d \ge 1$ and
$\varepsilon > 0$, on the event $G_b$ one has the strict $L_2$-error bound
$\|h_{b(1+\sqrt{d+1}), b} - f\|_{L_2}^2 < \varepsilon$. -/
theorem cubeExpect_thresholdHypothesis_opt_sub_sq_lt_of_sq_le {n N : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hb_sq : b ^ 2 ≤ Real.exp (-5) * (d : ℝ)⁻¹ * ε ^ (d + 1) /
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d))
    {f : (Fin n → Bool) → ℝ} (hf_deg : BooleanFunction.HasFourierDegreeLE d f)
    (hf : IsUnitBounded f) {X : SampleCube n N} (hX : X ∈ goodWalshEvent d b f) :
    BooleanFunction.cubeExpect
        (fun x ↦ (thresholdHypothesis d (b * (1 + Real.sqrt ((d : ℝ) + 1))) f X x - f x) ^ 2) <
      ε := by
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hexp_pos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  have hB_pos := BooleanFunction.discreteBohnenblustHilleConst_pos hd
  have hB2d_pos := pow_pos hB_pos (2 * d)
  have hcombine :
      (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
          b ^ (2 / ((d : ℝ) + 1)) * (Real.exp 4 * ((d : ℝ) + 1)) ^ (1 / ((d : ℝ) + 1)) =
        ((BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) * b ^ 2 *
          (Real.exp 4 * ((d : ℝ) + 1))) ^ (1 / ((d : ℝ) + 1)) := by
    have h1 : (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d =
        ((BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)) ^ (1 / ((d : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, TauCeti.bhExponent_def]
      congr 1; push_cast; ring
    have h2 : b ^ (2 / ((d : ℝ) + 1)) = (b ^ 2) ^ (1 / ((d : ℝ) + 1)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hb.le]; congr 1; ring
    rw [h1, h2, ← Real.mul_rpow hB2d_pos.le (sq_nonneg b),
      ← Real.mul_rpow (mul_nonneg hB2d_pos.le (sq_nonneg b)) (by positivity)]
  have hbase_le :
      (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) * b ^ 2 *
          (Real.exp 4 * ((d : ℝ) + 1)) ≤
        (Real.exp (-1) * (((d : ℝ) + 1) / (d : ℝ))) * ε ^ (d + 1) := by
    have hmul1 : (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) * b ^ 2 ≤
        Real.exp (-5) * (d : ℝ)⁻¹ * ε ^ (d + 1) := by rwa [le_div_iff₀' hB2d_pos] at hb_sq
    calc (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) * b ^ 2 *
            (Real.exp 4 * ((d : ℝ) + 1))
        ≤ (Real.exp (-5) * (d : ℝ)⁻¹ * ε ^ (d + 1)) * (Real.exp 4 * ((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hmul1 (by positivity)
      _ = (Real.exp (-5) * Real.exp 4) * (((d : ℝ) + 1) / (d : ℝ)) * ε ^ (d + 1) := by ring
      _ = (Real.exp (-1) * (((d : ℝ) + 1) / (d : ℝ))) * ε ^ (d + 1) := by
          rw [← Real.exp_add]; norm_num
  have hfactor_lt_one : Real.exp (-1) * (((d : ℝ) + 1) / (d : ℝ)) < 1 := by
    have hratio_le : ((d : ℝ) + 1) / (d : ℝ) ≤ 2 := by rw [div_le_iff₀ hd_pos]; linarith
    calc Real.exp (-1) * (((d : ℝ) + 1) / (d : ℝ))
        ≤ Real.exp (-1) * 2 := mul_le_mul_of_nonneg_left hratio_le (Real.exp_pos (-1)).le
      _ < Real.exp (-1) * Real.exp 1 := mul_lt_mul_of_pos_left two_lt_exp_one (Real.exp_pos (-1))
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hbase_lt := hbase_le.trans_lt
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hfactor_lt_one (pow_pos hε (d + 1)))
  have hrpow_lt :
      ((BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) * b ^ 2 *
          (Real.exp 4 * ((d : ℝ) + 1))) ^ (1 / ((d : ℝ) + 1)) < ε := by
    calc ((BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) * b ^ 2 *
            (Real.exp 4 * ((d : ℝ) + 1))) ^ (1 / ((d : ℝ) + 1))
        < (ε ^ (d + 1)) ^ (1 / ((d : ℝ) + 1)) := Real.rpow_lt_rpow (by positivity) hbase_lt hexp_pos
      _ = ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
          push_cast; rw [mul_one_div_cancel hd1_pos.ne', Real.rpow_one]
  refine (cubeExpect_thresholdHypothesis_opt_sub_sq_le_exp_four hd hb hf_deg hf hX).trans_lt ?_
  rwa [hcombine]

/-- The canonical threshold scale parameter
$b_{d,\varepsilon} := \sqrt{e^{-5} d^{-1} \varepsilon^{d+1} (B_d^{\{\pm 1\}})^{-2d}}$
for Bohnenblust–Hille Fourier thresholding. -/
def bhThresholdParam (d : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (Real.exp (-5) * (d : ℝ)⁻¹ * ε ^ (d + 1) /
    (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d))

lemma bhThresholdParam_def (d : ℕ) (ε : ℝ) :
    bhThresholdParam d ε =
      Real.sqrt (Real.exp (-5) * (d : ℝ)⁻¹ * ε ^ (d + 1) /
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)) := rfl

lemma bhThresholdParam_pos {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    0 < bhThresholdParam d ε := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hB_pos := BooleanFunction.discreteBohnenblustHilleConst_pos hd
  rw [bhThresholdParam_def]; exact Real.sqrt_pos.mpr (by positivity)

lemma bhThresholdParam_sq {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    (bhThresholdParam d ε) ^ 2 =
      Real.exp (-5) * (d : ℝ)⁻¹ * ε ^ (d + 1) /
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) := by
  have hB_pos := BooleanFunction.discreteBohnenblustHilleConst_pos hd
  rw [bhThresholdParam_def, Real.sq_sqrt (by positivity)]

/-- The explicit query-based Bohnenblust–Hille thresholded Fourier learner
$q \mapsto h_{b(1+\sqrt{d+1}), b}$ of degree $d$ at scale $b$. -/
def bhThresholdLearner {n N : ℕ} (d : ℕ) (b : ℝ)
    (q : Fin N → (Fin n → Bool) × ℝ) (x : Fin n → Bool) : ℝ :=
  thresholdHypothesisFromQueries d (b * (1 + Real.sqrt ((d : ℝ) + 1))) q x

lemma bhThresholdLearner_def {n N : ℕ} (d : ℕ) (b : ℝ)
    (q : Fin N → (Fin n → Bool) × ℝ) (x : Fin n → Bool) :
    bhThresholdLearner d b q x =
      thresholdHypothesisFromQueries d (b * (1 + Real.sqrt ((d : ℝ) + 1))) q x := rfl

@[simp, grind =]
theorem bhThresholdLearner_querySample {n N : ℕ} (d : ℕ) (b : ℝ)
    (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) :
    bhThresholdLearner d b (querySample f X) =
      thresholdHypothesis d (b * (1 + Real.sqrt ((d : ℝ) + 1))) f X := rfl

/-- Exact binomial-sum learning guarantee (valid for all $n \in \mathbb{N}$ and $d \ge 1$):
whenever $\varepsilon > 0$, $\delta \in (0, 1)$, and
$N \ge \frac{e^6 d (B_d^{\{\pm 1\}})^{2d}}{\varepsilon^{d+1}}
\log\bigl(\frac{2}{\delta} \sum_{k=0}^d \binom{n}{k}\bigr)$,
the learner `bhThresholdLearner d (bhThresholdParam d ε)` achieves
$\|h - f\|_{L_2}^2 < \varepsilon$ with probability at least $1 - \delta$. -/
theorem bhThresholdLearner_cubeExpect_lt_prob_ge_of_sum_choose {n N d : ℕ} (hd : 1 ≤ d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    {f : (Fin n → Bool) → ℝ} (hf_deg : BooleanFunction.HasFourierDegreeLE d f)
    (hf : IsUnitBounded f)
    (hN : (Real.exp 6 * (d : ℝ) *
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) / ε ^ (d + 1)) *
      Real.log ((2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) ≤ (N : ℝ)) :
    1 - δ ≤ (sampleMeasure n N).real
      {X : SampleCube n N |
        BooleanFunction.cubeExpect
          (fun x ↦ (bhThresholdLearner d (bhThresholdParam d ε) (querySample f X) x - f x) ^ 2) <
            ε} := by
  set b := bhThresholdParam d ε
  have hb_pos : 0 < b := bhThresholdParam_pos hd hε
  have hb_sq := bhThresholdParam_sq hd hε.le
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hB_pos := BooleanFunction.discreteBohnenblustHilleConst_pos hd
  have h2_div_b2_le : 2 / b ^ 2 ≤
      Real.exp 6 * (d : ℝ) *
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) / ε ^ (d + 1) := by
    have h2_div_eq : 2 / b ^ 2 = (2 * Real.exp 5) * (d : ℝ) *
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) / ε ^ (d + 1) := by
      rw [hb_sq, Real.exp_neg]
      have := hd_pos.ne'; have := (pow_pos hε (d + 1)).ne'
      have := (pow_pos hB_pos (2 * d)).ne'; have := (Real.exp_pos 5).ne'; field_simp
    have h2e5_le : 2 * Real.exp 5 ≤ Real.exp 6 := by
      calc 2 * Real.exp 5 ≤ Real.exp 1 * Real.exp 5 :=
            mul_le_mul_of_nonneg_right two_lt_exp_one.le (Real.exp_pos 5).le
        _ = Real.exp 6 := by rw [← Real.exp_add]; norm_num
    rw [h2_div_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2e5_le hd_pos.le) (by positivity)
  have hlog_nonneg : 0 ≤ Real.log ((2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by rw [one_le_div hδ]; linarith)
      (one_le_sum_choose n d))
  have hN_log := (mul_le_mul_of_nonneg_right h2_div_b2_le hlog_nonneg).trans hN
  refine (measureReal_goodWalshEvent_ge_one_sub_delta d hf hb_pos hδ hN_log).trans
    (measureReal_mono fun X hX ↦ ?_)
  simp only [Set.mem_ofPred_eq, bhThresholdLearner_querySample]
  exact cubeExpect_thresholdHypothesis_opt_sub_sq_lt_of_sq_le hd hb_pos hε hb_sq.le hf_deg hf hX

/-! ### Section 3: Binomial Sum Upper Bounds -/

private lemma nat_choose_mul_factorial_le_pow :
    ∀ (k n : ℕ), n.choose k * k.factorial ≤ n ^ k
  | 0, _ => by simp
  | k + 1, 0 => by simp
  | k + 1, n + 1 => by
      have h1 : (n + 1).choose (k + 1) * (k + 1).factorial = (n + 1) * (n.choose k * k.factorial) :=
        calc (n + 1).choose (k + 1) * (k + 1).factorial
            = ((n + 1).choose (k + 1) * (k + 1)) * k.factorial := by
              rw [Nat.factorial_succ, ← mul_assoc]
          _ = ((n + 1) * n.choose k) * k.factorial := by rw [← Nat.add_one_mul_choose_eq]
          _ = (n + 1) * (n.choose k * k.factorial) := mul_assoc _ _ _
      rw [h1, Nat.pow_succ']
      exact Nat.mul_le_mul_left (n + 1)
        ((nat_choose_mul_factorial_le_pow k n).trans (Nat.pow_le_pow_left (Nat.le_succ n) k))

/-- For all $n, k \in \mathbb{N}$, $\binom{n}{k} \le \frac{n^k}{k!}$. -/
theorem choose_le_pow_div_factorial (n k : ℕ) :
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  exact_mod_cast nat_choose_mul_factorial_le_pow k n

/-- First binomial sum estimate:
$\sum_{k=0}^d \binom{n}{k} \le \sum_{k=0}^d \frac{n^k}{k!}$. -/
theorem sum_choose_le_sum_pow_div_factorial (n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) ≤
      ∑ k ∈ Finset.range (d + 1), (n : ℝ) ^ k / (k.factorial : ℝ) :=
  Finset.sum_le_sum fun k _ ↦ choose_le_pow_div_factorial n k

/-- Second binomial sum estimate: for $1 \le d \le n$,
$\sum_{k=0}^d \frac{n^k}{k!} \le \bigl(\frac{e n}{d}\bigr)^d$. -/
theorem sum_pow_div_factorial_le_exp_mul_div_pow {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ∑ k ∈ Finset.range (d + 1), (n : ℝ) ^ k / (k.factorial : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hnd1 : 1 ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdn)
  have hsum_le : ∑ k ∈ Finset.range (d + 1), (n : ℝ) ^ k / (k.factorial : ℝ) ≤
      (∑ k ∈ Finset.range (d + 1), (d : ℝ) ^ k / (k.factorial : ℝ)) *
        ((n : ℝ) / (d : ℝ)) ^ d := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hterm_eq : (n : ℝ) ^ k / (k.factorial : ℝ) =
        ((d : ℝ) ^ k / (k.factorial : ℝ)) * ((n : ℝ) / (d : ℝ)) ^ k := by
      have := pow_ne_zero k hd_pos.ne'
      have := Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero k)
      rw [div_pow]; field_simp
    rw [hterm_eq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnd1 hkd) (by positivity)
  have hexp_sum : ∑ k ∈ Finset.range (d + 1), (d : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 ^ d := by
    simpa only [← Real.exp_nat_mul, mul_one] using Real.sum_le_exp_of_nonneg hd_pos.le (d + 1)
  refine hsum_le.trans ?_; rw [mul_div_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right hexp_sum (by positivity)

/-- Combined binomial sum estimate: for $1 \le d \le n$,
$\sum_{k=0}^d \binom{n}{k} \le \bigl(\frac{e n}{d}\bigr)^d$. -/
theorem sum_choose_le_exp_mul_div_pow {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d :=
  (sum_choose_le_sum_pow_div_factorial n d).trans (sum_pow_div_factorial_le_exp_mul_div_pow hd hdn)

/-! ### Section 4: Bohnenblust–Hille Learning Theorem and $n = 1$ Boundary -/

private lemma one_le_two_mul_log_two : (1 : ℝ) ≤ 2 * Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (1 / 2 : ℝ))
    have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_half_le
  linarith

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := two_lt_exp_one.le
  calc (4 : ℝ) = 2 * 2 := by norm_num
    _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 zero_le_two (Real.exp_pos 1).le
    _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num

/-- Logarithmic binomial-sum bound for $n \ge 2$, $1 \le d \le n$, and $\delta \in (0, 1)$:
$\log\bigl(\frac{2}{\delta} \sum_{k=0}^d \binom{n}{k}\bigr) \le e^2 d \log(n / \delta)$. -/
theorem log_two_div_mul_sum_choose_le {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Real.log ((2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) ≤
      Real.exp 2 * (d : ℝ) * Real.log ((n : ℝ) / δ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2_le_nd : 2 ≤ (n : ℝ) / δ :=
    (by linarith : (2 : ℝ) ≤ (n : ℝ) / 1).trans (div_le_div_of_nonneg_left hn_pos.le hδ hδ1.le)
  have hlog2_le : Real.log 2 ≤ Real.log ((n : ℝ) / δ) := Real.log_le_log two_pos h2_le_nd
  have h1_le_log : 1 ≤ 2 * Real.log ((n : ℝ) / δ) := one_le_two_mul_log_two.trans (by linarith)
  have hlog_nd_pos : 0 < Real.log ((n : ℝ) / δ) := by linarith
  have hnd_div : (n : ℝ) / (d : ℝ) ≤ (n : ℝ) / δ :=
    div_le_div_of_nonneg_left hn_pos.le hδ (hδ1.le.trans hdR)
  have hprod_le : (2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) ≤
      Real.exp (d : ℝ) * ((n : ℝ) / δ) ^ (d + 1) := by
    have hchoose := sum_choose_le_exp_mul_div_pow hd hdn
    have hpow : (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d ≤ Real.exp (d : ℝ) * ((n : ℝ) / δ) ^ d := by
      calc (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d
          = (Real.exp 1 * ((n : ℝ) / (d : ℝ))) ^ d := by rw [mul_div_assoc]
        _ ≤ (Real.exp 1 * ((n : ℝ) / δ)) ^ d :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnd_div (Real.exp_pos 1).le) d
        _ = Real.exp (d : ℝ) * ((n : ℝ) / δ) ^ d := by rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    calc (2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)
        ≤ ((n : ℝ) / δ) * (Real.exp (d : ℝ) * ((n : ℝ) / δ) ^ d) :=
          mul_le_mul (div_le_div_of_nonneg_right hnR hδ.le) (hchoose.trans hpow)
            (Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _) (by positivity)
      _ = Real.exp (d : ℝ) * ((n : ℝ) / δ) ^ (d + 1) := by rw [pow_succ', mul_left_comm]
  have hM_pos : 0 < (2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) := by
    have h1 := one_le_sum_choose n d; positivity
  have hlog_le1 : Real.log ((2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) ≤
      (d : ℝ) + ((d : ℝ) + 1) * Real.log ((n : ℝ) / δ) := by
    calc Real.log ((2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ))
        ≤ Real.log (Real.exp (d : ℝ) * ((n : ℝ) / δ) ^ (d + 1)) := Real.log_le_log hM_pos hprod_le
      _ = (d : ℝ) + ((d : ℝ) + 1) * Real.log ((n : ℝ) / δ) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
            Real.log_pow, Nat.cast_add, Nat.cast_one]
  calc Real.log ((2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ))
      ≤ (d : ℝ) + ((d : ℝ) + 1) * Real.log ((n : ℝ) / δ) := hlog_le1
    _ ≤ (d : ℝ) * (2 * Real.log ((n : ℝ) / δ)) + (2 * (d : ℝ)) * Real.log ((n : ℝ) / δ) := by
        have h1 := le_mul_of_one_le_right hd_pos.le h1_le_log
        have h2 := mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) + 1 ≤ 2 * (d : ℝ))
          hlog_nd_pos.le
        linarith
    _ = 4 * (d : ℝ) * Real.log ((n : ℝ) / δ) := by ring
    _ ≤ Real.exp 2 * (d : ℝ) * Real.log ((n : ℝ) / δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right four_le_exp_two hd_pos.le)
          hlog_nd_pos.le

/-- **Bohnenblust–Hille Logarithmic Sample-Complexity Learning Guarantee** (explicit learner form):
for $n \ge 2$, $1 \le d \le n$, $\varepsilon > 0$, $\delta \in (0, 1)$, and any unit-bounded
function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to [-1, 1]$ of degree at most $d$, if
$N \ge \frac{e^8 d^2}{\varepsilon^{d+1}} (B_d^{\{\pm 1\}})^{2d} \log(n / \delta)$, then the
query learner `bhThresholdLearner d (bhThresholdParam d ε)` satisfies
$\|h - f\|_{L_2}^2 < \varepsilon$ with probability at least $1 - \delta$. -/
theorem bhThresholdLearner_cubeExpect_lt_prob_ge {n N d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hdn : d ≤ n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    {f : (Fin n → Bool) → ℝ} (hf_deg : BooleanFunction.HasFourierDegreeLE d f)
    (hf : IsUnitBounded f)
    (hN : (Real.exp 8 * (d : ℝ) ^ 2 / ε ^ (d + 1)) *
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) *
        Real.log ((n : ℝ) / δ) ≤ (N : ℝ)) :
    1 - δ ≤ (sampleMeasure n N).real
      {X : SampleCube n N |
        BooleanFunction.cubeExpect
          (fun x ↦ (bhThresholdLearner d (bhThresholdParam d ε) (querySample f X) x - f x) ^ 2) <
            ε} := by
  refine bhThresholdLearner_cubeExpect_lt_prob_ge_of_sum_choose hd hε hδ hδ1 hf_deg hf ?_
  have hlog := log_two_div_mul_sum_choose_le hn hd hdn hδ hδ1
  have hB_pos := BooleanFunction.discreteBohnenblustHilleConst_pos hd
  calc (Real.exp 6 * (d : ℝ) *
          (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) / ε ^ (d + 1)) *
          Real.log ((2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ))
      ≤ (Real.exp 6 * (d : ℝ) *
          (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) / ε ^ (d + 1)) *
          (Real.exp 2 * (d : ℝ) * Real.log ((n : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ((Real.exp 6 * Real.exp 2) * (d : ℝ) ^ 2 / ε ^ (d + 1)) *
          (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) *
          Real.log ((n : ℝ) / δ) := by ring
    _ = (Real.exp 8 * (d : ℝ) ^ 2 / ε ^ (d + 1)) *
          (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) *
          Real.log ((n : ℝ) / δ) := by rw [← Real.exp_add]; norm_num
    _ ≤ (N : ℝ) := hN

/-- Existential query-learner form of `bhThresholdLearner_cubeExpect_lt_prob_ge`. -/
theorem exists_queryLearner_cubeExpect_lt_of_discreteBohnenblustHilleConst {n N d : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hN : (Real.exp 8 * (d : ℝ) ^ 2 / ε ^ (d + 1)) *
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) *
        Real.log ((n : ℝ) / δ) ≤ (N : ℝ)) :
    ∃ alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
      ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE d f → IsUnitBounded f →
        1 - δ ≤ (sampleMeasure n N).real
          {X : SampleCube n N |
            BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε} :=
  ⟨bhThresholdLearner d (bhThresholdParam d ε), fun _f hf_deg hf ↦
    bhThresholdLearner_cubeExpect_lt_prob_ge hn hd hdn hε hδ hδ1 hf_deg hf hN⟩

/-- Boundary analysis at $n = 1, d = 1$: the algebraic reduction
$e^6 d \log\bigl(\frac{2}{\delta} \sum_{k=0}^d \binom{n}{k}\bigr) \le e^8 d^2 \log(n / \delta)$
fails at $n = 1, d = 1$ for $\delta = \exp(-e^{-2}) \in (0, 1)$. -/
theorem not_log_sum_choose_reduction_at_dim_one :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp 8 * (1 : ℝ) ^ 2 * Real.log ((1 : ℝ) / δ) <
        Real.exp 6 * (1 : ℝ) *
          Real.log ((2 / δ) * ∑ k ∈ Finset.range (1 + 1), ((1 : ℕ).choose k : ℝ)) := by
  refine ⟨Real.exp (-Real.exp (-2)), ⟨Real.exp_pos _, ?_⟩, ?_⟩
  · rw [Real.exp_lt_one_iff, neg_lt_zero]; exact Real.exp_pos (-2)
  · have hsum : (∑ k ∈ Finset.range (1 + 1), ((1 : ℕ).choose k : ℝ)) = 2 := by
      simp [Finset.sum_range_succ]; norm_num
    have h1 : Real.exp 8 * (1 : ℝ) ^ 2 * Real.log ((1 : ℝ) / Real.exp (-Real.exp (-2))) =
        Real.exp 6 := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, one_pow, mul_one, ← Real.exp_add]
      norm_num
    have harg :
        (2 / Real.exp (-Real.exp (-2))) * 2 = (2 : ℝ) ^ (2 : ℕ) * Real.exp (Real.exp (-2)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]; ring
    have hlog_eq :
        Real.log ((2 / Real.exp (-Real.exp (-2))) * 2) = 2 * Real.log 2 + Real.exp (-2) := by
      rw [harg, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_pow,
        Nat.cast_ofNat, Real.log_exp]
    have h1_lt_log : (1 : ℝ) < Real.log ((2 / Real.exp (-Real.exp (-2))) * 2) := by
      linarith [one_le_two_mul_log_two, Real.exp_pos (-2)]
    rw [hsum, h1, mul_one]
    simpa only [mul_one] using mul_lt_mul_of_pos_left h1_lt_log (Real.exp_pos 6)

private lemma exists_grid_avoiding_two (u v : ℝ) :
    ∃ c ∈ Set.Icc (-1 : ℝ) 1, 1 / 2 ≤ |u - c| ∧ 1 / 2 ≤ |v - c| := by
  by_cases h1 : 1 / 2 ≤ |u - (-1)| ∧ 1 / 2 ≤ |v - (-1)|
  · exact ⟨-1, by norm_num, h1⟩
  · by_cases h2 : 1 / 2 ≤ |u - 0| ∧ 1 / 2 ≤ |v - 0|
    · exact ⟨0, by norm_num, h2⟩
    · refine ⟨1, by norm_num, ?_⟩
      rw [not_and_or] at h1 h2; push Not at h1 h2
      have hu : u < 1 / 2 := by
        rcases h1 with h1u | h1v <;> rcases h2 with h2u | h2v <;>
          first | linarith [(abs_lt.mp h1u).2] | linarith [(abs_lt.mp h2u).2] |
            linarith [(abs_lt.mp h1v).2, (abs_lt.mp h2v).1]
      have hv : v < 1 / 2 := by
        rcases h1 with h1u | h1v <;> rcases h2 with h2u | h2v <;>
          first | linarith [(abs_lt.mp h1v).2] | linarith [(abs_lt.mp h2v).2] |
            linarith [(abs_lt.mp h1u).2, (abs_lt.mp h2u).1]
      exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
        by rw [abs_of_neg (by linarith)]; linarith⟩

/-- **Boundary Counterexample at $n = 1, d = 1$**:
at $n = 1, d = 1, N = 1, \varepsilon = 1/8 \in (0, 1)$, and
$\delta = \exp(-1/(64 e^8)) \in (0, 1)$, the sample-complexity condition
$N \ge \frac{e^8 d^2}{\varepsilon^{d+1}} (B_d^{\{\pm 1\}})^{2d} \log(n / \delta)$ holds with
equality, yet for every deterministic $1$-query sample-map algorithm `alg` there exists a
unit-bounded function $f : (\mathrm{Fin}\,1 \to \mathrm{Bool}) \to [-1, 1]$ of degree at most $1$
on which $\| \mathrm{alg}(\text{querySample } f\, X) - f \|_{L_2}^2 \ge \varepsilon$ for every
sample $X \in \mathrm{SampleCube}\,1\,1$ (so the success probability is $0 < 1 - \delta$). -/
theorem exists_unitBounded_degOne_queryLearner_fails_dim_one :
    let ε : ℝ := 1 / 8
    let δ : ℝ := Real.exp (-((1 / 64 : ℝ) * Real.exp (-8)))
    0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      (Real.exp 8 * (1 : ℝ) ^ 2 / ε ^ (1 + 1)) *
          (BooleanFunction.discreteBohnenblustHilleConst 1) ^ (2 * 1) *
          Real.log ((1 : ℝ) / δ) ≤ (1 : ℝ) ∧
      ∀ alg : (Fin 1 → (Fin 1 → Bool) × ℝ) → (Fin 1 → Bool) → ℝ,
        ∃ f : (Fin 1 → Bool) → ℝ,
          BooleanFunction.HasFourierDegreeLE 1 f ∧ IsUnitBounded f ∧
            (sampleMeasure 1 1).real
              {X : SampleCube 1 1 |
                BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε} = 0 ∧
            ¬ (1 - δ ≤ (sampleMeasure 1 1).real
                {X : SampleCube 1 1 |
                  BooleanFunction.cubeExpect
                    (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε}) := by
  intro ε δ
  have hε0 : 0 < ε := by dsimp [ε]; norm_num
  have hε1 : ε < 1 := by dsimp [ε]; norm_num
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := by dsimp [δ]; rw [Real.exp_lt_one_iff]; linarith [Real.exp_pos (-8)]
  have hN_eq : (Real.exp 8 * (1 : ℝ) ^ 2 / ε ^ (1 + 1)) *
      (BooleanFunction.discreteBohnenblustHilleConst 1) ^ (2 * 1) *
      Real.log ((1 : ℝ) / δ) ≤ (1 : ℝ) := by
    have hlog : Real.log ((1 : ℝ) / δ) = (1 / 64 : ℝ) * Real.exp (-8) := by
      dsimp [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [BooleanFunction.discreteBohnenblustHilleConst_one, hlog]; dsimp [ε]
    have hexp : Real.exp 8 * Real.exp (-8) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlhs : (Real.exp 8 * (1 : ℝ) ^ 2 / (1 / 8 : ℝ) ^ (1 + 1)) * (1 : ℝ) ^ (2 * 1) *
        ((1 / 64 : ℝ) * Real.exp (-8)) = Real.exp 8 * Real.exp (-8) := by ring
    rw [hlhs, hexp]
  refine ⟨hε0, hε1, hδ0, hδ1, hN_eq, fun alg ↦ ?_⟩
  let xF : Fin 1 → Bool := fun _ ↦ false
  let xT : Fin 1 → Bool := fun _ ↦ true
  obtain ⟨cF, hcF_mem, hu_cF, hv_cF⟩ :=
    exists_grid_avoiding_two (alg (fun _ ↦ (xT, 0)) xF) (alg (fun _ ↦ (xT, 1)) xF)
  let w : ℝ := alg (fun _ ↦ (xF, cF)) xT
  let cT : ℝ := if 1 / 2 ≤ |w - 0| then 0 else 1
  have hcT_mem : cT ∈ Set.Icc (-1 : ℝ) 1 := by dsimp [cT]; split_ifs <;> norm_num
  have hw_cT : 1 / 2 ≤ |w - cT| := by
    dsimp [cT]; split_ifs with hw0; · exact hw0
    · push Not at hw0; have := (abs_lt.mp hw0).2; rw [abs_of_neg (by linarith)]; linarith
  have hT_cF : 1 / 2 ≤ |alg (fun _ ↦ (xT, cT)) xF - cF| := by
    dsimp [cT]; split_ifs <;> [exact hu_cF; exact hv_cF]
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 = false then cF else cT
  have hf_deg : BooleanFunction.HasFourierDegreeLE 1 f := fun S hS ↦ by
    have hcard : S.card ≤ 1 := (Finset.card_le_univ S).trans (by simp); omega
  have hf_bdd : IsUnitBounded f := fun x ↦ by dsimp [f]; split_ifs <;> assumption
  have hcube_ge (g : (Fin 1 → Bool) → ℝ) (x₀ : Fin 1 → Bool) :
      (1 / 2 : ℝ) * (g x₀) ^ 2 ≤ BooleanFunction.cubeExpect (fun x ↦ (g x) ^ 2) := by
    let s : Finset (Fin 1 → Bool) := @Finset.univ _ BooleanFunction.instFintypeBoolCube
    have hle : (g x₀) ^ 2 ≤ ∑ x ∈ s, (g x) ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg (g x))
        (@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube x₀)
    rw [BooleanFunction.cubeExpect_def]; simp only [Fintype.card_fin, pow_one]; linarith
  have hempty : {X : SampleCube 1 1 |
      BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε} = ∅ := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    cases hX0 : X 0 0
    · have hX_eq : X 0 = xF := by ext i; rw [Subsingleton.elim i 0, hX0]
      have hq : querySample f X = fun _ ↦ (xF, cF) := by
        ext j : 1; rw [Subsingleton.elim j 0, querySample_apply, hX_eq]; rfl
      have hsq : (1 / 4 : ℝ) ≤ (alg (querySample f X) xT - f xT) ^ 2 := by
        change (1 / 4 : ℝ) ≤ (alg (querySample f X) xT - cT) ^ 2
        rw [hq, ← sq_abs, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
        exact pow_le_pow_left₀ (by positivity) hw_cT 2
      have hge := hcube_ge (fun x ↦ alg (querySample f X) x - f x) xT; dsimp [ε]; linarith
    · have hX_eq : X 0 = xT := by ext i; rw [Subsingleton.elim i 0, hX0]
      have hq : querySample f X = fun _ ↦ (xT, cT) := by
        ext j : 1; rw [Subsingleton.elim j 0, querySample_apply, hX_eq]; rfl
      have hsq : (1 / 4 : ℝ) ≤ (alg (querySample f X) xF - f xF) ^ 2 := by
        change (1 / 4 : ℝ) ≤ (alg (querySample f X) xF - cF) ^ 2
        rw [hq, ← sq_abs, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
        exact pow_le_pow_left₀ (by positivity) hT_cF 2
      have hge := hcube_ge (fun x ↦ alg (querySample f X) x - f x) xF; dsimp [ε]; linarith
  have hprob0 : (sampleMeasure 1 1).real
      {X : SampleCube 1 1 |
        BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε} = 0 := by
    rw [hempty, measureReal_empty]
  refine ⟨f, hf_deg, hf_bdd, hprob0, ?_⟩; rw [hprob0]; linarith

/-! ### Section 5: The Low-Degree Algorithm of Linial, Mansour, and Nisan -/

/-- The Low-Degree Algorithm of Linial, Mansour, and Nisan: empirical Walsh–Fourier query learner
(without coefficient thresholding) up to degree $d$. -/
def lowDegreeLearner {n N : ℕ} (d : ℕ) (q : Fin N → (Fin n → Bool) × ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d),
    empiricalWalshCoeffFromQueries q S * BooleanFunction.walshChar S x

lemma lowDegreeLearner_def {n N : ℕ} (d : ℕ) (q : Fin N → (Fin n → Bool) × ℝ)
    (x : Fin n → Bool) :
    lowDegreeLearner d q x =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d),
        empiricalWalshCoeffFromQueries q S * BooleanFunction.walshChar S x := rfl

/-- The unthresholded empirical low-degree Walsh–Fourier hypothesis on sample $X$. -/
def lowDegreeHypothesis {n N : ℕ} (d : ℕ) (f : (Fin n → Bool) → ℝ)
    (X : SampleCube n N) (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d),
    empiricalWalshCoeff f X S * BooleanFunction.walshChar S x

lemma lowDegreeHypothesis_def {n N : ℕ} (d : ℕ) (f : (Fin n → Bool) → ℝ)
    (X : SampleCube n N) (x : Fin n → Bool) :
    lowDegreeHypothesis d f X x =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d),
        empiricalWalshCoeff f X S * BooleanFunction.walshChar S x := rfl

@[simp, grind =]
theorem lowDegreeLearner_querySample {n N : ℕ} (d : ℕ)
    (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) :
    lowDegreeLearner d (querySample f X) = lowDegreeHypothesis d f X := rfl

@[simp]
lemma thresholdSupport_zero {n N : ℕ} (d : ℕ) (f : (Fin n → Bool) → ℝ)
    (X : SampleCube n N) :
    thresholdSupport d 0 f X = Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d) := by
  ext S; simp [thresholdSupport_def, abs_nonneg]

lemma lowDegreeHypothesis_eq_thresholdHypothesis_zero {n N : ℕ} (d : ℕ)
    (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) :
    lowDegreeHypothesis d f X = thresholdHypothesis d 0 f X := by
  ext x; simp [lowDegreeHypothesis_def, thresholdHypothesis_def, thresholdSupport_zero]

/-- Parseval $L_2$-error identity for `lowDegreeHypothesis` when $f$ has degree at most $d$:
$\|h - f\|_{L_2}^2 = \sum_{|S| \le d} (\alpha_S - \widehat{f}(S))^2$. -/
theorem cubeExpect_lowDegreeHypothesis_sub_sq {n N : ℕ} (d : ℕ)
    {f : (Fin n → Bool) → ℝ} (hf_deg : BooleanFunction.HasFourierDegreeLE d f)
    (X : SampleCube n N) :
    BooleanFunction.cubeExpect (fun x ↦ (lowDegreeHypothesis d f X x - f x) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d),
        (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S) ^ 2 := by
  rw [lowDegreeHypothesis_eq_thresholdHypothesis_zero,
    cubeExpect_thresholdHypothesis_sub_sq, thresholdSupport_zero]
  have hcompl : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d))ᶜ,
      BooleanFunction.fourierCoeff f S ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
    rw [hf_deg S hS, sq, mul_zero]
  rw [hcompl, add_zero]

/-- On the good approximation event $G_b$, the squared $L_2$-error of `lowDegreeHypothesis` is at
most $\bigl(\sum_{k=0}^d \binom{n}{k}\bigr) b^2$. -/
theorem cubeExpect_lowDegreeHypothesis_sub_sq_le_of_goodWalshEvent {n N : ℕ} (d : ℕ)
    {b : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf_deg : BooleanFunction.HasFourierDegreeLE d f)
    {X : SampleCube n N} (hX : X ∈ goodWalshEvent d b f) :
    BooleanFunction.cubeExpect (fun x ↦ (lowDegreeHypothesis d f X x - f x) ^ 2) ≤
      (∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) * b ^ 2 := by
  rw [cubeExpect_lowDegreeHypothesis_sub_sq d hf_deg X,
    ← card_lowDegreeSubsets_cast_eq_sum_choose, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  rw [← sq_abs (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hX S (Finset.mem_filter.mp hS).2) 2

/-- Sample-complexity bound for `lowDegreeLearner` in terms of $\sum_{k=0}^d \binom{n}{k}$. -/
theorem lowDegreeLearner_cubeExpect_lt_prob_ge_of_sum_choose {n N : ℕ} (d : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {f : (Fin n → Bool) → ℝ} (hf_deg : BooleanFunction.HasFourierDegreeLE d f)
    (hf : IsUnitBounded f)
    (hN : (8 / (3 * ε)) * (∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) *
        Real.log ((2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) ≤ (N : ℝ)) :
    1 - δ ≤ (sampleMeasure n N).real
      {X : SampleCube n N |
        BooleanFunction.cubeExpect (fun x ↦ (lowDegreeLearner d (querySample f X) x - f x) ^ 2) <
          ε} := by
  set M : ℝ := ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)
  have hM_pos : 0 < M := zero_lt_one.trans_le (one_le_sum_choose n d)
  set b : ℝ := Real.sqrt (3 * ε / (4 * M))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb_sq : b ^ 2 = 3 * ε / (4 * M) := Real.sq_sqrt (by positivity)
  have h2_div_b2 : 2 / b ^ 2 = (8 / (3 * ε)) * M := by
    rw [hb_sq]; have := hε.ne'; have := hM_pos.ne'; field_simp; ring
  have hN_log : (2 / b ^ 2) * Real.log ((2 / δ) * M) ≤ (N : ℝ) := by rwa [h2_div_b2]
  refine (measureReal_goodWalshEvent_ge_one_sub_delta d hf hb_pos hδ hN_log).trans
    (measureReal_mono fun X hX ↦ ?_)
  simp only [Set.mem_ofPred_eq, lowDegreeLearner_querySample]
  refine (cubeExpect_lowDegreeHypothesis_sub_sq_le_of_goodWalshEvent d hf_deg hX).trans_lt ?_
  change M * b ^ 2 < ε; rw [hb_sq]
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hmul : M * (3 * ε / (4 * M)) = (3 / 4 : ℝ) * ε := by field_simp
  linarith

/-- For $n \ge 2$ and $d \ge 2$, $\sum_{k=0}^d \binom{n}{k} \le n^d$. -/
theorem sum_choose_le_pow {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) ≤ (n : ℝ) ^ d := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction d, hd using Nat.le_induction with
  | base =>
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right]
      rcases eq_or_lt_of_le hn with rfl | hn3
      · norm_num
      · have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        have hch2 := choose_le_pow_div_factorial n 2
        rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hch2; nlinarith
  | succ d hd ih =>
      rw [Finset.sum_range_succ]
      have hch := choose_le_pow_div_factorial n (d + 1)
      have hfac_ge : (2 : ℝ) ≤ ((d + 1).factorial : ℝ) := by
        have hnat : 2 ≤ (d + 1).factorial := by
          rw [Nat.factorial_succ]
          exact le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (Nat.factorial_pos d))
        exact_mod_cast hnat
      have hdiv_le : (n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ (n : ℝ) ^ (d + 1) / 2 :=
        div_le_div_of_nonneg_left (by positivity) two_pos hfac_ge
      have hpow_le : (n : ℝ) ^ d ≤ (n : ℝ) ^ (d + 1) / 2 := by
        rw [pow_succ', le_div_iff₀ two_pos]
        calc (n : ℝ) ^ d * 2 = 2 * (n : ℝ) ^ d := mul_comm _ _
          _ ≤ (n : ℝ) * (n : ℝ) ^ d := mul_le_mul_of_nonneg_right hnR (by positivity)
      linarith

/-- For $n \ge 2$ and $d \ge 1$, $\sum_{k=0}^d \binom{n}{k} \le \frac{3}{2} n^d$. -/
theorem sum_choose_le_three_halves_mul_pow {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ d := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, pow_one]; linarith
  · have hpow := sum_choose_le_pow hn hd2
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
    linarith

/-- **Low-Degree Algorithm Sample-Complexity Guarantee** (with constant
$4 d n^d / \varepsilon$ for $n \ge 2$ and $d \ge 2$): whenever $\varepsilon > 0$,
$\delta \in (0, 1)$, and $N \ge \frac{4 d n^d}{\varepsilon} \log(n / \delta)$,
`lowDegreeLearner d` achieves $\|h - f\|_{L_2}^2 < \varepsilon$ with probability at least
$1 - \delta$. -/
theorem lowDegreeLearner_cubeExpect_lt_prob_ge_four {n N d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    {f : (Fin n → Bool) → ℝ} (hf_deg : BooleanFunction.HasFourierDegreeLE d f)
    (hf : IsUnitBounded f)
    (hN : (4 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ)) :
    1 - δ ≤ (sampleMeasure n N).real
      {X : SampleCube n N |
        BooleanFunction.cubeExpect (fun x ↦ (lowDegreeLearner d (querySample f X) x - f x) ^ 2) <
          ε} := by
  refine lowDegreeLearner_cubeExpect_lt_prob_ge_of_sum_choose d hε hδ hf_deg hf ?_
  set M : ℝ := ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)
  have hM1 : 1 ≤ M := one_le_sum_choose n d
  have hM_le : M ≤ (n : ℝ) ^ d := sum_choose_le_pow hn hd
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_nd_nonneg : 0 ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2 / 1).trans
      (div_le_div₀ (by positivity) hnR hδ hδ1.le))
  have harg_le : (2 / δ) * M ≤ ((n : ℝ) / δ) ^ (d + 1) := by
    have hnd_pow : (n : ℝ) ^ d ≤ ((n : ℝ) / δ) ^ d :=
      pow_le_pow_left₀ (by positivity)
        (by simpa only [div_one] using div_le_div_of_nonneg_left (by positivity) hδ hδ1.le) d
    simpa only [pow_succ'] using mul_le_mul (div_le_div_of_nonneg_right hnR hδ.le)
      (hM_le.trans hnd_pow) (by positivity) (by positivity)
  have hlog_le : Real.log ((2 / δ) * M) ≤ (3 / 2 : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / δ) := by
    refine (Real.log_le_log (by positivity) harg_le).trans ?_
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog_nd_nonneg
  have hlog_M_nonneg : 0 ≤ Real.log ((2 / δ) * M) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by rw [one_le_div hδ]; linarith) hM1)
  calc (8 / (3 * ε)) * M * Real.log ((2 / δ) * M)
      ≤ ((8 / (3 * ε)) * (n : ℝ) ^ d) * ((3 / 2 : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / δ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by positivity)) hlog_le
          hlog_M_nonneg (by positivity)
    _ = (4 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) := by ring
    _ ≤ (N : ℝ) := hN

/-- Low-Degree Algorithm sample-complexity guarantee valid for all $n \ge 2$ and $d \ge 1$
(including $d = 1$): whenever $\varepsilon > 0$, $\delta \in (0, 1)$, and
$N \ge \frac{12 d n^d}{\varepsilon} \log(n / \delta)$, `lowDegreeLearner d` achieves
$\|h - f\|_{L_2}^2 < \varepsilon$ with probability at least $1 - \delta$. -/
theorem lowDegreeLearner_cubeExpect_lt_prob_ge {n N d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    {f : (Fin n → Bool) → ℝ} (hf_deg : BooleanFunction.HasFourierDegreeLE d f)
    (hf : IsUnitBounded f)
    (hN : (12 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ)) :
    1 - δ ≤ (sampleMeasure n N).real
      {X : SampleCube n N |
        BooleanFunction.cubeExpect (fun x ↦ (lowDegreeLearner d (querySample f X) x - f x) ^ 2) <
          ε} := by
  refine lowDegreeLearner_cubeExpect_lt_prob_ge_of_sum_choose d hε hδ hf_deg hf ?_
  set M : ℝ := ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)
  have hM1 : 1 ≤ M := one_le_sum_choose n d
  have hM_le : M ≤ (3 / 2 : ℝ) * (n : ℝ) ^ d := sum_choose_le_three_halves_mul_pow hn hd
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlog_nd_nonneg : 0 ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2 / 1).trans
      (div_le_div₀ (by positivity) hnR hδ hδ1.le))
  have harg_le : (2 / δ) * M ≤ ((n : ℝ) / δ) ^ (d + 2) := by
    have h4_le : 3 / δ ≤ ((n : ℝ) / δ) ^ 2 := by
      refine (div_le_div_of_nonneg_right (by nlinarith : (3 : ℝ) ≤ (n : ℝ) ^ 2) hδ.le).trans ?_
      rw [div_pow, sq δ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_of_le_one_right hδ.le hδ1.le)
    have hnd_pow : (n : ℝ) ^ d ≤ ((n : ℝ) / δ) ^ d :=
      pow_le_pow_left₀ (by positivity)
        (by simpa only [div_one] using div_le_div_of_nonneg_left (by positivity) hδ hδ1.le) d
    calc (2 / δ) * M
        ≤ (2 / δ) * ((3 / 2 : ℝ) * (n : ℝ) ^ d) := mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = (3 / δ) * (n : ℝ) ^ d := by ring
      _ ≤ ((n : ℝ) / δ) ^ 2 * ((n : ℝ) / δ) ^ d :=
          mul_le_mul h4_le hnd_pow (by positivity) (by positivity)
      _ = ((n : ℝ) / δ) ^ (d + 2) := by rw [← pow_add, add_comm]
  have hlog_le : Real.log ((2 / δ) * M) ≤ 3 * (d : ℝ) * Real.log ((n : ℝ) / δ) := by
    refine (Real.log_le_log (by positivity) harg_le).trans ?_
    rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog_nd_nonneg
  have hlog_M_nonneg : 0 ≤ Real.log ((2 / δ) * M) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by rw [one_le_div hδ]; linarith) hM1)
  calc (8 / (3 * ε)) * M * Real.log ((2 / δ) * M)
      ≤ ((8 / (3 * ε)) * ((3 / 2 : ℝ) * (n : ℝ) ^ d)) * (3 * (d : ℝ) * Real.log ((n : ℝ) / δ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by positivity)) hlog_le
          hlog_M_nonneg (by positivity)
    _ = (12 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) := by ring
    _ ≤ (N : ℝ) := hN

/-! ### Section 6: Combined Logarithmic Learning and $d = 1$ Boundary -/

/-- Combined low-degree query learner: selects `bhThresholdLearner` when the Bohnenblust–Hille
sample-complexity branch is at most the Low-Degree Algorithm branch, and `lowDegreeLearner`
otherwise. -/
def combinedQueryLearner {n N : ℕ} (d : ℕ) (ε : ℝ)
    (q : Fin N → (Fin n → Bool) × ℝ) (x : Fin n → Bool) : ℝ :=
  if (Real.exp 8 * (d : ℝ) ^ 2 *
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)) / ε ^ (d + 1) ≤
      4 * (d : ℝ) * (n : ℝ) ^ d / ε then
    bhThresholdLearner d (bhThresholdParam d ε) q x
  else
    lowDegreeLearner d q x

lemma combinedQueryLearner_def {n N : ℕ} (d : ℕ) (ε : ℝ)
    (q : Fin N → (Fin n → Bool) × ℝ) (x : Fin n → Bool) :
    combinedQueryLearner d ε q x =
      if (Real.exp 8 * (d : ℝ) ^ 2 *
            (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)) / ε ^ (d + 1) ≤
          4 * (d : ℝ) * (n : ℝ) ^ d / ε then
        bhThresholdLearner d (bhThresholdParam d ε) q x
      else
        lowDegreeLearner d q x := rfl

/-- Combined sample-complexity learning guarantee in terms of $B_d^{\{\pm 1\}}$ and the
Low-Degree Algorithm: for $n \ge 2$, $2 \le d \le n$, $\varepsilon > 0$, $\delta \in (0, 1)$, and
$N \ge \min\bigl\{\frac{e^8 d^2 (B_d^{\{\pm 1\}})^{2d}}{\varepsilon^{d+1}},
\frac{4 d n^d}{\varepsilon}\bigr\} \log(n / \delta)$,
`combinedQueryLearner d ε` achieves $\|h - f\|_{L_2}^2 < \varepsilon$ with probability at least
$1 - \delta$. -/
theorem combinedQueryLearner_cubeExpect_lt_prob_ge {n N d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hdn : d ≤ n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    {f : (Fin n → Bool) → ℝ} (hf_deg : BooleanFunction.HasFourierDegreeLE d f)
    (hf : IsUnitBounded f)
    (hN : min
        ((Real.exp 8 * (d : ℝ) ^ 2 *
            (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)) / ε ^ (d + 1))
        (4 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ)) :
    1 - δ ≤ (sampleMeasure n N).real
      {X : SampleCube n N |
        BooleanFunction.cubeExpect
          (fun x ↦ (combinedQueryLearner d ε (querySample f X) x - f x) ^ 2) < ε} := by
  have hd1 : 1 ≤ d := by omega
  by_cases hcmp :
      (Real.exp 8 * (d : ℝ) ^ 2 *
          (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)) / ε ^ (d + 1) ≤
        4 * (d : ℝ) * (n : ℝ) ^ d / ε
  · simp only [combinedQueryLearner_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcmp h)]
    rw [min_eq_left hcmp] at hN
    refine bhThresholdLearner_cubeExpect_lt_prob_ge hn hd1 hdn hε hδ hδ1 hf_deg hf ?_
    rwa [← mul_div_right_comm]
  · simp only [combinedQueryLearner_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcmp)]
    rw [min_eq_right (le_of_not_ge hcmp)] at hN
    exact lowDegreeLearner_cubeExpect_lt_prob_ge_four hn hd hε hδ hδ1 hf_deg hf hN

/-- Existential query-learner form of `combinedQueryLearner_cubeExpect_lt_prob_ge`. -/
theorem exists_queryLearner_cubeExpect_lt_min_bh {n N d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hdn : d ≤ n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hN : min
        ((Real.exp 8 * (d : ℝ) ^ 2 *
            (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)) / ε ^ (d + 1))
        (4 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ)) :
    ∃ alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
      ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE d f → IsUnitBounded f →
        1 - δ ≤ (sampleMeasure n N).real
          {X : SampleCube n N |
            BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε} :=
  ⟨combinedQueryLearner d ε, fun _f hf_deg hf ↦
    combinedQueryLearner_cubeExpect_lt_prob_ge hn hd hdn hε hδ hδ1 hf_deg hf hN⟩

private lemma exp_eight_mul_sq_mul_bh_pow_le_exp {d : ℕ} (hd : 2 ≤ d) {κ : ℝ}
    (hBH : BooleanFunction.discreteBohnenblustHilleConst d ≤
      Real.exp (κ * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)))) :
    Real.exp 8 * (d : ℝ) ^ 2 * (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) ≤
      Real.exp ((2 * κ + 20) * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  have hdR2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdR1 : (1 : ℝ) ≤ d := by linarith
  have hd_pos : (0 : ℝ) < d := by positivity
  have hlog2_le : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log two_pos hdR2
  have hhalf_le_sqrt_log : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (d : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith [one_le_two_mul_log_two])
  have h1_le_two_sqrt_log : (1 : ℝ) ≤ 2 * Real.sqrt (Real.log (d : ℝ)) := by linarith
  have hd_le_rpow : (d : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hdR1 (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2)
  have h1_le_rpow : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := hdR1.trans hd_le_rpow
  have h1_le_prod : (1 : ℝ) ≤ 2 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ)) := by
    simpa only [one_mul, mul_assoc, mul_left_comm] using
      mul_le_mul h1_le_rpow h1_le_two_sqrt_log zero_le_one (by positivity)
  have hd_le_prod : (d : ℝ) ≤ 2 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ)) := by
    simpa only [mul_one, mul_assoc, mul_left_comm] using
      mul_le_mul hd_le_rpow h1_le_two_sqrt_log zero_le_one (by positivity)
  have hd_sq_le : (d : ℝ) ^ 2 ≤ Real.exp (2 * (d : ℝ)) := by
    have hd_exp : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
    calc (d : ℝ) ^ 2 = (d : ℝ) * (d : ℝ) := sq (d : ℝ)
      _ ≤ Real.exp (d : ℝ) * Real.exp (d : ℝ) :=
          mul_le_mul hd_exp hd_exp hd_pos.le (Real.exp_pos _).le
      _ = Real.exp (2 * (d : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hB_pos := BooleanFunction.discreteBohnenblustHilleConst_pos hd1
  have hB_pow_le : (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) ≤
      Real.exp (2 * κ * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) := by
    calc (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)
        ≤ (Real.exp (κ * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)))) ^ (2 * d) :=
          pow_le_pow_left₀ hB_pos.le hBH (2 * d)
      _ = Real.exp ((2 * d : ℕ) * (κ * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * κ * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) := by
          congr 1; rw [Real.sqrt_mul hd_pos.le, Nat.cast_mul, Nat.cast_ofNat]
          have hdsqrt : (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
            calc (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
                  rw [Real.rpow_one, Real.sqrt_eq_rpow]
              _ = (d : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hd_pos]; norm_num
          calc (2 : ℝ) * (d : ℝ) * (κ * (Real.sqrt (d : ℝ) * Real.sqrt (Real.log (d : ℝ))))
              = 2 * κ * ((d : ℝ) * Real.sqrt (d : ℝ)) * Real.sqrt (Real.log (d : ℝ)) := by ring
            _ = 2 * κ * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ)) := by rw [hdsqrt]
  calc Real.exp 8 * (d : ℝ) ^ 2 * (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)
      ≤ Real.exp 8 * Real.exp (2 * (d : ℝ)) *
          Real.exp (2 * κ * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd_sq_le (Real.exp_pos 8).le)
          hB_pow_le (by positivity) (by positivity)
    _ = Real.exp (8 + 2 * (d : ℝ) +
          2 * κ * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((2 * κ + 20) * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) := by
        rw [Real.exp_le_exp]; linarith

/-- **Reduction of Logarithmic Sample-Complexity Learning to Subexponential Bohnenblust–Hille
Growth**: given any constant $\kappa > 0$ such that
$B_d^{\{\pm 1\}} \le \exp\bigl(\kappa \sqrt{d \log d}\bigr)$ for all $d \ge 1$, there exists a
universal numerical constant $C > 0$ (namely $C = 2\kappa + 20$) such that for all $n \ge 2$,
$2 \le d \le n$, $\varepsilon > 0$, $\delta \in (0, 1)$, and
$N \ge \min\bigl\{\frac{\exp(C d^{3/2} \sqrt{\log d})}{\varepsilon^{d+1}},
\frac{4 d n^d}{\varepsilon}\bigr\} \log(n / \delta)$,
there exists an $N$-query learner achieving $\|h - f\|_{L_2}^2 < \varepsilon$ with probability at
least $1 - \delta$ for every unit-bounded function
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to [-1, 1]$ of degree at most $d$. -/
theorem exists_const_queryLearner_cubeExpect_lt_min_exp_of_subexponential {κ : ℝ} (hκ : 0 < κ)
    (hBH : ∀ d : ℕ, 1 ≤ d → BooleanFunction.discreteBohnenblustHilleConst d ≤
      Real.exp (κ * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n N d : ℕ}, 2 ≤ n → 2 ≤ d → d ≤ n →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          min (Real.exp (C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) /
                ε ^ (d + 1))
              (4 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ) →
            ∃ alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
              ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE d f → IsUnitBounded f →
                1 - δ ≤ (sampleMeasure n N).real
                  {X : SampleCube n N |
                    BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) <
                      ε} := by
  refine ⟨2 * κ + 20, by positivity, fun {n N d} hn hd hdn {ε δ} hε hδ hδ1 hN ↦ ?_⟩
  refine exists_queryLearner_cubeExpect_lt_min_bh hn hd hdn hε hδ hδ1 ?_
  have hd1 : 1 ≤ d := by omega
  have hdiv_le :=
    div_le_div_of_nonneg_right (exp_eight_mul_sq_mul_bh_pow_le_exp hd (hBH d hd1))
      (by positivity : (0 : ℝ) ≤ ε ^ (d + 1))
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / δ) := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2 / 1).trans
      (div_le_div₀ (by positivity) hnR hδ hδ1.le))
  exact (mul_le_mul_of_nonneg_right (min_le_min_right _ hdiv_le) hlog_nonneg).trans hN

/-- **Logarithmic Sample-Complexity Learning of Bounded Low-Degree Functions**: there exists a
universal numerical constant $C > 0$ such that for every $n \ge 2$, every $2 \le d \le n$, every
$\varepsilon > 0$, every $\delta \in (0, 1)$, and every
$N \ge \min\bigl\{\frac{\exp(C d^{3/2} \sqrt{\log d})}{\varepsilon^{d+1}},
\frac{4 d n^d}{\varepsilon}\bigr\} \log(n / \delta)$, there exists an $N$-query algorithm
achieving $\|h - f\|_{L_2}^2 < \varepsilon$ with probability at least $1 - \delta$ for every
unit-bounded function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to [-1, 1]$ of degree at most $d$
(proved via `BooleanFunction.defant_mastylo_perez_bohnenblustHille`). -/
theorem exists_const_queryLearner_cubeExpect_lt_min_exp :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n N d : ℕ}, 2 ≤ n → 2 ≤ d → d ≤ n →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          min (Real.exp (C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) /
                ε ^ (d + 1))
              (4 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ) →
            ∃ alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
              ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE d f → IsUnitBounded f →
                1 - δ ≤ (sampleMeasure n N).real
                  {X : SampleCube n N |
                    BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) <
                      ε} := by
  obtain ⟨κ, hκ, hBH⟩ := BooleanFunction.defant_mastylo_perez_bohnenblustHille
  exact exists_const_queryLearner_cubeExpect_lt_min_exp_of_subexponential hκ hBH

/-- Degeneration of the factor $\exp(C d^{3/2} \sqrt{\log d})$ at $d = 1$:
since $\log 1 = 0$, for every $C \in \mathbb{R}$,
$\exp(C \cdot 1^{3/2} \sqrt{\log 1}) = 1$. -/
theorem exp_subexponential_factor_at_deg_one (C : ℝ) :
    Real.exp (C * (1 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 : ℝ))) = 1 := by
  rw [Real.log_one, Real.sqrt_zero, mul_zero, Real.exp_zero]

/-- At $d = 1$, no real constant $C \in \mathbb{R}$ satisfies the majorization
$e^8 d^2 (B_d^{\{\pm 1\}})^{2d} \le \exp(C d^{3/2} \sqrt{\log d})$. -/
theorem not_exists_const_bh_majorization_at_deg_one :
    ¬ ∃ C : ℝ,
        Real.exp 8 * (1 : ℝ) ^ 2 *
            (BooleanFunction.discreteBohnenblustHilleConst 1) ^ (2 * 1) ≤
          Real.exp (C * (1 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 : ℝ))) := by
  rintro ⟨C, hC⟩
  rw [exp_subexponential_factor_at_deg_one, BooleanFunction.discreteBohnenblustHilleConst_one,
    one_pow, mul_one, mul_one, Real.exp_le_one_iff] at hC
  norm_num at hC

/-- Parametric reduction for `exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ` given any
subexponential bound $B_d^{\{\pm 1\}} \le \exp(\kappa \sqrt{d \log d})$. -/
theorem exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ_of_subexponential {κ : ℝ}
    (hκ : 0 < κ)
    (hBH : ∀ d : ℕ, 1 ≤ d → BooleanFunction.discreteBohnenblustHilleConst d ≤
      Real.exp (κ * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n N d : ℕ}, 2 ≤ n → 1 ≤ d → d ≤ n →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          min (Real.exp
                (C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log ((d : ℝ) + 1))) /
                ε ^ (d + 1))
              (12 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ) →
            ∃ alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
              ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE d f → IsUnitBounded f →
                1 - δ ≤ (sampleMeasure n N).real
                  {X : SampleCube n N |
                    BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) <
                      ε} := by
  refine ⟨2 * κ + 20, by positivity, fun {n N d} hn hd hdn {ε δ} hε hδ hδ1 hN ↦ ?_⟩
  have hlog_nd_nonneg : 0 ≤ Real.log ((n : ℝ) / δ) := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2 / 1).trans
      (div_le_div₀ (by positivity) hnR hδ hδ1.le))
  have hmaj :
      Real.exp 8 * (d : ℝ) ^ 2 * (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d) ≤
        Real.exp
          ((2 * κ + 20) * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log ((d : ℝ) + 1))) := by
    rcases eq_or_lt_of_le hd with rfl | hd2
    · rw [BooleanFunction.discreteBohnenblustHilleConst_one]
      simp only [Nat.cast_one, one_pow, mul_one, Real.one_rpow]
      rw [Real.exp_le_exp, show (1 : ℝ) + 1 = 2 by norm_num]
      have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith [one_le_two_mul_log_two])
      nlinarith
    · refine (exp_eight_mul_sq_mul_bh_pow_le_exp hd2 (hBH d hd)).trans ?_
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))) (by positivity)
  by_cases hcmp :
      (Real.exp 8 * (d : ℝ) ^ 2 *
          (BooleanFunction.discreteBohnenblustHilleConst d) ^ (2 * d)) / ε ^ (d + 1) ≤
        12 * (d : ℝ) * (n : ℝ) ^ d / ε
  · refine ⟨bhThresholdLearner d (bhThresholdParam d ε), fun f hf_deg hf ↦ ?_⟩
    refine bhThresholdLearner_cubeExpect_lt_prob_ge hn hd hdn hε hδ hδ1 hf_deg hf ?_
    have hdiv_le := le_min (div_le_div_of_nonneg_right hmaj (by positivity)) hcmp
    rw [← mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hdiv_le hlog_nd_nonneg).trans hN
  · refine ⟨lowDegreeLearner d, fun f hf_deg hf ↦ ?_⟩
    refine lowDegreeLearner_cubeExpect_lt_prob_ge hn hd hε hδ hδ1 hf_deg hf ?_
    have hmin := le_min
      ((le_of_not_ge hcmp).trans (div_le_div_of_nonneg_right hmaj (by positivity))) le_rfl
    exact (mul_le_mul_of_nonneg_right hmin hlog_nd_nonneg).trans hN

/-- **All-Degree Logarithmic Sample-Complexity Learning Guarantee**: valid for all $n \ge 2$,
$1 \le d \le n$ (including $d = 1$), $\varepsilon > 0$, and $\delta \in (0, 1)$ with
$\log(d + 1)$ in place of $\log d$ (proved via
`BooleanFunction.defant_mastylo_perez_bohnenblustHille`). -/
theorem exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n N d : ℕ}, 2 ≤ n → 1 ≤ d → d ≤ n →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          min (Real.exp
                (C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log ((d : ℝ) + 1))) /
                ε ^ (d + 1))
              (12 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ) →
            ∃ alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
              ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE d f → IsUnitBounded f →
                1 - δ ≤ (sampleMeasure n N).real
                  {X : SampleCube n N |
                    BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) <
                      ε} := by
  obtain ⟨κ, hκ, hBH⟩ := BooleanFunction.defant_mastylo_perez_bohnenblustHille
  exact exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ_of_subexponential hκ hBH

/-! ### Section 7: Concrete Intended-Domain Non-Vacuity Witness on $n = 2, d = 1$ -/

/-- The two-variable degree-$1$ average coordinate Walsh polynomial
$f(x_0, x_1) = \frac{1}{2}(\sigma(x_0) + \sigma(x_1))$ on $\mathrm{Fin}\,2 \to \mathrm{Bool}$. -/
def avgCoordTwo (x : Fin 2 → Bool) : ℝ :=
  (CommunicationComplexity.boolSign (x 0) + CommunicationComplexity.boolSign (x 1)) / 2

lemma avgCoordTwo_def (x : Fin 2 → Bool) :
    avgCoordTwo x =
      (CommunicationComplexity.boolSign (x 0) + CommunicationComplexity.boolSign (x 1)) / 2 := rfl

lemma avgCoordTwo_eq_walshChar (x : Fin 2 → Bool) :
    avgCoordTwo x =
      (1 / 2 : ℝ) * BooleanFunction.walshChar {0} x +
        (1 / 2 : ℝ) * BooleanFunction.walshChar {1} x := by
  rw [avgCoordTwo_def, BooleanFunction.walshChar_singleton, BooleanFunction.walshChar_singleton]
  ring

/-- `avgCoordTwo` takes values in $[-1, 1]$. -/
theorem isUnitBounded_avgCoordTwo : IsUnitBounded avgCoordTwo := by
  rw [isUnitBounded_iff_abs_le_one]
  intro x; rw [avgCoordTwo_def]
  have h0 := CommunicationComplexity.abs_boolSign (x 0)
  have h1 := CommunicationComplexity.abs_boolSign (x 1)
  have htri := abs_add_le (CommunicationComplexity.boolSign (x 0))
    (CommunicationComplexity.boolSign (x 1))
  rw [abs_div, Nat.abs_ofNat]; linarith

/-- `avgCoordTwo` has Walsh–Fourier degree at most $1$. -/
theorem hasFourierDegreeLE_one_avgCoordTwo :
    BooleanFunction.HasFourierDegreeLE 1 avgCoordTwo := by
  intro S hS
  have hfun : avgCoordTwo = fun x : Fin 2 → Bool ↦
      (1 / 2 : ℝ) * BooleanFunction.walshChar {0} x +
        (1 / 2 : ℝ) * BooleanFunction.walshChar {1} x := by
    ext x; exact avgCoordTwo_eq_walshChar x
  rw [hfun, BooleanFunction.fourierCoeff_add, BooleanFunction.fourierCoeff_smul,
    BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar,
    BooleanFunction.fourierCoeff_walshChar]
  have hne0 : ({0} : Finset (Fin 2)) ≠ S := fun h ↦ by
    rw [← h, Finset.card_singleton] at hS; omega
  have hne1 : ({1} : Finset (Fin 2)) ≠ S := fun h ↦ by
    rw [← h, Finset.card_singleton] at hS; omega
  simp [hne0, hne1]

/-- Concrete intended-domain non-vacuity witness for `bhThresholdLearner_cubeExpect_lt_prob_ge`
on $n = 2, d = 1, \varepsilon = 1/2, \delta = 1/2$, and $f = \mathrm{avgCoordTwo}$. -/
theorem nonvacuous_bhThresholdLearner_avgCoordTwo :
    ∃ N : ℕ,
      (Real.exp 8 * (1 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ (1 + 1)) *
          (BooleanFunction.discreteBohnenblustHilleConst 1) ^ (2 * 1) *
          Real.log ((2 : ℝ) / (1 / 2 : ℝ)) ≤ (N : ℝ) ∧
        BooleanFunction.HasFourierDegreeLE 1 avgCoordTwo ∧ IsUnitBounded avgCoordTwo ∧
        (1 : ℝ) - (1 / 2 : ℝ) ≤ (sampleMeasure 2 N).real
          {X : SampleCube 2 N |
            BooleanFunction.cubeExpect
              (fun x ↦ (bhThresholdLearner 1 (bhThresholdParam 1 (1 / 2))
                  (querySample avgCoordTwo X) x - avgCoordTwo x) ^ 2) < (1 / 2 : ℝ)} := by
  let B : ℝ :=
    (Real.exp 8 * (1 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ (1 + 1)) *
      (BooleanFunction.discreteBohnenblustHilleConst 1) ^ (2 * 1) *
      Real.log ((2 : ℝ) / (1 / 2 : ℝ))
  refine ⟨⌈B⌉₊, Nat.le_ceil B, hasFourierDegreeLE_one_avgCoordTwo, isUnitBounded_avgCoordTwo, ?_⟩
  refine bhThresholdLearner_cubeExpect_lt_prob_ge (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    hasFourierDegreeLE_one_avgCoordTwo isUnitBounded_avgCoordTwo ?_
  simpa [B] using Nat.le_ceil B

end Papers.arxiv_2109_10162

end
