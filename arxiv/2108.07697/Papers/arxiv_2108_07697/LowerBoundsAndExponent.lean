module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keneth Adrian Precillas Dagal, Jose Arnaldo
   Bebita Dris, "On the quantity $I(q^k) + I(n^2)$ where $q^k n^2$ is an odd perfect number --
   Part II", arXiv:2108.07697 (v2), https://arxiv.org/abs/2108.07697. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import «Papers».arxiv_2108_07697.Monotonicity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Lower Bounds for $I(q^k) + I(n^2)$ and Explicit Upper Bounds for $k$

Formalization of the main results of Subsection 3.2 (``) in Dagal and Dris
(`arXiv:2108.07697v2`):
* the improved lower-bound functions $l_1(q, n)$ (`lowerBoundL1`) and $l_\rho(q, n)$
  (`lowerBoundLRho`), their partial-fraction decompositions, and strict ordering
  $L(q) < l_\rho(q, n) < U(q)$;
* the improved lower bound $I(q^k) + I(n^2) > l_1(q, n)$ and existence of $K > k$ with
  $g_q(K) = l_1(q, n)$ (Theorem ``);
* the exact equation $\frac{q^{K+1}-1}{q-1} = 2 n^2$ and explicit logarithmic bound
  $K < \log_q 2 + 2 \log_q n$ (Theorem ``);
* the $\rho$-parameterized generalization $I(q^k) + I(n^2) > l_\rho(q, n)$ and
  $K' < \log_q 2 + 2 \log_q n - \log_q \rho$ for any $0 < \rho < \sigma_1(n^2)/q^k$
  (Corollary `` and Remark 2).

## Main declarations

- `lowerBoundL1`, `lowerBoundLRho`, `lowerBoundLRho_one`, `lowerBoundLRho_eq_sum_recip`,
  `lowerBoundL_lt_lowerBoundLRho`, `lowerBoundL_lt_lowerBoundL1`,
  `lowerBoundLRho_lt_upperBoundU`, `lowerBoundL1_lt_upperBoundU`.
- `IsOddPerfectDecomp.abundancySum_ge_lowerBoundL1`,
  `IsOddPerfectDecomp.improved_lowerBound_abundancySum_of_k_eq_one`,
  `IsOddPerfectDecomp.improved_lowerBound_abundancySum`.
- `explicit_upperBound_exponent_of_eq_l1`, `IsOddPerfectDecomp.exponent_lt_logb_bound`.
- `explicit_upperBound_exponent_of_eq_lrho`,
  `IsOddPerfectDecomp.improved_lowerBound_abundancySum_rho`,
  `IsOddPerfectDecomp.exponent_lt_logb_bound_rho`,
  `IsOddPerfectDecomp.exponent_lt_logb_bound_of_ratio_ge`,
  `IsOddPerfectDecomp.exponent_lt_logb_bound_of_ratio_ge_3375`.

## Source correspondence

- `main.tex` (`arXiv:2108.07697v2`), Subsection 3.2
  (lines 265--477): Theorem ``, Theorem
  ``, Corollary
  ``, and Remark 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07697

open scoped ArithmeticFunction.sigma

section LowerBoundFunctions

/-- Improved lower-bound function $l_1(q, n)$ for $I(q^k) + I(n^2)$:
$$l_1(q, n) = \frac{3q^2 - 4q + 2}{q(q - 1)} -
\frac{q}{(q - 1)(2 q n^2 - 2 n^2 + 1)} + \frac{1}{q n^2}.$$ -/
noncomputable def lowerBoundL1 (q n : ℝ) : ℝ :=
  (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) -
    q / ((q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + 1)) +
    1 / (q * n ^ 2)

/-- Parameterized improved lower-bound function $l_\rho(q, n)$ for $I(q^k) + I(n^2)$:
$$l_\rho(q, n) = \frac{3q^2 - 4q + 2}{q(q - 1)} -
\frac{\rho q}{(q - 1)(2 q n^2 - 2 n^2 + \rho)} + \frac{\rho}{q n^2}.$$ -/
noncomputable def lowerBoundLRho (ρ q n : ℝ) : ℝ :=
  (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) -
    (ρ * q) / ((q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + ρ)) +
    ρ / (q * n ^ 2)

/-- Specialization $l_1(q, n) = l_1(q, n)$ at $\rho = 1$. -/
@[simp] theorem lowerBoundLRho_one (q n : ℝ) :
    lowerBoundLRho 1 q n = lowerBoundL1 q n := by
  simp [lowerBoundLRho, lowerBoundL1]

/-- Sum-of-reciprocals representation $l_\rho(q, n) = \frac{2}{y} + y$ where
$y = \frac{2(q - 1)}{q} + \frac{\rho}{q n^2} = \frac{2 q n^2 - 2 n^2 + \rho}{q n^2}$. -/
theorem lowerBoundLRho_eq_sum_recip {ρ q n : ℝ} (hq : 5 ≤ q) (hn : 1 ≤ n) (hρ : 0 < ρ) :
    lowerBoundLRho ρ q n =
      (2 * q * n ^ 2) / (2 * q * n ^ 2 - 2 * n ^ 2 + ρ) +
        (2 * q * n ^ 2 - 2 * n ^ 2 + ρ) / (q * n ^ 2) := by
  have hq0 : q ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  set d := 2 * q * n ^ 2 - 2 * n ^ 2 + ρ
  have hd : d ≠ 0 := by dsimp [d]; nlinarith
  rw [lowerBoundLRho]
  change (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) -
      (ρ * q) / ((q - 1) * d) + ρ / (q * n ^ 2) =
    (2 * q * n ^ 2) / d + d / (q * n ^ 2)
  field_simp [hq0, hn0, hq1, hd]
  dsimp [d]
  ring

/-- Sum-of-reciprocals representation of $l_1(q, n)$ for $q \ge 5$ and $n \ge 1$. -/
theorem lowerBoundL1_eq_sum_recip {q n : ℝ} (hq : 5 ≤ q) (hn : 1 ≤ n) :
    lowerBoundL1 q n =
      (2 * q * n ^ 2) / (2 * q * n ^ 2 - 2 * n ^ 2 + 1) +
        (2 * q * n ^ 2 - 2 * n ^ 2 + 1) / (q * n ^ 2) := by
  rw [← lowerBoundLRho_one]
  exact lowerBoundLRho_eq_sum_recip hq hn zero_lt_one

/-- Exact difference $l_\rho(q, n) - L(q) > 0$ for $q \ge 5$, $n \ge 1$, and $\rho > 0$. -/
theorem lowerBoundL_lt_lowerBoundLRho {ρ q n : ℝ} (hq : 5 ≤ q) (hn : 1 ≤ n) (hρ : 0 < ρ) :
    lowerBoundL q < lowerBoundLRho ρ q n := by
  have hq0 : q ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hq_sub1_pos : 0 < q - 1 := by linarith
  set d := 2 * q * n ^ 2 - 2 * n ^ 2 + ρ
  have hd_pos : 0 < d := by dsimp [d]; nlinarith
  rw [lowerBoundL_eq_rat hq0 hq1, lowerBoundLRho, ← sub_pos]
  have hdiff : (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) -
      (ρ * q) / ((q - 1) * d) +
      ρ / (q * n ^ 2) - (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) =
      (ρ * (q * n ^ 2 * (q - 4) + ρ * (q - 1) + 2 * n ^ 2)) /
        (q * n ^ 2 * (q - 1) * d) := by
    field_simp [hq0, hn0, hq1, hd_pos.ne']
    dsimp [d]
    ring
  change 0 < (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) -
      (ρ * q) / ((q - 1) * d) +
      ρ / (q * n ^ 2) - (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1))
  rw [hdiff]
  have hnum : 0 < ρ * (q * n ^ 2 * (q - 4) + ρ * (q - 1) + 2 * n ^ 2) := by
    have : 0 < q * n ^ 2 * (q - 4) + ρ * (q - 1) + 2 * n ^ 2 := by nlinarith
    exact mul_pos hρ this
  have hden_all : 0 < q * n ^ 2 * (q - 1) * d := by
    positivity
  exact div_pos hnum hden_all

/-- Strict improvement $L(q) < l_1(q, n)$ for $q \ge 5$ and $n \ge 1$. -/
theorem lowerBoundL_lt_lowerBoundL1 {q n : ℝ} (hq : 5 ≤ q) (hn : 1 ≤ n) :
    lowerBoundL q < lowerBoundL1 q n := by
  rw [← lowerBoundLRho_one]
  exact lowerBoundL_lt_lowerBoundLRho hq hn zero_lt_one

/-- Exact difference identity
$$U(q) - l_\rho(q, n) =
\frac{((q - 3) n^2 + \rho)(2 n^2 - \rho(q + 1))}{n^2 q (q + 1)(2 n^2 (q - 1) + \rho)}.$$ -/
theorem upperBoundU_sub_lowerBoundLRho_eq {ρ q n : ℝ} (hq : 5 ≤ q) (hn : 1 ≤ n) (hρ : 0 < ρ) :
    upperBoundU q - lowerBoundLRho ρ q n =
      (((q - 3) * n ^ 2 + ρ) * (2 * n ^ 2 - ρ * (q + 1))) /
        (n ^ 2 * q * (q + 1) * (2 * n ^ 2 * (q - 1) + ρ)) := by
  have hq0 : q ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hqp1 : q + 1 ≠ 0 := by linarith
  set d := 2 * q * n ^ 2 - 2 * n ^ 2 + ρ
  have hd : d ≠ 0 := by dsimp [d]; nlinarith
  have hd_eq : 2 * n ^ 2 * (q - 1) + ρ = d := by dsimp [d]; ring
  rw [upperBoundU_eq_rat hq0 hqp1, lowerBoundLRho, hd_eq]
  change (3 * q ^ 2 + 2 * q + 1) / (q * (q + 1)) -
      ((3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) -
        (ρ * q) / ((q - 1) * d) + ρ / (q * n ^ 2)) =
    (((q - 3) * n ^ 2 + ρ) * (2 * n ^ 2 - ρ * (q + 1))) /
      (n ^ 2 * q * (q + 1) * d)
  field_simp [hq0, hn0, hq1, hqp1, hd]
  dsimp [d]
  ring

/-- Upper separation $l_\rho(q, n) < U(q)$ whenever $\rho(q + 1) < 2 n^2$. -/
theorem lowerBoundLRho_lt_upperBoundU {ρ q n : ℝ} (hq : 5 ≤ q) (hn : 1 ≤ n) (hρ : 0 < ρ)
    (hρ_upper : ρ * (q + 1) < 2 * n ^ 2) :
    lowerBoundLRho ρ q n < upperBoundU q := by
  rw [← sub_pos, upperBoundU_sub_lowerBoundLRho_eq hq hn hρ]
  have hnum1 : 0 < (q - 3) * n ^ 2 + ρ := by nlinarith
  have hnum2 : 0 < 2 * n ^ 2 - ρ * (q + 1) := by linarith
  have hden : 0 < n ^ 2 * q * (q + 1) * (2 * n ^ 2 * (q - 1) + ρ) := by
    have : 0 < 2 * n ^ 2 * (q - 1) + ρ := by nlinarith
    positivity
  exact div_pos (mul_pos hnum1 hnum2) hden

/-- Upper separation $l_1(q, n) < U(q)$ whenever $q + 1 < 2 n^2$. -/
theorem lowerBoundL1_lt_upperBoundU {q n : ℝ} (hq : 5 ≤ q) (hn : 1 ≤ n)
    (h_upper : q + 1 < 2 * n ^ 2) :
    lowerBoundL1 q n < upperBoundU q := by
  rw [← lowerBoundLRho_one]
  exact lowerBoundLRho_lt_upperBoundU hq hn zero_lt_one (by linarith)

/-- Helper inequality: if $0 < x$, $0 < y$, $x y = 2$, and $x < a < y$, then
$l_\rho(q, n) < x + y$ where $a = \frac{2(q - 1)}{q} + \frac{\rho}{q n^2}$. -/
private theorem lowerBoundLRho_lt_add_of_between {ρ q n x y : ℝ}
    (hq : 5 ≤ q) (hn : 1 ≤ n) (hρ : 0 < ρ) (hxy : x * y = 2)
    (hx : x < 2 * (q - 1) / q + ρ / (q * n ^ 2))
    (hy : 2 * (q - 1) / q + ρ / (q * n ^ 2) < y) :
    lowerBoundLRho ρ q n < x + y := by
  have hq_sub1_pos : 0 < q - 1 := by linarith
  set a := 2 * (q - 1) / q + ρ / (q * n ^ 2)
  have ha_pos : 0 < a := by positivity
  have hneg : (x - a) * (y - a) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hexp : (x - a) * (y - a) = 2 - a * (x + y) + a ^ 2 := by linear_combination hxy
  rw [hexp] at hneg
  have ha_eq : a = (2 * q * n ^ 2 - 2 * n ^ 2 + ρ) / (q * n ^ 2) := by
    dsimp [a]
    field_simp [show q ≠ 0 by linarith, show n ≠ 0 by linarith]
  have hden_pos : 0 < 2 * q * n ^ 2 - 2 * n ^ 2 + ρ := by nlinarith
  have hsum_rec : lowerBoundLRho ρ q n = 2 / a + a := by
    rw [lowerBoundLRho_eq_sum_recip hq hn hρ, ha_eq]
    field_simp [show q ≠ 0 by linarith, show n ≠ 0 by linarith, hden_pos.ne']
  rw [hsum_rec]
  have hmul : (2 / a + a) * a < (x + y) * a := by
    have : (2 / a + a) * a = 2 + a ^ 2 := by field_simp [ha_pos.ne']
    linarith
  exact lt_of_mul_lt_mul_right hmul ha_pos.le

end LowerBoundFunctions

section ExplicitExponentEquations

/-- Exact exponent equation and logarithmic upper bound: for $q \ge 5$, $n \ge 1$, and $K > 0$,
if $g_q(K) = l_1(q, n)$, then $\frac{q^{K+1} - 1}{q - 1} = 2 n^2$ and
$K < \log_q 2 + 2 \log_q n$. -/
theorem explicit_upperBound_exponent_of_eq_l1 {q n K : ℝ}
    (hq : 5 ≤ q) (hn : 1 ≤ n) (hK : 0 < K) (heq : abundancySumFn q K = lowerBoundL1 q n) :
    (q ^ (K + 1) - 1) / (q - 1) = 2 * n ^ 2 ∧
    K < Real.logb q 2 + 2 * Real.logb q n := by
  have hq1 : 1 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := by linarith
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := by linarith
  have hq_sub1_ne : q - 1 ≠ 0 := by linarith
  have hqK_pos : 0 < q ^ K := Real.rpow_pos_of_pos hq_pos K
  have hqK1_gt1 : 1 < q ^ (K + 1) := Real.one_lt_rpow hq1 (by linarith)
  have hqK1_sub1_ne : q ^ (K + 1) - 1 ≠ 0 := by linarith
  have hden2_pos : 0 < 2 * q * n ^ 2 - 2 * n ^ 2 + 1 := by nlinarith
  rw [abundancySumFn_eq_partial_fraction hq1 hK, lowerBoundL1] at heq
  have hrearr : (2 * (q - 1)) / (q * (q ^ (K + 1) - 1)) - 1 / (q * n ^ 2) =
      1 / (q ^ K * (q - 1)) - q / ((q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + 1)) := by
    linarith
  have hnum_eq : (2 * q * n ^ 2 - 2 * n ^ 2 + 1 - q ^ (K + 1)) /
      (q * n ^ 2 * (q ^ (K + 1) - 1)) =
      (2 * q * n ^ 2 - 2 * n ^ 2 + 1 - q ^ (K + 1)) /
        (q ^ K * (q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + 1)) := by
    have hlhs : (2 * (q - 1)) / (q * (q ^ (K + 1) - 1)) - 1 / (q * n ^ 2) =
        (2 * q * n ^ 2 - 2 * n ^ 2 + 1 - q ^ (K + 1)) /
          (q * n ^ 2 * (q ^ (K + 1) - 1)) := by
      field_simp [hq_ne, hn_ne, hqK1_sub1_ne]; ring
    have hrhs : 1 / (q ^ K * (q - 1)) - q / ((q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + 1)) =
        (2 * q * n ^ 2 - 2 * n ^ 2 + 1 - q ^ (K + 1)) /
          (q ^ K * (q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + 1)) := by
      have hp_succ : q ^ (K + 1) = q ^ K * q := by
        rw [Real.rpow_add hq_pos, Real.rpow_one]
      rw [hp_succ]
      field_simp [hqK_pos.ne', hq_sub1_ne, hden2_pos.ne']
    rw [← hlhs, ← hrhs, hrearr]
  have hzero : 2 * q * n ^ 2 - 2 * n ^ 2 + 1 - q ^ (K + 1) = 0 := by
    by_contra hne
    have hinv_eq : (q * n ^ 2 * (q ^ (K + 1) - 1))⁻¹ =
        (q ^ K * (q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + 1))⁻¹ :=
      mul_left_cancel₀ hne (by simpa [div_eq_mul_inv] using hnum_eq)
    have hcross : q ^ K * (q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + 1) =
        q * n ^ 2 * (q ^ (K + 1) - 1) :=
      inv_injective hinv_eq.symm
    have hratio : (2 * q * n ^ 2 - 2 * n ^ 2 + 1) / (q * n ^ 2) =
        (q ^ (K + 1) - 1) / (q ^ K * (q - 1)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linarith
    have hleft_gt : 2 * (q - 1) / q < (2 * q * n ^ 2 - 2 * n ^ 2 + 1) / (q * n ^ 2) := by
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have hright_lt : (q ^ (K + 1) - 1) / (q ^ K * (q - 1)) < q / (q - 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by linarith)]
      have hp_succ : q ^ (K + 1) = q ^ K * q := by
        rw [Real.rpow_add hq_pos, Real.rpow_one]
      rw [hp_succ]
      nlinarith
    have hsep := prime_div_pred_lt_two_mul_pred_div hq
    linarith
  have hgeom : (q ^ (K + 1) - 1) / (q - 1) = 2 * n ^ 2 := by
    rw [div_eq_iff hq_sub1_ne]
    linarith
  have hqK_lt_geom : q ^ K < (q ^ (K + 1) - 1) / (q - 1) := by
    rw [lt_div_iff₀ (by linarith : 0 < q - 1)]
    have hp_succ : q ^ (K + 1) = q ^ K * q := by
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    have hqK_gt1 : 1 < q ^ K := Real.one_lt_rpow hq1 hK
    rw [hp_succ]
    nlinarith
  have hqK_lt : q ^ K < 2 * n ^ 2 := by linarith
  have hlog : K < Real.logb q 2 + 2 * Real.logb q n := by
    have h1 : K < Real.logb q (2 * n ^ 2) :=
      (Real.lt_logb_iff_rpow_lt hq1 (by positivity)).mpr hqK_lt
    rw [Real.logb_mul two_ne_zero (pow_ne_zero 2 hn_ne), Real.logb_pow] at h1
    simpa [Nat.cast_ofNat] using h1
  exact ⟨hgeom, hlog⟩

/-- Parameterized exact exponent equation and logarithmic upper bound: for $q \ge 5$, $n \ge 1$,
$\rho > 0$, and $K' > 0$, if $g_q(K') = l_\rho(q, n)$, then
$\frac{q^{K' + 1} - 1}{q - 1} = \frac{2 n^2}{\rho}$ and
$K' < \log_q 2 + 2 \log_q n - \log_q \rho$. -/
theorem explicit_upperBound_exponent_of_eq_lrho {ρ q n K' : ℝ}
    (hq : 5 ≤ q) (hn : 1 ≤ n) (hρ : 0 < ρ) (hK' : 0 < K')
    (heq : abundancySumFn q K' = lowerBoundLRho ρ q n) :
    (q ^ (K' + 1) - 1) / (q - 1) = (2 * n ^ 2) / ρ ∧
    K' < Real.logb q 2 + 2 * Real.logb q n - Real.logb q ρ := by
  have hq1 : 1 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := by linarith
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := by linarith
  have hq_sub1_ne : q - 1 ≠ 0 := by linarith
  have hqK'_pos : 0 < q ^ K' := Real.rpow_pos_of_pos hq_pos K'
  have hqK'1_gt1 : 1 < q ^ (K' + 1) := Real.one_lt_rpow hq1 (by linarith)
  have hqK'1_sub1_ne : q ^ (K' + 1) - 1 ≠ 0 := by linarith
  have hden2_pos : 0 < 2 * q * n ^ 2 - 2 * n ^ 2 + ρ := by nlinarith
  rw [abundancySumFn_eq_partial_fraction hq1 hK', lowerBoundLRho] at heq
  have hrearr : (2 * (q - 1)) / (q * (q ^ (K' + 1) - 1)) - ρ / (q * n ^ 2) =
      1 / (q ^ K' * (q - 1)) - (ρ * q) / ((q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + ρ)) := by
    linarith
  have hnum_eq : (2 * n ^ 2 * (q - 1) - ρ * (q ^ (K' + 1) - 1)) /
      (q * n ^ 2 * (q ^ (K' + 1) - 1)) =
      (2 * n ^ 2 * (q - 1) - ρ * (q ^ (K' + 1) - 1)) /
        (q ^ K' * (q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + ρ)) := by
    have hlhs : (2 * (q - 1)) / (q * (q ^ (K' + 1) - 1)) - ρ / (q * n ^ 2) =
        (2 * n ^ 2 * (q - 1) - ρ * (q ^ (K' + 1) - 1)) /
          (q * n ^ 2 * (q ^ (K' + 1) - 1)) := by
      field_simp [hq_ne, hn_ne, hqK'1_sub1_ne]
    have hrhs : 1 / (q ^ K' * (q - 1)) - (ρ * q) / ((q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + ρ)) =
        (2 * n ^ 2 * (q - 1) - ρ * (q ^ (K' + 1) - 1)) /
          (q ^ K' * (q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + ρ)) := by
      have hp_succ : q ^ (K' + 1) = q ^ K' * q := by
        rw [Real.rpow_add hq_pos, Real.rpow_one]
      rw [hp_succ]
      field_simp [hqK'_pos.ne', hq_sub1_ne, hden2_pos.ne']
      ring
    rw [← hlhs, ← hrhs, hrearr]
  have hzero : 2 * n ^ 2 * (q - 1) - ρ * (q ^ (K' + 1) - 1) = 0 := by
    by_contra hne
    have hinv_eq : (q * n ^ 2 * (q ^ (K' + 1) - 1))⁻¹ =
        (q ^ K' * (q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + ρ))⁻¹ :=
      mul_left_cancel₀ hne (by simpa [div_eq_mul_inv] using hnum_eq)
    have hcross : q ^ K' * (q - 1) * (2 * q * n ^ 2 - 2 * n ^ 2 + ρ) =
        q * n ^ 2 * (q ^ (K' + 1) - 1) :=
      inv_injective hinv_eq.symm
    have hratio : (2 * q * n ^ 2 - 2 * n ^ 2 + ρ) / (q * n ^ 2) =
        (q ^ (K' + 1) - 1) / (q ^ K' * (q - 1)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linarith
    have hleft_gt : 2 * (q - 1) / q < (2 * q * n ^ 2 - 2 * n ^ 2 + ρ) / (q * n ^ 2) := by
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have hright_lt : (q ^ (K' + 1) - 1) / (q ^ K' * (q - 1)) < q / (q - 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by linarith)]
      have hp_succ : q ^ (K' + 1) = q ^ K' * q := by
        rw [Real.rpow_add hq_pos, Real.rpow_one]
      rw [hp_succ]
      nlinarith
    have hsep := prime_div_pred_lt_two_mul_pred_div hq
    linarith
  have hgeom : (q ^ (K' + 1) - 1) / (q - 1) = (2 * n ^ 2) / ρ := by
    rw [div_eq_div_iff hq_sub1_ne hρ.ne']
    linarith
  have hqK'_lt_geom : q ^ K' < (q ^ (K' + 1) - 1) / (q - 1) := by
    rw [lt_div_iff₀ (by linarith : 0 < q - 1)]
    have hp_succ : q ^ (K' + 1) = q ^ K' * q := by
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    have hqK'_gt1 : 1 < q ^ K' := Real.one_lt_rpow hq1 hK'
    rw [hp_succ]
    nlinarith
  have hqK'_lt : q ^ K' < (2 * n ^ 2) / ρ := by linarith
  have hlog : K' < Real.logb q 2 + 2 * Real.logb q n - Real.logb q ρ := by
    have h1 : K' < Real.logb q ((2 * n ^ 2) / ρ) :=
      (Real.lt_logb_iff_rpow_lt hq1 (by positivity)).mpr hqK'_lt
    rw [Real.logb_div (by positivity) hρ.ne',
      Real.logb_mul two_ne_zero (pow_ne_zero 2 hn_ne), Real.logb_pow] at h1
    simpa [Nat.cast_ofNat] using h1
  exact ⟨hgeom, hlog⟩

end ExplicitExponentEquations

namespace IsOddPerfectDecomp

variable {m q k n : ℕ}

/-- Unconditional non-strict lower bound $l_1(q, n) \le I(q^k) + I(n^2)$ for any odd perfect
decomposition $m = q^k n^2$. -/
theorem abundancySum_ge_lowerBoundL1 (h : IsOddPerfectDecomp m q k n) :
    lowerBoundL1 (q : ℝ) (n : ℝ) ≤
      ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hq_sub1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr h.three_le_n
  set a := 2 * ((q : ℝ) - 1) / (q : ℝ) + 1 / ((q : ℝ) * (n : ℝ) ^ 2)
  have ha_pos : 0 < a := by positivity
  have hle : (a - ((q ^ k).abundancyIndex : ℝ)) * (((n ^ 2).abundancyIndex : ℝ) - a) ≥ 0 := by
    have h1 : ((q ^ k).abundancyIndex : ℝ) < a := by
      have : ((q ^ k).abundancyIndex : ℝ) < (q : ℝ) / ((q : ℝ) - 1) :=
        h.abundancyIndex_primePow_bounds.2
      have hsep := prime_div_pred_lt_two_mul_pred_div hq_ge5
      have hpos : (0 : ℝ) < 1 / ((q : ℝ) * (n : ℝ) ^ 2) := by positivity
      linarith
    have h2 : a ≤ ((n ^ 2).abundancyIndex : ℝ) := h.abundancyIndex_sq_ge
    exact mul_nonneg (by linarith) (by linarith)
  have hexp : (a - ((q ^ k).abundancyIndex : ℝ)) * (((n ^ 2).abundancyIndex : ℝ) - a) =
      a * (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) - 2 - a ^ 2 := by
    linear_combination -h.cast_abundancyIndex_mul_eq_two
  rw [hexp] at hle
  have ha_eq : a = (2 * (q : ℝ) * (n : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 + 1) / ((q : ℝ) * (n : ℝ) ^ 2) := by
    dsimp [a]
    field_simp [show (q : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]
  have hden_pos : 0 < 2 * (q : ℝ) * (n : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 + 1 := by nlinarith
  have hl1_eq : lowerBoundL1 (q : ℝ) (n : ℝ) = 2 / a + a := by
    rw [lowerBoundL1_eq_sum_recip hq_ge5 (by linarith), ha_eq]
    field_simp [show (q : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith, hden_pos.ne']
  rw [hl1_eq]
  have hmul : (2 / a + a) * a ≤
      (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) * a := by
    have : (2 / a + a) * a = 2 + a ^ 2 := by field_simp [ha_pos.ne']
    linarith
  exact le_of_mul_le_mul_right hmul ha_pos

/-- Parameterized improved lower bound and exponent bound for any $0 < \rho < \sigma_1(n^2)/q^k$:
1. $l_\rho(q, n) < I(q^k) + I(n^2)$ and $L(q) < l_\rho(q, n) < U(q)$.
2. There exists a unique real $K' > 0$ with $g_q(K') = l_\rho(q, n)$, $k < K'$, and
   $K' < \log_q 2 + 2 \log_q n - \log_q \rho$. -/
theorem improved_lowerBound_abundancySum_rho (h : IsOddPerfectDecomp m q k n) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ < (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) :
    lowerBoundLRho ρ (q : ℝ) (n : ℝ) <
      ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ∧
    lowerBoundL (q : ℝ) < lowerBoundLRho ρ (q : ℝ) (n : ℝ) ∧
    lowerBoundLRho ρ (q : ℝ) (n : ℝ) < upperBoundU (q : ℝ) ∧
    ∃! K' : ℝ, 0 < K' ∧ abundancySumFn (q : ℝ) K' = lowerBoundLRho ρ (q : ℝ) (n : ℝ) ∧
      (k : ℝ) < K' ∧ K' < Real.logb (q : ℝ) 2 + 2 * Real.logb (q : ℝ) (n : ℝ) -
        Real.logb (q : ℝ) ρ := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr h.three_le_n
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr h.one_le_k
  have hIqk_lt : ((q ^ k).abundancyIndex : ℝ) <
      2 * ((q : ℝ) - 1) / (q : ℝ) + ρ / ((q : ℝ) * (n : ℝ) ^ 2) := by
    have h1 := h.abundancyIndex_primePow_bounds.2
    have hsep := prime_div_pred_lt_two_mul_pred_div hq_ge5
    have hpos : 0 < ρ / ((q : ℝ) * (n : ℝ) ^ 2) := by positivity
    linarith
  have hIn2_gt := h.abundancyIndex_sq_gt_of_lt_ratio hρ
  have hsum_gt : lowerBoundLRho ρ (q : ℝ) (n : ℝ) <
      ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) :=
    lowerBoundLRho_lt_add_of_between hq_ge5 (by linarith) hρ_pos
      h.cast_abundancyIndex_mul_eq_two hIqk_lt hIn2_gt
  have hL_lt : lowerBoundL (q : ℝ) < lowerBoundLRho ρ (q : ℝ) (n : ℝ) :=
    lowerBoundL_lt_lowerBoundLRho hq_ge5 (by linarith) hρ_pos
  have hU_gt : lowerBoundLRho ρ (q : ℝ) (n : ℝ) < upperBoundU (q : ℝ) := by
    refine lowerBoundLRho_lt_upperBoundU hq_ge5 (by linarith) hρ_pos ?_
    obtain ⟨r1, _, _, _⟩ := h.ratio_chain
    have hk_ne0 : k ≠ 0 := by have := h.one_le_k; omega
    have hsig_qk_ge : (q : ℝ) + 1 ≤ (σ 1 (q ^ k) : ℝ) := by
      have h1 : q + 1 ≤ σ 1 (q ^ k) := by
        rw [ArithmeticFunction.sigma_one_apply]
        have hsub : ({1, q} : Finset ℕ) ⊆ (q ^ k).divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Nat.one_mem_divisors.mpr (pow_ne_zero k h.2.2.1.ne_zero)
          · exact Nat.mem_divisors.mpr ⟨dvd_pow_self _ hk_ne0,
              pow_ne_zero k h.2.2.1.ne_zero⟩
        have hsum : 1 + q ≤ ∑ d ∈ (q ^ k).divisors, d := by
          simpa [Finset.sum_pair h.2.2.1.ne_one.symm] using
            Finset.sum_le_sum_of_subset (f := id) hsub
        omega
      exact_mod_cast h1
    have hsig_qk_pos : (0 : ℝ) < (σ 1 (q ^ k) : ℝ) := by linarith
    have hlt_ratio : ρ < (2 * (n : ℝ) ^ 2) / (σ 1 (q ^ k) : ℝ) := by linarith
    have hmul1 : ρ * (σ 1 (q ^ k) : ℝ) < 2 * (n : ℝ) ^ 2 :=
      (lt_div_iff₀ hsig_qk_pos).mp hlt_ratio
    have hmul2 : ρ * ((q : ℝ) + 1) ≤ ρ * (σ 1 (q ^ k) : ℝ) :=
      mul_le_mul_of_nonneg_left hsig_qk_ge hρ_pos.le
    linarith
  have hanti := strictAntiOn_abundancySumFn hq_ge5
  have hsum_le_g1 : ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ≤
      abundancySumFn (q : ℝ) 1 := by
    rw [abundancySumFn_one (by linarith : (1 : ℝ) < (q : ℝ))]
    exact h.abundancySum_bounds.2
  have hex : ∃! K' : ℝ, 0 < K' ∧ abundancySumFn (q : ℝ) K' = lowerBoundLRho ρ (q : ℝ) (n : ℝ) ∧
      (k : ℝ) < K' ∧ K' < Real.logb (q : ℝ) 2 + 2 * Real.logb (q : ℝ) (n : ℝ) -
        Real.logb (q : ℝ) ρ := by
    obtain ⟨K', ⟨hK'_pos, hK'_eq⟩, hK'_uniq⟩ :=
      existsUnique_abundancySumFn_eq hq_ge5 zero_lt_one hL_lt (by linarith)
    have hk_lt_K' : (k : ℝ) < K' := by
      by_contra! hK'_le
      have hle := hanti.antitoneOn hK'_pos hk_pos hK'_le
      rw [hK'_eq, h.abundancySumFn_natCast] at hle
      linarith
    obtain ⟨_, hK'_log⟩ :=
      explicit_upperBound_exponent_of_eq_lrho hq_ge5 (by linarith) hρ_pos hK'_pos hK'_eq
    refine ⟨K', ⟨hK'_pos, hK'_eq, hk_lt_K', hK'_log⟩, ?_⟩
    intro K'' ⟨hK''_pos, hK''_eq, _⟩
    exact hK'_uniq K'' ⟨hK''_pos, hK''_eq⟩
  exact ⟨hsum_gt, hL_lt, hU_gt, hex⟩

/-- Unconditional strict lower bound $I(q^k) + I(n^2) > l_1(q, n)$ and existence of
$K > k$ with $g_q(K) = l_1(q, n)$ in the case $k = 1$. -/
theorem improved_lowerBound_abundancySum_of_k_eq_one (h : IsOddPerfectDecomp m q k n) (hk : k = 1) :
    lowerBoundL1 (q : ℝ) (n : ℝ) <
      ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ∧
    lowerBoundL (q : ℝ) < lowerBoundL1 (q : ℝ) (n : ℝ) ∧
    lowerBoundL1 (q : ℝ) (n : ℝ) < upperBoundU (q : ℝ) ∧
    ∃! K : ℝ, 0 < K ∧ abundancySumFn (q : ℝ) K = lowerBoundL1 (q : ℝ) (n : ℝ) ∧
      (k : ℝ) < K := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr h.2.2.1.pos
  have h1_lt : (1 : ℝ) < (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ) := by
    have hlt : (q : ℝ) < (σ 1 (n ^ 2) : ℝ) := by
      exact_mod_cast h.prime_lt_sigma_one_sq_of_k_eq_one hk
    rw [hk, pow_one, lt_div_iff₀ hq_pos, one_mul]
    exact hlt
  obtain ⟨h1, h2, h3, K, ⟨hK_pos, hK_eq, hk_lt, _⟩, _⟩ :=
    h.improved_lowerBound_abundancySum_rho zero_lt_one h1_lt
  simp only [lowerBoundLRho_one] at h1 h2 h3 hK_eq ⊢
  refine ⟨h1, h2, h3, K, ⟨hK_pos, hK_eq, hk_lt⟩, ?_⟩
  intro K' ⟨hK'_pos, hK'_eq, _⟩
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  exact (strictAntiOn_abundancySumFn hq_ge5).injOn (Set.mem_Ioi.mpr hK'_pos)
    (Set.mem_Ioi.mpr hK_pos) (hK'_eq.trans hK_eq.symm)

/-- Main improved lower bound theorem for $I(q^k) + I(n^2)$:
1. $l_1(q, n) < I(q^k) + I(n^2)$ and $L(q) < l_1(q, n) < U(q)$.
2. There exists a unique real $K > 0$ with $g_q(K) = l_1(q, n)$, and $k < K$. -/
theorem improved_lowerBound_abundancySum (h : IsOddPerfectDecomp m q k n) :
    lowerBoundL1 (q : ℝ) (n : ℝ) <
      ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ∧
    lowerBoundL (q : ℝ) < lowerBoundL1 (q : ℝ) (n : ℝ) ∧
    lowerBoundL1 (q : ℝ) (n : ℝ) < upperBoundU (q : ℝ) ∧
    ∃! K : ℝ, 0 < K ∧ abundancySumFn (q : ℝ) K = lowerBoundL1 (q : ℝ) (n : ℝ) ∧
      (k : ℝ) < K := by
  obtain ⟨h1, h2, h3, K, ⟨hK_pos, hK_eq, hk_lt, _⟩, _⟩ :=
    h.improved_lowerBound_abundancySum_rho zero_lt_one h.one_lt_sigma_one_sq_div_prime_pow
  simp only [lowerBoundLRho_one] at h1 h2 h3 hK_eq ⊢
  refine ⟨h1, h2, h3, K, ⟨hK_pos, hK_eq, hk_lt⟩, ?_⟩
  intro K' ⟨hK'_pos, hK'_eq, _⟩
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  exact (strictAntiOn_abundancySumFn hq_ge5).injOn (Set.mem_Ioi.mpr hK'_pos)
    (Set.mem_Ioi.mpr hK_pos) (hK'_eq.trans hK_eq.symm)

/-- Explicit upper bound $(k : \mathbb{R}) < \log_q 2 + 2 \log_q n$ on the special-prime
exponent $k$ of an odd perfect number $m = q^k n^2$. -/
theorem exponent_lt_logb_bound (h : IsOddPerfectDecomp m q k n) :
    (k : ℝ) < Real.logb (q : ℝ) 2 + 2 * Real.logb (q : ℝ) (n : ℝ) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr h.three_le_n
  obtain ⟨_, _, _, K, ⟨hK_pos, hK_eq, hk_lt_K⟩, _⟩ := h.improved_lowerBound_abundancySum
  obtain ⟨_, hK_log⟩ :=
    explicit_upperBound_exponent_of_eq_l1 hq_ge5 (by linarith) hK_pos hK_eq
  exact hk_lt_K.trans hK_log

/-- Parameterized upper bound $(k : \mathbb{R}) < \log_q 2 + 2 \log_q n - \log_q \rho$ for any
$0 < \rho < \sigma_1(n^2)/q^k$. -/
theorem exponent_lt_logb_bound_rho (h : IsOddPerfectDecomp m q k n) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ < (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) :
    (k : ℝ) < Real.logb (q : ℝ) 2 + 2 * Real.logb (q : ℝ) (n : ℝ) - Real.logb (q : ℝ) ρ := by
  obtain ⟨_, _, _, _, ⟨_, _, hk_lt_K', hK'_log⟩, _⟩ :=
    h.improved_lowerBound_abundancySum_rho hρ_pos hρ
  exact hk_lt_K'.trans hK'_log

/-- Weak-inequality exponent bound $(k : \mathbb{R}) < \log_q 2 + 2 \log_q n - \log_q \rho$
for any $0 < \rho \le \sigma_1(n^2)/q^k$. -/
theorem exponent_lt_logb_bound_of_ratio_ge (h : IsOddPerfectDecomp m q k n) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) :
    (k : ℝ) < Real.logb (q : ℝ) 2 + 2 * Real.logb (q : ℝ) (n : ℝ) - Real.logb (q : ℝ) ρ := by
  rcases lt_or_eq_of_le hρ with hlt | heq
  · exact h.exponent_lt_logb_bound_rho hρ_pos hlt
  · have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr h.three_le_n
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr h.one_le_k
    have h_eq : abundancySumFn (q : ℝ) (k : ℝ) = lowerBoundLRho ρ (q : ℝ) (n : ℝ) := by
      have ha : 2 * ((q : ℝ) - 1) / (q : ℝ) + ρ / ((q : ℝ) * (n : ℝ) ^ 2) =
          ((n ^ 2).abundancyIndex : ℝ) := by
        obtain ⟨e1, e2⟩ := h.abundancyIndex_sq_sub_eq
        rw [heq]
        linarith [show ((σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) * (1 / ((q : ℝ) * (n : ℝ) ^ 2)) =
          ((σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) / ((q : ℝ) * (n : ℝ) ^ 2) by ring]
      have hden_pos : 0 < 2 * (q : ℝ) * (n : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 + ρ := by nlinarith
      have ha_eq : ((n ^ 2).abundancyIndex : ℝ) =
          (2 * (q : ℝ) * (n : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 + ρ) / ((q : ℝ) * (n : ℝ) ^ 2) := by
        rw [← ha]
        field_simp [show (q : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]
      have hIn2_pos : 0 < ((n ^ 2).abundancyIndex : ℝ) := by
        have hpos_lhs : 0 < 2 * ((q : ℝ) - 1) / (q : ℝ) := div_pos (by linarith) (by linarith)
        linarith [h.abundancyIndex_sq_bounds.1]
      have hIqk_eq : ((q ^ k).abundancyIndex : ℝ) = 2 / ((n ^ 2).abundancyIndex : ℝ) := by
        rw [eq_div_iff hIn2_pos.ne', h.cast_abundancyIndex_mul_eq_two]
      rw [h.abundancySumFn_natCast, lowerBoundLRho_eq_sum_recip hq_ge5 (by linarith) hρ_pos,
        hIqk_eq, add_comm]
      rw [ha_eq]
      field_simp [show (q : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith, hden_pos.ne']
      ring
    exact (explicit_upperBound_exponent_of_eq_lrho hq_ge5 (by linarith) hρ_pos hk_pos h_eq).2

/-- Specialization to Remark 2: whenever $3375 \le \sigma_1(n^2)/q^k$, every real $0 < \rho < 3375$
yields $(k : \mathbb{R}) < \log_q 2 + 2 \log_q n - \log_q \rho$. -/
theorem exponent_lt_logb_bound_of_ratio_ge_3375 (h : IsOddPerfectDecomp m q k n)
    (h3375 : (3375 : ℝ) ≤ (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 3375) :
    (k : ℝ) < Real.logb (q : ℝ) 2 + 2 * Real.logb (q : ℝ) (n : ℝ) - Real.logb (q : ℝ) ρ :=
  h.exponent_lt_logb_bound_rho hρ_pos (lt_of_lt_of_le hρ_lt h3375)

end IsOddPerfectDecomp

end Papers.arxiv_2108_07697

end
