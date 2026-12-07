module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Hendrickson, Claude F. Leibovici,
   "Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$", arXiv:2105.00135
   (v1), https://arxiv.org/abs/2105.00135. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Lagrange Inversion Series for the Parameterized Equation $(1 - L) L^m = X^m$

This module extracts the shared power-series Lagrange inversion machinery from Section 4 of
Aaron Hendrickson and Claude F. Leibovici,
*Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$* (`arXiv:2105.00135v4`):

1. **Rising factorial identities** (`ascPochhammer_eval_eq_prod_range`,
   `ascPochhammer_vandermonde`): product expansion and Chu–Vandermonde convolution for
   `ascPochhammer ℝ n`.
2. **Negative binomial and Lagrange series** (`negBinomSeries`, `coeff_negBinomSeries_pow`,
   `lagrangeParamInv`, `coeff_zero_lagrangeParamInv`, `coeff_succ_lagrangeParamInv`,
   `coeff_succ_lagrangeParamInv_pos`, `coeff_succ_lagrangeParamInv_mul_rpow_le_one`,
   `lagrangeParamInv_functional_eq`): formal solution $L_m(X) = \sum_{n=1}^\infty c_{m,n} X^n$ to
   $(1 - L_m(X)) L_m(X)^m = X^m$ via `PowerSeries.lagrangeSeries` applied to $(1 - X)^{-1/m}$.
3. **Analytic convergence and boundary value bound** (`summable_lagrangeParamInv_eval_of_abs_lt`,
   `lagrangeParamInv_eval_functional_eq_of_abs_lt`, `summable_lagrangeParamInv_eval_boundary`,
   `tsum_lagrangeParamInv_boundary_le_div`): convergence for $|r| \le t_m = m(1+m)^{-(m+1)/m}$,
   the analytic functional equation $(1 - L_m(r)) L_m(r)^m = r^m$ on $(-t_m, t_m)$, and the
   boundary bound $L_m(t_m) \le m / (1 + m)$ via the intermediate value theorem.
-/

public section

namespace Papers.arxiv_2105_00135

open scoped PowerSeries

/-- Evaluation of the ascending Pochhammer polynomial $(a)_k$ as a product over `Finset.range k`. -/
theorem ascPochhammer_eval_eq_prod_range (k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ k).eval a = ∏ j ∈ Finset.range k, (a + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Chu–Vandermonde convolution identity for normalized ascending Pochhammer symbols
$(x)_p / p!$. -/
theorem ascPochhammer_vandermonde (x y : ℝ) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
      ((ascPochhammer ℝ p.1).eval x / (p.1.factorial : ℝ)) *
        ((ascPochhammer ℝ p.2).eval y / (p.2.factorial : ℝ)) =
      (ascPochhammer ℝ n).eval (x + y) / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at ih ⊢
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hih : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (ascPochhammer ℝ j).eval x * (ascPochhammer ℝ (n - j)).eval y =
        (ascPochhammer ℝ n).eval (x + y) := by
      rw [eq_div_iff hfac] at ih
      rw [← ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch : (n.factorial : ℝ) = (n.choose j : ℝ) * (j.factorial : ℝ) *
          ((n - j).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjn).symm
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hnjf : ((n - j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
      rw [hch]; field_simp
    have hstep : ∑ j ∈ Finset.range (n + 2),
        ((n + 1).choose j : ℝ) * (ascPochhammer ℝ j).eval x *
          (ascPochhammer ℝ (n + 1 - j)).eval y =
        (ascPochhammer ℝ (n + 1)).eval (x + y) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, ascPochhammer_zero,
        Polynomial.eval_one, Nat.cast_one, one_mul, mul_one,
        Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, ascPochhammer_zero,
        Polynomial.eval_one, Nat.cast_one, one_mul, one_mul]
      have hsplit : ∑ k ∈ Finset.range n,
          ((n + 1).choose (k + 1) : ℝ) * (ascPochhammer ℝ (k + 1)).eval x *
            (ascPochhammer ℝ (n + 1 - (k + 1))).eval y =
          (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) *
            (ascPochhammer ℝ (k + 1)).eval x * (ascPochhammer ℝ (n - k)).eval y) +
          (∑ k ∈ Finset.range n, (n.choose k : ℝ) *
            (ascPochhammer ℝ (k + 1)).eval x * (ascPochhammer ℝ (n - k)).eval y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]; ring
      rw [hsplit]
      have hterm1 : (ascPochhammer ℝ (n + 1)).eval y +
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) *
            (ascPochhammer ℝ (k + 1)).eval x * (ascPochhammer ℝ (n - k)).eval y =
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            (ascPochhammer ℝ j).eval x * (ascPochhammer ℝ (n + 1 - j)).eval y := by
        rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero,
          ascPochhammer_zero, Polynomial.eval_one, Nat.cast_one, one_mul, one_mul]
        simp only [Nat.succ_sub_succ_eq_sub]; ring
      have hterm2 : (∑ k ∈ Finset.range n, (n.choose k : ℝ) *
          (ascPochhammer ℝ (k + 1)).eval x * (ascPochhammer ℝ (n - k)).eval y) +
          (ascPochhammer ℝ (n + 1)).eval x =
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            (ascPochhammer ℝ (j + 1)).eval x * (ascPochhammer ℝ (n - j)).eval y := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, ascPochhammer_zero,
          Polynomial.eval_one, Nat.cast_one, one_mul, mul_one]
      have hcomb : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          (ascPochhammer ℝ j).eval x * (ascPochhammer ℝ (n + 1 - j)).eval y) +
          (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            (ascPochhammer ℝ (j + 1)).eval x * (ascPochhammer ℝ (n - j)).eval y) =
          (ascPochhammer ℝ (n + 1)).eval (x + y) := by
        rw [← Finset.sum_add_distrib, ascPochhammer_succ_eval, ← hih, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        have hjcast : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hjn
        calc
          (n.choose j : ℝ) * (ascPochhammer ℝ j).eval x *
              ((ascPochhammer ℝ (n - j)).eval y * (y + ((n - j : ℕ) : ℝ))) +
            (n.choose j : ℝ) * ((ascPochhammer ℝ j).eval x * (x + (j : ℝ))) *
              (ascPochhammer ℝ (n - j)).eval y
              = (n.choose j : ℝ) * (ascPochhammer ℝ j).eval x *
                  (ascPochhammer ℝ (n - j)).eval y * (x + y + (((n - j : ℕ) : ℝ) + (j : ℝ))) := by
                  ring
          _ = (n.choose j : ℝ) * (ascPochhammer ℝ j).eval x *
                (ascPochhammer ℝ (n - j)).eval y * (x + y + (n : ℝ)) := by rw [hjcast]
      linarith
    have hfac1 : (((n + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    rw [eq_div_iff hfac1, ← hstep, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (((n + 1).factorial : ℕ) : ℝ) = ((n + 1).choose j : ℝ) * (j.factorial : ℝ) *
        ((n + 1 - j).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjn).symm
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : ((n + 1 - j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - j))
    rw [hch]; field_simp

/-- The formal negative binomial power series $(1 - X)^{-\alpha} = \sum_{n=0}^\infty
\frac{(\alpha)_n}{n!} X^n$. -/
noncomputable def negBinomSeries (α : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (ascPochhammer ℝ n).eval α / (n.factorial : ℝ)

/-- Definitional unfolding of `negBinomSeries`. -/
theorem negBinomSeries_def (α : ℝ) :
    negBinomSeries α = PowerSeries.mk fun n ↦ (ascPochhammer ℝ n).eval α / (n.factorial : ℝ) := by
  unfold negBinomSeries
  rfl

/-- The $n$-th coefficient of $(1 - X)^{-\alpha k}$ is $(k\alpha)_n / n!$. -/
theorem coeff_negBinomSeries_pow (α : ℝ) (k n : ℕ) :
    PowerSeries.coeff n (negBinomSeries α ^ k) =
      (ascPochhammer ℝ n).eval ((k : ℝ) * α) / (n.factorial : ℝ) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, Nat.cast_zero, zero_mul, ascPochhammer_eval_zero]
    by_cases hn : n = 0 <;> simp [hn]
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    simp_rw [ih, negBinomSeries_def, PowerSeries.coeff_mk]
    rw [ascPochhammer_vandermonde]
    congr 2
    push_cast
    ring

/-- The formal Lagrange inversion series solving $L_m(X) = X (1 - L_m(X))^{-1/m}$, i.e.
$(1 - L_m(X)) L_m(X)^m = X^m$. -/
noncomputable def lagrangeParamInv (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.lagrangeSeries (negBinomSeries (1 / (m : ℝ))) (by
    simp [negBinomSeries])

/-- Definitional unfolding of `lagrangeParamInv`. -/
theorem lagrangeParamInv_def (m : ℕ) :
    lagrangeParamInv m =
      PowerSeries.lagrangeSeries (negBinomSeries (1 / (m : ℝ))) (by simp [negBinomSeries]) := by
  unfold lagrangeParamInv
  rfl

/-- The constant coefficient of `lagrangeParamInv m` vanishes. -/
theorem coeff_zero_lagrangeParamInv (m : ℕ) :
    PowerSeries.coeff 0 (lagrangeParamInv m) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact PowerSeries.constantCoeff_lagrangeSeries _ _

/-- Closed-form Gamma ratio formula for the $(n + 1)$-st coefficient of `lagrangeParamInv m`. -/
theorem coeff_succ_lagrangeParamInv {m : ℕ} (hm0 : 0 < m) (n : ℕ) :
    PowerSeries.coeff (n + 1) (lagrangeParamInv m) =
      (1 / ((m : ℝ) * (n.factorial : ℝ))) *
        (Real.Gamma (((m : ℝ) * n + n + 1) / m) / Real.Gamma (((m : ℝ) + n + 1) / m)) := by
  rw [lagrangeParamInv_def, PowerSeries.coeff_succ_lagrangeSeries, coeff_negBinomSeries_pow]
  simp only [map_div₀, map_one, map_add, map_natCast]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have ha_pos : 0 < (((n + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) := by positivity
  rw [ascPochhammer_eval_eq_prod_range, ← Real.Gamma_add_nat_div ha_pos n]
  have h1 : (((n + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) + (n : ℝ) =
      ((m : ℝ) * n + n + 1) / m := by
    push_cast
    field_simp
    ring
  have h2 : (((n + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) + 1 =
      ((m : ℝ) + n + 1) / m := by
    push_cast
    field_simp
    ring
  have ha_ne : (((n + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) ≠ 0 := ha_pos.ne'
  have hg_add := Real.Gamma_add_one ha_ne
  rw [h2] at hg_add
  have hg_pos : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) := Real.Gamma_pos_of_pos ha_pos
  have hg_div : Real.Gamma (((n + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) =
      Real.Gamma (((m : ℝ) + n + 1) / m) / (((n + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) := by
    rw [hg_add]
    field_simp
  rw [h1, hg_div]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast
  field_simp

/-- Every positive-index coefficient of `lagrangeParamInv m` is strictly positive for `0 < m`. -/
theorem coeff_succ_lagrangeParamInv_pos {m : ℕ} (hm0 : 0 < m) (n : ℕ) :
    0 < PowerSeries.coeff (n + 1) (lagrangeParamInv m) := by
  rw [coeff_succ_lagrangeParamInv hm0]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hg1 : 0 < Real.Gamma (((m : ℝ) * n + n + 1) / m) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (((m : ℝ) + n + 1) / m) :=
    Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Geometric growth bound $c_{m, n+1} t_m^n \le 1$ at the boundary radius
$t_m = m (1 + m)^{-(m+1)/m}$. -/
theorem coeff_succ_lagrangeParamInv_mul_rpow_le_one {m : ℕ} (hm2 : 2 ≤ m) (n : ℕ) :
    PowerSeries.coeff (n + 1) (lagrangeParamInv m) *
      ((m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ n ≤ 1 := by
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  rw [lagrangeParamInv_def, PowerSeries.coeff_succ_lagrangeSeries, coeff_negBinomSeries_pow]
  simp only [map_div₀, map_one, map_add, map_natCast]
  have h1 : (1 / ((n + 1 : ℕ) : ℝ)) *
      ((ascPochhammer ℝ n).eval (((n + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) / (n.factorial : ℝ)) =
      (ascPochhammer ℝ n).eval (((n + 1 : ℕ) : ℝ) / (m : ℝ)) / (((n + 1).factorial : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have harg : ((n + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) = ((n + 1 : ℕ) : ℝ) / (m : ℝ) := by ring
    rw [harg]; field_simp
  push_cast at h1 ⊢
  rw [h1]
  have hnonneg : 0 ≤ (ascPochhammer ℝ n).eval (((n : ℝ) + 1) / (m : ℝ)) /
      (((n + 1).factorial : ℕ) : ℝ) *
      ((m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ n := by
    have hp : 0 ≤ (ascPochhammer ℝ n).eval (((n : ℝ) + 1) / (m : ℝ)) := by
      rw [ascPochhammer_eval_eq_prod_range]
      exact Finset.prod_nonneg fun j _ ↦ by positivity
    positivity
  refine le_of_pow_le_pow_left₀ hm0.ne' zero_le_one ?_
  rw [one_pow, mul_pow, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    ← Real.rpow_natCast ((1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) (n * m),
    ← Real.rpow_mul h1m_pos.le]
  have hexp : (-((m : ℝ) + 1) / m) * ((n * m : ℕ) : ℝ) = -(((m + 1) * n : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hexp, Real.rpow_neg h1m_pos.le, Real.rpow_natCast]
  have hpoch_nat : (m : ℝ) ^ n * (ascPochhammer ℝ n).eval (((n : ℝ) + 1) / (m : ℝ)) =
      ∏ j ∈ Finset.range n, (((n + 1 + m * j : ℕ) : ℝ)) := by
    have hm_prod : (m : ℝ) ^ n = ∏ _j ∈ Finset.range n, (m : ℝ) := by simp
    rw [ascPochhammer_eval_eq_prod_range, hm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; field_simp
  have hprod_pow : (∏ j ∈ Finset.range n, (((n + 1 + m * j : ℕ) : ℝ))) ^ m ≤
      ∏ j ∈ Finset.range n, ∏ r ∈ Finset.range m, (((n + 1 + m * j + r : ℕ) : ℝ)) := by
    rw [← Finset.prod_pow]
    gcongr with j _
    have hc : (((n + 1 + m * j : ℕ) : ℝ)) ^ m =
        ∏ _r ∈ Finset.range m, (((n + 1 + m * j : ℕ) : ℝ)) := by simp
    rw [hc]
    exact_mod_cast Finset.prod_le_prod fun _ _ ↦ Nat.le_add_right _ _
  have hblock : ∀ k : ℕ,
      ∏ j ∈ Finset.range k, ∏ r ∈ Finset.range m, (((n + 1 + m * j + r : ℕ) : ℝ)) =
        ∏ s ∈ Finset.range (m * k), (((n + 1 + s : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.mul_succ, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      congr 1; omega
  have hpoch_prod : (m : ℝ) ^ (m * n) *
      ((ascPochhammer ℝ n).eval (((n : ℝ) + 1) / (m : ℝ))) ^ m ≤
      ∏ s ∈ Finset.range (m * n), (((n + 1 + s : ℕ) : ℝ)) := by
    have hmul_pow : (m : ℝ) ^ (m * n) *
        ((ascPochhammer ℝ n).eval (((n : ℝ) + 1) / (m : ℝ))) ^ m =
        ((m : ℝ) ^ n * (ascPochhammer ℝ n).eval (((n : ℝ) + 1) / (m : ℝ))) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm n m]
    rw [hmul_pow, hpoch_nat, ← hblock n]
    exact hprod_pow
  have hfac_prod : (n.factorial : ℝ) *
      (∏ s ∈ Finset.range (m * n), (((n + 1 + s : ℕ) : ℝ))) =
      ((((m + 1) * n).factorial : ℕ) : ℝ) := by
    have hnat : n.factorial * (∏ s ∈ Finset.range (m * n), (n + 1 + s)) =
        ((m + 1) * n).factorial := by
      have hid : ∀ k : ℕ, n.factorial * (∏ s ∈ Finset.range k, (n + 1 + s)) =
          (n + k).factorial := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]; ring
      rw [hid (m * n)]; congr 1; ring
    exact_mod_cast hnat
  have hmultinom : ((((m + 1) * n).factorial : ℕ) : ℝ) ≤
      (n.factorial : ℝ) ^ (m + 1) * (1 + (m : ℝ)) ^ ((m + 1) * n) := by
    have hnat_all : ∀ k : ℕ, (k * n).factorial ≤ n.factorial ^ k * k ^ (k * n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (k * n) n)
        rw [Nat.add_sub_cancel_left] at hchoose
        have hbin : (k * n + n).choose (k * n) * k ^ (k * n) ≤ (k + 1) ^ ((k + 1) * n) := by
          have hexp_k : (k + 1) ^ ((k + 1) * n) = (k + 1) ^ (k * n + n) := by congr 1; ring
          rw [hexp_k, add_pow]
          have hle := Finset.single_le_sum
            (f := fun j ↦ k ^ j * 1 ^ (k * n + n - j) * ((k * n + n).choose j : ℕ))
            (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega : k * n < k * n + n + 1))
          simp only [one_pow, mul_one] at hle ⊢
          exact (Nat.mul_comm _ _).le.trans hle
        have hstep : ((k + 1) * n).factorial = (k * n + n).factorial := by congr 1; ring
        rw [hstep, ← hchoose, pow_succ']
        calc
          (k * n + n).choose (k * n) * (k * n).factorial * n.factorial
              ≤ (k * n + n).choose (k * n) * (n.factorial ^ k * k ^ (k * n)) * n.factorial := by
                gcongr
          _ = (n.factorial * n.factorial ^ k) * ((k * n + n).choose (k * n) * k ^ (k * n)) := by
                ring
          _ ≤ (n.factorial * n.factorial ^ k) * (k + 1) ^ ((k + 1) * n) := by gcongr
    have hcast : ((((m + 1) * n).factorial : ℕ) : ℝ) ≤
        ((n.factorial ^ (m + 1) * (m + 1) ^ ((m + 1) * n) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hnat_all (m + 1))
    push_cast at hcast
    rwa [add_comm (m : ℝ) 1] at hcast
  rw [div_mul_eq_mul_div, div_le_one (by positivity : (0 : ℝ) < (((n + 1).factorial : ℕ) : ℝ) ^ m),
    mul_comm n m]
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_succ : (((n + 1).factorial : ℕ) : ℝ) ^ m =
      ((n + 1 : ℝ) ^ m) * (n.factorial : ℝ) ^ m := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast; ring
  have h1_le_n1 : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ m) := one_le_pow₀ (by linarith)
  calc
    ((ascPochhammer ℝ n).eval (((n : ℝ) + 1) / (m : ℝ))) ^ m *
        ((m : ℝ) ^ (m * n) * ((1 + (m : ℝ)) ^ ((m + 1) * n))⁻¹)
        = ((m : ℝ) ^ (m * n) *
            ((ascPochhammer ℝ n).eval (((n : ℝ) + 1) / (m : ℝ))) ^ m) *
          ((1 + (m : ℝ)) ^ ((m + 1) * n))⁻¹ := by ring
    _ ≤ (∏ s ∈ Finset.range (m * n), (((n + 1 + s : ℕ) : ℝ))) *
          ((1 + (m : ℝ)) ^ ((m + 1) * n))⁻¹ := by gcongr
    _ ≤ (n.factorial : ℝ) ^ m * 1 := by
          rw [mul_one, ← mul_le_mul_iff_of_pos_left hnf_pos, ← mul_assoc, hfac_prod, ← pow_succ',
            mul_inv_le_iff₀ (by positivity)]
          exact hmultinom
    _ ≤ ((n + 1 : ℝ) ^ m) * (n.factorial : ℝ) ^ m := by
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_right h1_le_n1 (pow_nonneg hnf_pos.le m)
    _ = (((n + 1).factorial : ℕ) : ℝ) ^ m := hfac_succ.symm

/-- Formal power-series functional equation $(1 - L_m(X)) L_m(X)^m = X^m$. -/
theorem lagrangeParamInv_functional_eq {m : ℕ} (hm0 : 0 < m) :
    (1 - lagrangeParamInv m) * (lagrangeParamInv m) ^ m = (PowerSeries.X : ℝ⟦X⟧) ^ m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hpow_m : (negBinomSeries (1 / (m : ℝ))) ^ m = PowerSeries.mk (fun _ ↦ (1 : ℝ)) := by
    ext n
    rw [coeff_negBinomSeries_pow, PowerSeries.coeff_mk]
    have hm_div : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel hm_ne
    rw [hm_div, ascPochhammer_eval_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have h1_sub : (1 - (PowerSeries.X : ℝ⟦X⟧)) * (negBinomSeries (1 / (m : ℝ))) ^ m = 1 := by
    rw [hpow_m]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_self]
  have hsubst : PowerSeries.HasSubst (lagrangeParamInv m) := by
    rw [lagrangeParamInv_def]
    exact PowerSeries.hasSubst_lagrangeSeries _ _
  have h1_sub_subst := congr_arg (fun P : ℝ⟦X⟧ ↦ PowerSeries.substAlgHom hsubst P) h1_sub
  rw [map_mul, map_sub, map_one, map_pow, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hsubst] at h1_sub_subst
  have hlag : lagrangeParamInv m = (PowerSeries.X : ℝ⟦X⟧) *
      (negBinomSeries (1 / (m : ℝ))).subst (lagrangeParamInv m) := by
    rw [lagrangeParamInv_def]
    exact PowerSeries.lagrangeSeries_eq_X_mul_subst _ _
  calc
    (1 - lagrangeParamInv m) * (lagrangeParamInv m) ^ m
        = (1 - lagrangeParamInv m) *
            ((PowerSeries.X : ℝ⟦X⟧) *
              (negBinomSeries (1 / (m : ℝ))).subst (lagrangeParamInv m)) ^ m := by
            conv_lhs => rhs; rw [hlag]
    _ = ((1 - lagrangeParamInv m) *
          ((negBinomSeries (1 / (m : ℝ))).subst (lagrangeParamInv m)) ^ m) *
          (PowerSeries.X : ℝ⟦X⟧) ^ m := by
          rw [mul_pow]
          ring
    _ = 1 * (PowerSeries.X : ℝ⟦X⟧) ^ m := by rw [h1_sub_subst]
    _ = (PowerSeries.X : ℝ⟦X⟧) ^ m := one_mul _

/-- The series $\sum_{n=0}^\infty c_{m,n} r^n$ is summable whenever
$|r| < m (1 + m)^{-(m+1)/m}$. -/
theorem summable_lagrangeParamInv_eval_of_abs_lt {m : ℕ} (hm2 : 2 ≤ m) {r : ℝ}
    (hr : |r| < (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) :
    Summable (fun n : ℕ ↦ PowerSeries.coeff n (lagrangeParamInv m) * r ^ n) := by
  have hm0 : 0 < m := by omega
  set t : ℝ := (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)
  have ht_pos : 0 < t := by positivity
  have hq_nonneg : 0 ≤ |r| / t := div_nonneg (abs_nonneg r) ht_pos.le
  have hq_lt : |r| / t < 1 := (div_lt_one ht_pos).mpr hr
  have hgeom : Summable (fun n : ℕ ↦ t * (|r| / t) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hq_nonneg hq_lt).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)).mul_left t
  refine Summable.of_norm ?_
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (coeff_succ_lagrangeParamInv_pos hm0 n)]
  have hcoeff := coeff_succ_lagrangeParamInv_mul_rpow_le_one hm2 n
  have hr_eq : |r| ^ (n + 1) = (t * (|r| / t) ^ (n + 1)) * t ^ n := by
    have ht_ne : t ≠ 0 := ht_pos.ne'
    rw [div_pow, pow_succ]
    field_simp
    ring
  rw [hr_eq, mul_comm (t * (|r| / t) ^ (n + 1)), ← mul_assoc]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ t * (|r| / t) ^ (n + 1))

/-- For $|r| < m (1 + m)^{-(m+1)/m}$, the sum $L_m(r) = \sum_{n=0}^\infty c_{m,n} r^n$ satisfies
$(1 - L_m(r)) L_m(r)^m = r^m$. -/
theorem lagrangeParamInv_eval_functional_eq_of_abs_lt {m : ℕ} (hm2 : 2 ≤ m) {r : ℝ}
    (hr : |r| < (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) :
    let Lr := ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * r ^ n
    (1 - Lr) * Lr ^ m = r ^ m := by
  intro Lr
  have hm0 : 0 < m := by omega
  have hsum_L : Summable (fun n : ℕ ↦ PowerSeries.coeff n (lagrangeParamInv m) * r ^ n) :=
    summable_lagrangeParamInv_eval_of_abs_lt hm2 hr
  have hpow_eval : ∀ k : ℕ,
      Summable (fun n : ℕ ↦ PowerSeries.coeff n (lagrangeParamInv m ^ k) * r ^ n) ∧
        (∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m ^ k) * r ^ n) = Lr ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        simp only [Finset.mem_singleton] at hn
        rw [pow_zero, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
          zero_mul]
      · rw [tsum_eq_single 0]
        · simp
        · intro n hn
          rw [pow_zero, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
            zero_mul]
    | succ k ih =>
      have hterm : ∀ n : ℕ,
          (∑ p ∈ Finset.antidiagonal n,
            (PowerSeries.coeff p.1 (lagrangeParamInv m ^ k) * r ^ p.1) *
              (PowerSeries.coeff p.2 (lagrangeParamInv m) * r ^ p.2)) =
          PowerSeries.coeff n (lagrangeParamInv m ^ (k + 1)) * r ^ n := by
        intro n
        rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        rw [← hp_eq, pow_add]
        ring
      have hsum_anti0 :=
        summable_sum_mul_antidiagonal_of_summable_norm' ih.1.norm ih.1 hsum_L.norm hsum_L
      have hsum_anti : Summable (fun n : ℕ ↦
          PowerSeries.coeff n (lagrangeParamInv m ^ (k + 1)) * r ^ n) :=
        hsum_anti0.congr hterm
      have htsum_anti :=
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.1.norm hsum_L.norm
      have htsum_eq :
          (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n,
            (PowerSeries.coeff p.1 (lagrangeParamInv m ^ k) * r ^ p.1) *
              (PowerSeries.coeff p.2 (lagrangeParamInv m) * r ^ p.2)) =
          ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m ^ (k + 1)) * r ^ n :=
        tsum_congr hterm
      refine ⟨hsum_anti, ?_⟩
      rw [← htsum_eq, ← htsum_anti, ih.2, pow_succ]
  have h1 : (1 - Lr) * Lr ^ m = Lr ^ m - Lr ^ (m + 1) := by ring
  rw [h1, ← (hpow_eval m).2, ← (hpow_eval (m + 1)).2,
    ← (hpow_eval m).1.tsum_sub (hpow_eval (m + 1)).1]
  have hfun := lagrangeParamInv_functional_eq hm0
  have hcoeff_eq : ∀ n : ℕ,
      PowerSeries.coeff n (lagrangeParamInv m ^ m) * r ^ n -
        PowerSeries.coeff n (lagrangeParamInv m ^ (m + 1)) * r ^ n =
      PowerSeries.coeff n ((PowerSeries.X : ℝ⟦X⟧) ^ m) * r ^ n := by
    intro n
    have hc := congr_arg (fun P : ℝ⟦X⟧ ↦ PowerSeries.coeff n P) hfun
    rw [sub_mul, map_sub, one_mul, ← pow_succ'] at hc
    rw [← sub_mul, hc]
  simp_rw [hcoeff_eq]
  rw [tsum_eq_single m]
  · simp
  · intro n hn
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_mul]

private lemma coeff_lagrangeParamInv_nonneg {m : ℕ} (hm0 : 0 < m) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (lagrangeParamInv m) := by
  cases n with
  | zero => simp [coeff_zero_lagrangeParamInv]
  | succ n => exact (coeff_succ_lagrangeParamInv_pos hm0 n).le

private lemma tendsto_finset_sum_coeff_mul_pow (m N : ℕ) (t : ℝ) :
    Filter.Tendsto
      (fun r : ℝ ↦ ∑ n ∈ Finset.range N, PowerSeries.coeff n (lagrangeParamInv m) * r ^ n)
      (nhdsWithin t (Set.Iio t))
      (nhds (∑ n ∈ Finset.range N, PowerSeries.coeff n (lagrangeParamInv m) * t ^ n)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add
      ((continuous_const.mul (continuous_pow N)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Summability at the boundary radius $t_m = m (1 + m)^{-(m+1)/m}$. -/
theorem summable_lagrangeParamInv_eval_boundary {m : ℕ} (hm2 : 2 ≤ m) :
    Summable (fun n : ℕ ↦
      PowerSeries.coeff n (lagrangeParamInv m) *
        ((m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ n) := by
  have hm0 : 0 < m := by omega
  set t : ℝ := (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)
  have ht_pos : 0 < t := by positivity
  refine summable_of_sum_range_le
    (fun n ↦ mul_nonneg (coeff_lagrangeParamInv_nonneg hm0 n) (pow_nonneg ht_pos.le _))
    (c := 1) fun N ↦ ?_
  have hev : ∀ᶠ r : ℝ in nhdsWithin t (Set.Iio t),
      (∑ n ∈ Finset.range N, PowerSeries.coeff n (lagrangeParamInv m) * r ^ n) ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT ht_pos] with r hr
    have habs : |r| < t := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
    have hsum := summable_lagrangeParamInv_eval_of_abs_lt hm2 habs
    have hnonneg : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (lagrangeParamInv m) * r ^ n := fun n ↦
      mul_nonneg (coeff_lagrangeParamInv_nonneg hm0 n) (pow_nonneg hr.1.le _)
    have hle_tsum : (∑ n ∈ Finset.range N, PowerSeries.coeff n (lagrangeParamInv m) * r ^ n) ≤
        ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * r ^ n :=
      hsum.sum_le_tsum (Finset.range N) fun n _ ↦ hnonneg n
    set Lr := ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * r ^ n
    have hLr_pos : 0 < Lr := lt_of_lt_of_le
      (mul_pos (coeff_succ_lagrangeParamInv_pos hm0 0) (pow_pos hr.1 1))
      (le_hasSum hsum.hasSum 1 fun n _ ↦ hnonneg n)
    have hfeq := lagrangeParamInv_eval_functional_eq_of_abs_lt hm2 habs
    dsimp only at hfeq
    have hLr_le1 : Lr ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hneg : (1 - Lr) * Lr ^ m < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (pow_pos hLr_pos m)
      have hr_pos : 0 < r ^ m := pow_pos hr.1 m
      linarith
    linarith
  exact le_of_tendsto (tendsto_finset_sum_coeff_mul_pow m N t) hev

/-- Boundary upper bound $L_m(t_m) \le m / (1 + m)$ at $t_m = m (1 + m)^{-(m+1)/m}$, proved via
continuity on $[0, t_m]$ and the intermediate value theorem on $[0, r]$ for $r \in (0, t_m)$. -/
theorem tsum_lagrangeParamInv_boundary_le_div {m : ℕ} (hm2 : 2 ≤ m) :
    ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) *
      ((m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ n ≤
    (m : ℝ) / (1 + (m : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  set t : ℝ := (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)
  have ht_pos : 0 < t := by positivity
  set y₀ : ℝ := (m : ℝ) / (1 + (m : ℝ))
  have htm_eq : (1 - y₀) * y₀ ^ m = t ^ m := by
    have h1_sub : 1 - y₀ = 1 / (1 + (m : ℝ)) := by dsimp only [y₀]; field_simp; ring
    rw [h1_sub]
    dsimp only [y₀, t]
    rw [div_pow, mul_pow, ← Real.rpow_natCast ((1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) m,
      ← Real.rpow_mul h1m_pos.le]
    have hexp : (-((m : ℝ) + 1) / m) * (m : ℝ) = -(((m + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp
    rw [hexp, Real.rpow_neg h1m_pos.le, Real.rpow_natCast, div_eq_mul_inv, div_eq_mul_inv,
      pow_succ', mul_inv]
    ring
  let L : ℝ → ℝ := fun r ↦ ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * r ^ n
  have hL_cont : ContinuousOn L (Set.Icc 0 t) := by
    refine continuousOn_tsum
      (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
      (summable_lagrangeParamInv_eval_boundary hm2)
      fun n r hr ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (coeff_lagrangeParamInv_nonneg hm0 n),
      abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 n)
      (coeff_lagrangeParamInv_nonneg hm0 n)
  have hL_zero : L 0 = 0 := by
    have h0 : (fun n : ℕ ↦ PowerSeries.coeff n (lagrangeParamInv m) * (0 : ℝ) ^ n) =
        fun _ ↦ 0 := by
      ext n; cases n with | zero => simp [coeff_zero_lagrangeParamInv] | succ n => simp
    dsimp only [L]; rw [h0, tsum_zero]
  have hL_lt_of_Ioo : ∀ r ∈ Set.Ioo (0 : ℝ) t, L r < y₀ := by
    intro r hr
    by_contra hge
    push Not at hge
    obtain ⟨s, hs, hLs⟩ := intermediate_value_Icc hr.1.le
      (hL_cont.mono (Set.Icc_subset_Icc_right hr.2.le))
      ⟨by rw [hL_zero]; positivity, hge⟩
    have habs : |s| < t := by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt hr.2
    have hfeq := lagrangeParamInv_eval_functional_eq_of_abs_lt hm2 habs
    dsimp only at hfeq
    change (1 - L s) * (L s) ^ m = s ^ m at hfeq
    have hsm_lt : s ^ m < t ^ m := pow_lt_pow_left₀ (hs.2.trans_lt hr.2) hs.1 hm0.ne'
    rw [hLs, htm_eq] at hfeq
    linarith
  have hnhds_le : nhdsWithin t (Set.Iio t) ≤ nhdsWithin t (Set.Icc 0 t) :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT ht_pos) Set.Ioo_subset_Icc_self)
  have hev : ∀ᶠ r : ℝ in nhdsWithin t (Set.Iio t), L r ≤ y₀ := by
    filter_upwards [Ioo_mem_nhdsLT ht_pos] with r hr
    exact (hL_lt_of_Ioo r hr).le
  exact le_of_tendsto ((hL_cont t (Set.right_mem_Icc.mpr ht_pos.le)).mono_left hnhds_le) hev

end Papers.arxiv_2105_00135
