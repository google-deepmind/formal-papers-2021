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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_00135.Basic
public import Papers.arxiv_2105_00135.PerturbationSeries

import PaperLib.Analysis.SpecialFunctions.KGamma
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Papers.arxiv_2105_00135.LagrangeParamSeries
import Papers.arxiv_2105_00135.LagrangeSeries
import Papers.arxiv_2105_00135.PerturbationRecurrence

/-!
# Large-$m$ Asymptotic Equivalence of Perturbation Approximations and Error Bracketing

This module formalizes Corollary 1 and the Section 6 analytical claims in
Aaron Hendrickson and Claude F. Leibovici,
*Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$* (`arXiv:2105.00135v4`):

1. **Finite perturbation approximations and Corollary 1** (`pertApprox`,
   `tendsto_pertCoeff_zero`, `tendsto_pertCoeff_succ`, `tendsto_pertApprox`,
   `isEquivalent_pertApprox_minimizer`, `isEquivalent_pertApprox_minimizer_even`): for every fixed
   truncation order $n \in \mathbb{N}$, $\tilde{x}_{m,n} = \sum_{k=0}^n a_k \to -1$ as
   $m \to \infty$, so $x_m \sim \tilde{x}_{m,n}$ as $m \to \infty$ along positive even integers.
2. **Section 6 spurious root $x = 1$ and unguarded bracketing counterexamples**
   (`gPoly_eval_one`, `perturbedPoly_one_eval_one`, `one_ne_minimizer`,
   `not_abs_minimizer_sub_le_of_gPoly_mul_nonpos_unguarded`,
   `not_abs_minimizer_sub_le_of_perturbedPoly_one_mul_nonpos_unguarded`,
   `not_abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly_unguarded`,
   `not_abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one_unguarded`):
   $g_m(1) = g_{m,1}(1) = 0$ with $1 \ne x_m$ refutes the Section 6 prose claim that $x_m$ is
   the unique real root of $g_m$ and refutes unguarded $\le 0$ bracketing at $m = 2$,
   $x_{\mathrm{approx}} = 1/2$, $\delta = 1/2$, $p = 0$.
3. **Sharp sign-bracketing, `pertApprox` bounds, forward bracketing, and $10^{-p}$ relative error**
   (`strictMono_deriv_f`, `abs_minimizer_sub_le_of_deriv_f_mul_nonpos`,
   `abs_minimizer_sub_lt_of_deriv_f_mul_neg`, `abs_minimizer_sub_le_of_gPoly_mul_nonpos`,
   `abs_minimizer_sub_lt_of_gPoly_mul_neg`, `tsum_norm_pertCoeff_le_one`, `pertApprox_lt_half`,
   `pertApprox_add_five_mul_ten_pow_lt_one`,
   `abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly_pertApprox`,
   `abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one_pertApprox`,
   `deriv_f_sub_neg`, `deriv_f_add_pos`, `gPoly_eval_sub_mul_add_neg`,
   `deriv_f_mul_neg_of_abs_sub_lt`, `gPoly_mul_neg_of_abs_sub_lt`,
   `ten_pow_neg_one_le_abs_minimizer_lt_one`, `abs_sub_div_abs_minimizer_le_ten_pow`,
   `abs_sub_div_abs_minimizer_le_ten_pow_of_gPoly_pertApprox`, `exists_gPoly_sign_bracket_witness`):
   sharp two-endpoint repair $x_{\mathrm{approx}} \pm \delta \ne 1$ for $\le 0$, unguarded strict
   $< 0$ bounds, unconditional $\tilde{x}_{m,n} < 1/2$ specialization requiring no endpoint guard,
   forward sign-change and interior sufficiency at $x_m$, leading exponent $-1$, and $10^{-p}$
   relative error certification.

## Main declarations

* `Papers.arxiv_2105_00135.pertApprox`, `Papers.arxiv_2105_00135.pertApprox_def`,
  `Papers.arxiv_2105_00135.pertApprox_zero`, `Papers.arxiv_2105_00135.pertApprox_succ`,
  `Papers.arxiv_2105_00135.tendsto_pertCoeff_zero`,
  `Papers.arxiv_2105_00135.tendsto_pertCoeff_succ`,
  `Papers.arxiv_2105_00135.tendsto_pertApprox`,
  `Papers.arxiv_2105_00135.isEquivalent_pertApprox_minimizer`,
  `Papers.arxiv_2105_00135.isEquivalent_pertApprox_minimizer_even`: finite perturbation
  approximations and Corollary 1 ($x_m \sim \tilde{x}_{m,n}$ as $m \to \infty$).
* `Papers.arxiv_2105_00135.gPoly_eval_one`,
  `Papers.arxiv_2105_00135.perturbedPoly_one_eval_one`,
  `Papers.arxiv_2105_00135.one_ne_minimizer`,
  `Papers.arxiv_2105_00135.not_abs_minimizer_sub_le_of_gPoly_mul_nonpos_unguarded`,
  `Papers.arxiv_2105_00135.not_abs_minimizer_sub_le_of_perturbedPoly_one_mul_nonpos_unguarded`,
  `Papers.arxiv_2105_00135.not_abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly_unguarded`,
  `not_abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one_unguarded`:
  spurious double root $x = 1$ of $g_m$ and unguarded $\le 0$ bracketing counterexamples.
* `Papers.arxiv_2105_00135.strictMono_deriv_f`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_le_of_deriv_f_mul_nonpos`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_lt_of_deriv_f_mul_neg`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_le_of_gPoly_mul_nonpos`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_lt_of_gPoly_mul_neg`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_le_of_perturbedPoly_one_mul_nonpos`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_lt_of_perturbedPoly_one_mul_neg`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one`:
  sharp two-endpoint ($x_{\mathrm{approx}} \pm \delta \ne 1$) and unguarded strict ($< 0$)
  sign-bracketing error bounds.
* `Papers.arxiv_2105_00135.tsum_norm_pertCoeff_le_one`,
  `Papers.arxiv_2105_00135.pertApprox_lt_half`,
  `Papers.arxiv_2105_00135.pertApprox_add_five_mul_ten_pow_lt_one`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly_pertApprox`,
  `Papers.arxiv_2105_00135.abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one_pertApprox`,
  `Papers.arxiv_2105_00135.deriv_f_sub_neg`, `Papers.arxiv_2105_00135.deriv_f_add_pos`,
  `Papers.arxiv_2105_00135.gPoly_eval_sub_mul_add_neg`,
  `Papers.arxiv_2105_00135.gPoly_eval_sub_mul_add_boundary`,
  `Papers.arxiv_2105_00135.perturbedPoly_one_eval_sub_mul_add_neg`,
  `Papers.arxiv_2105_00135.deriv_f_mul_neg_of_abs_sub_lt`,
  `Papers.arxiv_2105_00135.gPoly_mul_neg_of_abs_sub_lt`,
  `Papers.arxiv_2105_00135.perturbedPoly_one_mul_neg_of_abs_sub_lt`,
  `Papers.arxiv_2105_00135.ten_pow_neg_one_le_abs_minimizer_lt_one`,
  `Papers.arxiv_2105_00135.abs_sub_div_abs_minimizer_le_ten_pow`,
  `Papers.arxiv_2105_00135.abs_sub_div_abs_minimizer_le_ten_pow_of_gPoly`,
  `Papers.arxiv_2105_00135.abs_sub_div_abs_minimizer_le_ten_pow_of_perturbedPoly_one`,
  `Papers.arxiv_2105_00135.abs_sub_div_abs_minimizer_le_ten_pow_of_gPoly_pertApprox`,
  `Papers.arxiv_2105_00135.abs_sub_div_abs_minimizer_le_ten_pow_of_perturbedPoly_one_pertApprox`,
  `Papers.arxiv_2105_00135.exists_gPoly_sign_bracket_witness`: unconditional
  $\tilde{x}_{m,n} < 1/2$ specialization, forward/interior bracketing, $10^{-p}$ relative error
  certification, and non-vacuity witness.

## Source correspondence

* `hendrickson_leibovici_manuscript.tex` (`arXiv:2105.00135v4`):
  * Section 5, Corollary 1 (``): `pertApprox`,
    `tendsto_pertCoeff_zero`, `tendsto_pertCoeff_succ`, `tendsto_pertApprox`,
    `isEquivalent_pertApprox_minimizer`, `isEquivalent_pertApprox_minimizer_even`.
  * Section 6 (``): sign-bracketing error bounds, forward sign
    change around $x_m$, leading exponent $-1$ (`ten_pow_neg_one_le_abs_minimizer_lt_one`), and
    $10^{-p}$ significant-digits relative error bounds (`abs_sub_div_abs_minimizer_le_ten_pow`,
    `abs_sub_div_abs_minimizer_le_ten_pow_of_gPoly_pertApprox`,
    `abs_sub_div_abs_minimizer_le_ten_pow_of_perturbedPoly_one_pertApprox`).

## Formalization notes

* **Section 6 uniqueness remark on $g_m$ (`hendrickson_leibovici_manuscript.tex:396`,
  `arXiv:2105.00135v4`)**: The prose claim that $x_m$ is the unique real root of
  $g_m(x) = x^m(1 - x + 1/m) - 1/m$ overlooks the double root at $x = 1$ (`gPoly_eval_one`,
  `perturbedPoly_one_eval_one`, `one_ne_minimizer`). For arbitrary $x_{\mathrm{approx}}$,
  unguarded $\le 0$ bracketing fails at $m = 2$, $x_{\mathrm{approx}} = 1/2$, $\delta = 1/2$,
  $p = 0$ (`not_abs_minimizer_sub_le_of_gPoly_mul_nonpos_unguarded` and variants); excluding
  $x_{\mathrm{approx}} \pm \delta \ne 1$ repairs the general $\le 0$ statement, strict $< 0$
  requires no endpoint guard, and $\tilde{x}_{m,n} < 1/2$ (`pertApprox_lt_half`) certifies the
  unconditional $5 \cdot 10^{-(p+1)}$ specialization.
* **Section 6 numerical experiments**: The empirical `Mathematica` regression fit
  $R_4(n) < 5 \times 10^{-(2+0.759n)}$, heuristic $n^* = \max\{0, \lceil (q-2)/0.759 \rceil\}$,
  `Figure 1`, `Figure 2`, and `Table 1` are non-theorem numerical illustrations.
-/

public section

namespace Papers.arxiv_2105_00135

/-! ### Partial-sum approximations and Corollary 1 -/

/-- The $n$-th order perturbation approximation
$\tilde{x}_{m,n} = \sum_{k=0}^n a_k$ (Corollary 1). -/
@[expose]
noncomputable def pertApprox (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), pertCoeff m k

theorem pertApprox_def (m n : ℕ) :
    pertApprox m n = ∑ k ∈ Finset.range (n + 1), pertCoeff m k := rfl

@[simp]
theorem pertApprox_zero (m : ℕ) : pertApprox m 0 = pertCoeff m 0 := by simp [pertApprox]

theorem pertApprox_succ (m n : ℕ) :
    pertApprox m (n + 1) = pertApprox m n + pertCoeff m (n + 1) := by
  rw [pertApprox, Finset.sum_range_succ, pertApprox]

/-- Leading perturbation coefficient limit: $\lim_{m \to \infty} a_0 = -1$. -/
theorem tendsto_pertCoeff_zero :
    Filter.Tendsto (fun m : ℕ ↦ pertCoeff m 0) Filter.atTop (nhds (-1)) := by
  have hlog : Filter.Tendsto (fun m : ℕ ↦ Real.log (1 + 2 * (m : ℝ)) / (m : ℝ))
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) + 2 * (m : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        let ⟨N, hN⟩ := exists_nat_ge b
        ⟨N, fun m hm ↦ by have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith⟩
    have h3 : Filter.Tendsto (fun m : ℕ ↦ 3 * (Real.log (1 + 2 * (m : ℝ)) / (1 + 2 * (m : ℝ))))
        Filter.atTop (nhds 0) := by simpa using (hbase.comp hcomp).const_mul 3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact div_nonneg (Real.log_nonneg (by linarith)) hm_pos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have h12m_pos : (0 : ℝ) < 1 + 2 * (m : ℝ) := by positivity
      have hlog_nn : 0 ≤ Real.log (1 + 2 * (m : ℝ)) := Real.log_nonneg (by linarith)
      have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      rw [mul_div_assoc', div_le_div_iff₀ hm_pos h12m_pos]; nlinarith
  have hexp : Filter.Tendsto
      (fun m : ℕ ↦ -Real.exp (-(Real.log (1 + 2 * (m : ℝ)) / (m : ℝ))))
      Filter.atTop (nhds (-1)) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp (by simpa using hlog.neg)
    rw [Real.exp_zero] at h1; exact h1.neg
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have h12m_pos : (0 : ℝ) < 1 + 2 * (m : ℝ) := by positivity
  rw [pertCoeff_zero, Real.rpow_def_of_pos h12m_pos]; congr 2; ring

private lemma ascPochhammer_eval_eq_prod_range' (k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ k).eval a = ∏ j ∈ Finset.range k, (a + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Higher-order perturbation coefficients vanish:
$\lim_{m \to \infty} a_k = 0$ for all $k \ge 1$. -/
theorem tendsto_pertCoeff_succ {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun m : ℕ ↦ pertCoeff m k) Filter.atTop (nhds 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have habs_lim : Filter.Tendsto (fun m : ℕ ↦ |pertCoeff m (n + 1)|) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun m : ℕ ↦ ((n + 2 : ℝ) * (2 * (n : ℝ) + 2) ^ n) / (m : ℝ))
          Filter.atTop (nhds 0))
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have h12m_ge1 : (1 : ℝ) ≤ 1 + 2 * (m : ℝ) := by linarith
    have h12m_pos : (0 : ℝ) < 1 + 2 * (m : ℝ) := by positivity
    rw [pertCoeff_succ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (2 * (n : ℝ) + 2) ^ n / (m : ℝ))
        fun l hl ↦ ?_).trans_eq ?_)
    · have hln : l ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hα_pos : 0 < (l : ℝ) + (m : ℝ) + 1 := by positivity
      have hkpoch_nn : 0 ≤ Real.kPochhammer (m : ℝ) ((l : ℝ) + m + 1) n := by
        rw [Real.kPochhammer_natCast_eq_pow_mul_ascPochhammer hm_pos hα_pos n,
          ascPochhammer_eval_eq_prod_range']
        exact mul_nonneg (pow_nonneg hm_pos.le n) (Finset.prod_nonneg fun i _ ↦ by positivity)
      have hkpoch_le : Real.kPochhammer (m : ℝ) ((l : ℝ) + m + 1) n ≤
          (m : ℝ) ^ n * (2 * (n : ℝ) + 2) ^ n := by
        rw [Real.kPochhammer_natCast_eq_pow_mul_ascPochhammer hm_pos hα_pos n]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm_pos.le n)
        rw [ascPochhammer_eval_eq_prod_range']
        have hprod_bound : ∀ r : ℕ, r ≤ n →
            ∏ i ∈ Finset.range r, (((l : ℝ) + (m : ℝ) + 1) / (m : ℝ) + (i : ℝ)) ≤
              (2 * (n : ℝ) + 2) ^ r := by
          intro r; induction r with
          | zero => intro _; simp
          | succ r ihr =>
            intro hrn; rw [Finset.prod_range_succ, pow_succ]
            have hfac_le : ((l : ℝ) + (m : ℝ) + 1) / (m : ℝ) + (r : ℝ) ≤ 2 * (n : ℝ) + 2 := by
              have hl_cast : (l : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hln
              have hr_cast : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
              have h1 := mul_le_mul_of_nonneg_left hm_ge1 (by positivity : (0 : ℝ) ≤ n + 2)
              have h2 := mul_le_mul_of_nonneg_right hr_cast hm_pos.le
              rw [div_add' _ _ _ hm_pos.ne', div_le_iff₀ hm_pos]; nlinarith
            exact mul_le_mul (ihr (by omega)) hfac_le (by positivity) (by positivity)
        exact hprod_bound n le_rfl
      have hfac_ge : (1 : ℝ) ≤ (l.factorial : ℝ) * ((n + 1 - l).factorial : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.factorial_pos l) (Nat.factorial_pos (n + 1 - l))
      have hcoeff_le : Real.kPochhammer (m : ℝ) ((l : ℝ) + m + 1) n /
          ((l.factorial : ℝ) * ((n + 1 - l).factorial : ℝ)) ≤
          (m : ℝ) ^ n * (2 * (n : ℝ) + 2) ^ n :=
        (div_le_self hkpoch_nn hfac_ge).trans hkpoch_le
      have hpow_abs : |(-(1 + 2 * (m : ℝ)) ^ (-1 / (m : ℝ))) ^ (m * (n + 1) + l + 1)| ≤
          ((m : ℝ) ^ (n + 1))⁻¹ := by
        rw [abs_pow, abs_neg, abs_of_pos (by positivity),
          ← Real.rpow_natCast _ (m * (n + 1) + l + 1), ← Real.rpow_mul h12m_pos.le]
        have hexp_le : (-1 / (m : ℝ)) * ((m * (n + 1) + l + 1 : ℕ) : ℝ) ≤
            -((n + 1 : ℕ) : ℝ) := by
          push_cast
          rw [show -1 / (m : ℝ) = -((1 : ℝ) / (m : ℝ)) by ring, neg_mul, neg_le_neg_iff,
            div_mul_eq_mul_div, le_div_iff₀ hm_pos]
          have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
          nlinarith
        refine (Real.rpow_le_rpow_of_exponent_le h12m_ge1 hexp_le).trans ?_
        rw [Real.rpow_neg h12m_pos.le, Real.rpow_natCast,
          inv_le_inv₀ (pow_pos h12m_pos _) (pow_pos hm_pos _)]
        exact pow_le_pow_left₀ hm_pos.le (by linarith) (n + 1)
      rw [abs_mul, abs_of_nonneg (div_nonneg hkpoch_nn (by positivity))]
      refine (mul_le_mul hcoeff_le hpow_abs (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [pow_succ]
      have hm_pow_ne : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hm_pos.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs_lim

/-- Every $n$-th order perturbation approximation converges to $-1$ as $m \to \infty$:
$\lim_{m \to \infty} \tilde{x}_{m,n} = -1$. -/
theorem tendsto_pertApprox (n : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ pertApprox m n) Filter.atTop (nhds (-1)) := by
  induction n with
  | zero => simpa only [pertApprox_zero] using tendsto_pertCoeff_zero
  | succ n ih =>
    have hsum := ih.add (tendsto_pertCoeff_succ (Nat.succ_pos n))
    rw [add_zero] at hsum; exact hsum.congr fun m ↦ (pertApprox_succ m n).symm

/-- **Corollary 1** (`cor:xmn_is_asymptotically_exact`): for every truncation order
$n \in \mathbb{N}$, $x_m \sim \tilde{x}_{m,n}$ as $m \to \infty$ along positive even integers
$m = 2(k + 1)$. -/
theorem isEquivalent_pertApprox_minimizer (n : ℕ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun m : ℕ ↦ minimizer (even_two_mul (m + 1)) (by positivity))
      (fun m : ℕ ↦ pertApprox (2 * (m + 1)) n) := by
  have hsub : Filter.Tendsto (fun m : ℕ ↦ 2 * (m + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m : ℕ ↦ (by omega : m ≤ 2 * (m + 1)))
      (Filter.tendsto_id (α := ℕ))
  have hdiv : Filter.Tendsto
      (fun m : ℕ ↦ minimizer (even_two_mul (m + 1)) (by positivity) /
        pertApprox (2 * (m + 1)) n)
      Filter.atTop (nhds 1) := by
    have h := tendsto_minimizer.div ((tendsto_pertApprox n).comp hsub) (by norm_num)
    rwa [show (-1 : ℝ) / (-1 : ℝ) = 1 by norm_num] at h
  exact Asymptotics.isEquivalent_of_tendsto_one hdiv

/-- **Corollary 1** (`cor:xmn_is_asymptotically_exact`, even-subtype form): for every truncation
order $n \in \mathbb{N}$, $x_m \sim \tilde{x}_{m,n}$ as $m \to \infty$ along the subtype
$\{m : \mathbb{N} \mid \mathrm{Even}\ m \wedge 0 < m\}$. -/
theorem isEquivalent_pertApprox_minimizer_even (n : ℕ) :
    Asymptotics.IsEquivalent (Filter.comap Subtype.val Filter.atTop)
      (fun m : {m : ℕ // Even m ∧ 0 < m} ↦ minimizer m.2.1 m.2.2)
      (fun m : {m : ℕ // Even m ∧ 0 < m} ↦ pertApprox m.1 n) := by
  have hdiv : Filter.Tendsto
      (fun m : {m : ℕ // Even m ∧ 0 < m} ↦ minimizer m.2.1 m.2.2 / pertApprox m.1 n)
      (Filter.comap Subtype.val Filter.atTop) (nhds 1) := by
    have h := tendsto_minimizer_even.div
      ((tendsto_pertApprox n).comp Filter.tendsto_comap) (by norm_num)
    rwa [show (-1 : ℝ) / (-1 : ℝ) = 1 by norm_num] at h
  exact Asymptotics.isEquivalent_of_tendsto_one hdiv

/-! ### Section 6 sign-bracketing error bound -/

private lemma hasDerivAt_f (m : ℕ) (x : ℝ) : HasDerivAt (f m) (deriv (f m) x) x := by
  rw [deriv_f_eq_eval_derivative]; exact (fPoly m).hasDerivAt x

private lemma deriv_f_secant_bounds {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {a b : ℝ} (hab : a < b) :
    deriv (f m) a ≤ (f m b - f m a) / (b - a) ∧
      (f m b - f m a) / (b - a) ≤ deriv (f m) b := by
  have hsc := f_strictConvexOn hm hm0
  have hba : 0 < b - a := sub_pos.mpr hab
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
  refine ⟨(le_div_iff₀ hba).mpr ?_, ?_⟩
  · have hd : HasDerivAt (fun t : ℝ ↦ f m (a + t * (b - a))) (deriv (f m) a * (b - a)) 0 := by
      have ha_eq : a + (0 : ℝ) * (b - a) = a := by ring
      have hc := HasDerivAt.comp (0 : ℝ) (ha_eq ▸ hasDerivAt_f m a)
        (((hasDerivAt_id (0 : ℝ)).mul_const (b - a)).const_add a)
      convert hc using 1
      · ext t; simp only [Function.comp_apply, id_eq]
      · simp only [ha_eq, one_mul]
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (f m (a + t * (b - a)) - f m a) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (f m) a * (b - a))) :=
      hd.tendsto_slope_zero_right.congr fun t ↦ by
        simp only [zero_mul, add_zero, zero_add, smul_eq_mul, div_eq_inv_mul]
    refine le_of_tendsto hlim ?_
    filter_upwards [hIoo] with t ht
    have hconv := hsc.2 (Set.mem_univ a) (Set.mem_univ b) hab.ne
      (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [show (1 - t) • a + t • b = a + t * (b - a) by simp [smul_eq_mul]; ring,
      smul_eq_mul, smul_eq_mul] at hconv
    rw [div_le_iff₀ ht.1]; linarith
  · have hd : HasDerivAt (fun t : ℝ ↦ f m (b - t * (b - a))) (-(deriv (f m) b * (b - a))) 0 := by
      have hb_eq : b - (0 : ℝ) * (b - a) = b := by ring
      have hc := HasDerivAt.comp (0 : ℝ) (hb_eq ▸ hasDerivAt_f m b)
        (((hasDerivAt_id (0 : ℝ)).mul_const (b - a)).const_sub b)
      convert hc using 1
      · ext t; simp only [Function.comp_apply, id_eq]
      · simp only [hb_eq, one_mul]; ring
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (f m (b - t * (b - a)) - f m b) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(deriv (f m) b * (b - a)))) :=
      hd.tendsto_slope_zero_right.congr fun t ↦ by
        simp only [zero_mul, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul]
    have hle : -(deriv (f m) b * (b - a)) ≤ f m a - f m b := by
      refine le_of_tendsto hlim ?_
      filter_upwards [hIoo] with t ht
      have hconv := hsc.2 (Set.mem_univ a) (Set.mem_univ b) hab.ne
        ht.1 (sub_pos.mpr ht.2) (add_sub_cancel t 1)
      rw [show t • a + (1 - t) • b = b - t * (b - a) by simp [smul_eq_mul]; ring,
        smul_eq_mul, smul_eq_mul] at hconv
      rw [div_le_iff₀ ht.1]; linarith
    rw [div_le_iff₀ hba]; linarith

/-- For every positive even $m$, the derivative $f_m'$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_deriv_f {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    StrictMono (deriv (f m)) := by
  intro a b hab
  have hsc := f_strictConvexOn hm hm0
  set mid : ℝ := (a + b) / 2
  have ha_mid : a < mid := by dsimp [mid]; linarith
  have hmid_b : mid < b := by dsimp [mid]; linarith
  have hmid_val : f m mid < (f m a + f m b) / 2 := by
    have hconv := hsc.2 (Set.mem_univ a) (Set.mem_univ b) hab.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = mid by dsimp [mid]; simp; ring,
      smul_eq_mul, smul_eq_mul] at hconv; linarith
  have h1 := (deriv_f_secant_bounds hm hm0 ha_mid).1
  have h2 := (deriv_f_secant_bounds hm hm0 hmid_b).2
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [show mid - a = (b - a) / 2 by dsimp [mid]; ring, div_div_eq_mul_div,
    le_div_iff₀ hba_pos] at h1
  rw [show b - mid = (b - a) / 2 by dsimp [mid]; ring, div_div_eq_mul_div,
    div_le_iff₀ hba_pos] at h2
  exact lt_of_mul_lt_mul_right (by linarith : deriv (f m) a * (b - a) < deriv (f m) b * (b - a))
    hba_pos.le

/-- Derivative sign-bracketing error bound: if $f_m'(x_{\mathrm{approx}} - \delta)$ and
$f_m'(x_{\mathrm{approx}} + \delta)$ have opposite signs (or one vanishes) for $\delta \ge 0$,
then $|x_m - x_{\mathrm{approx}}| \le \delta$. -/
theorem abs_minimizer_sub_le_of_deriv_f_mul_nonpos {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox δ : ℝ} (hδ : 0 ≤ δ)
    (hsign : deriv (f m) (xApprox - δ) * deriv (f m) (xApprox + δ) ≤ 0) :
    |minimizer hm hm0 - xApprox| ≤ δ := by
  have hmono := strictMono_deriv_f hm hm0
  have hd0 := deriv_f_minimizer hm hm0
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    linarith [mul_pos (hd0 ▸ hmono (by linarith) : 0 < deriv (f m) (xApprox - δ))
      (hd0 ▸ hmono (by linarith) : 0 < deriv (f m) (xApprox + δ))]
  · by_contra hgt; push Not at hgt
    linarith [mul_pos_of_neg_of_neg (hd0 ▸ hmono (by linarith) : deriv (f m) (xApprox - δ) < 0)
      (hd0 ▸ hmono (by linarith) : deriv (f m) (xApprox + δ) < 0)]

/-- Strict derivative sign-bracketing error bound: if $f_m'(x_{\mathrm{approx}} - \delta)$ and
$f_m'(x_{\mathrm{approx}} + \delta)$ have strictly opposite signs for $\delta \ge 0$, then
$|x_m - x_{\mathrm{approx}}| < \delta$. -/
theorem abs_minimizer_sub_lt_of_deriv_f_mul_neg {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox δ : ℝ} (hδ : 0 ≤ δ)
    (hsign : deriv (f m) (xApprox - δ) * deriv (f m) (xApprox + δ) < 0) :
    |minimizer hm hm0 - xApprox| < δ := by
  have hmono := strictMono_deriv_f hm hm0
  have hd0 := deriv_f_minimizer hm hm0
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hl : 0 ≤ deriv (f m) (xApprox - δ) :=
      hd0 ▸ hmono.monotone (by linarith : minimizer hm hm0 ≤ xApprox - δ)
    have hr : 0 ≤ deriv (f m) (xApprox + δ) :=
      hd0 ▸ hmono.monotone (by linarith : minimizer hm hm0 ≤ xApprox + δ)
    linarith [mul_nonneg hl hr]
  · by_contra hge; push Not at hge
    have hl : deriv (f m) (xApprox - δ) ≤ 0 :=
      hd0 ▸ hmono.monotone (by linarith : xApprox - δ ≤ minimizer hm hm0)
    have hr : deriv (f m) (xApprox + δ) ≤ 0 :=
      hd0 ▸ hmono.monotone (by linarith : xApprox + δ ≤ minimizer hm hm0)
    linarith [mul_nonneg_of_nonpos_of_nonpos hl hr]

/-- Double root of $g_m$ at $x = 1$: $g_m(1) = 0$ for all $m \in \mathbb{N}$ (showing $x_m$ is not
the unique real root of $g_m$ asserted in `hendrickson_leibovici_manuscript.tex:396`). -/
theorem gPoly_eval_one (m : ℕ) : (gPoly m).eval 1 = 0 := by
  rw [gPoly_eval, one_pow, one_pow]
  push_cast
  ring

/-- The perturbed polynomial $g_{m,1}$ also vanishes at $x = 1$ for all $m > 0$. -/
theorem perturbedPoly_one_eval_one {m : ℕ} (hm0 : 0 < m) : (perturbedPoly m 1).eval 1 = 0 := by
  rw [perturbedPoly_one_eval hm0, gPoly_eval_one, mul_zero]

/-- $1 \ne x_m$ for every positive even $m$, so $x = 1$ is a genuine spurious real root of $g_m$. -/
theorem one_ne_minimizer {m : ℕ} (hm : Even m) (hm0 : 0 < m) : (1 : ℝ) ≠ minimizer hm hm0 := by
  linarith [(minimizer_mem_Ioc hm hm0).2]

/-- **Section 6 counterexample (`gPoly`)**: the unguarded nonpositive-product bracketing test
$g_m(x_{\mathrm{approx}} - \delta)\,g_m(x_{\mathrm{approx}} + \delta) \le 0$ does not imply
$|x_m - x_{\mathrm{approx}}| \le \delta$ for arbitrary $x_{\mathrm{approx}} \in \mathbb{R}$,
because $g_m(1) = 0$ (witnessed at $m = 2$, $x_{\mathrm{approx}} = 1/2$, $\delta = 1/2$). -/
theorem not_abs_minimizer_sub_le_of_gPoly_mul_nonpos_unguarded :
    ∃ (m : ℕ) (hm : Even m) (hm0 : 0 < m) (xApprox δ : ℝ),
      0 ≤ δ ∧ (gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ) ≤ 0 ∧
        ¬ |minimizer hm hm0 - xApprox| ≤ δ := by
  refine ⟨2, even_two, zero_lt_two, 1 / 2, 1 / 2, by norm_num, ?_, ?_⟩
  · have hadd : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hadd, gPoly_eval_one, mul_zero]
  · have hx2 : minimizer even_two zero_lt_two = -1 / 2 := minimizer_two
    rw [hx2]
    norm_num

/-- **Section 6 counterexample (`perturbedPoly`)**: the unguarded $\le 0$ bracketing test for
$g_{m,1}$ fails at $m = 2$, $x_{\mathrm{approx}} = 1/2$, $\delta = 1/2$ since $g_{2,1}(1) = 0$. -/
theorem not_abs_minimizer_sub_le_of_perturbedPoly_one_mul_nonpos_unguarded :
    ∃ (m : ℕ) (hm : Even m) (hm0 : 0 < m) (xApprox δ : ℝ),
      0 ≤ δ ∧
        (perturbedPoly m 1).eval (xApprox - δ) * (perturbedPoly m 1).eval (xApprox + δ) ≤ 0 ∧
        ¬ |minimizer hm hm0 - xApprox| ≤ δ := by
  refine ⟨2, even_two, zero_lt_two, 1 / 2, 1 / 2, by norm_num, ?_, ?_⟩
  · have hadd : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hadd, perturbedPoly_one_eval_one zero_lt_two, mul_zero]
  · have hx2 : minimizer even_two zero_lt_two = -1 / 2 := minimizer_two
    rw [hx2]
    norm_num

/-- **Section 6 significant-digits counterexample (`gPoly`, $p = 0$)**: the unguarded $\le 0$
significant-digits test fails at $m = 2$, $x_{\mathrm{approx}} = 1/2$, $p = 0$
($5 \cdot 10^{-1} = 1/2$). -/
theorem not_abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly_unguarded :
    ∃ (m : ℕ) (hm : Even m) (hm0 : 0 < m) (xApprox : ℝ) (p : ℕ),
      (gPoly m).eval (xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
        (gPoly m).eval (xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0 ∧
        ¬ |minimizer hm hm0 - xApprox| ≤ 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) := by
  refine ⟨2, even_two, zero_lt_two, 1 / 2, 0, ?_, ?_⟩
  · have hδ : 5 * (10 : ℝ) ^ (-((0 : ℕ) + 1 : ℤ)) = 1 / 2 := by norm_num
    have hadd : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hδ, hadd, gPoly_eval_one, mul_zero]
  · have hδ : 5 * (10 : ℝ) ^ (-((0 : ℕ) + 1 : ℤ)) = 1 / 2 := by norm_num
    rw [hδ, minimizer_two]
    norm_num

/-- **Section 6 significant-digits counterexample (`perturbedPoly`, $p = 0$)**: the unguarded
$\le 0$ significant-digits test fails at $m = 2$, $x_{\mathrm{approx}} = 1/2$, $p = 0$. -/
theorem not_abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one_unguarded :
    ∃ (m : ℕ) (hm : Even m) (hm0 : 0 < m) (xApprox : ℝ) (p : ℕ),
      (perturbedPoly m 1).eval (xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
        (perturbedPoly m 1).eval (xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0 ∧
        ¬ |minimizer hm hm0 - xApprox| ≤ 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) := by
  refine ⟨2, even_two, zero_lt_two, 1 / 2, 0, ?_, ?_⟩
  · have hδ : 5 * (10 : ℝ) ^ (-((0 : ℕ) + 1 : ℤ)) = 1 / 2 := by norm_num
    have hadd : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hδ, hadd, perturbedPoly_one_eval_one zero_lt_two, mul_zero]
  · have hδ : 5 * (10 : ℝ) ^ (-((0 : ℕ) + 1 : ℤ)) = 1 / 2 := by norm_num
    rw [hδ, minimizer_two]
    norm_num

/-- **Section 6 sign-bracketing error bound (sharp repair)** (`sec:numerical analysis`, p. 8):
for positive even $m$, $\delta \ge 0$, and endpoints $x_{\mathrm{approx}} \pm \delta \ne 1$
(the sharp exclusion of the spurious double root $g_m(1) = 0$), if
$g_m(x_{\mathrm{approx}} - \delta)\,g_m(x_{\mathrm{approx}} + \delta) \le 0$, then
$|x_m - x_{\mathrm{approx}}| \le \delta$. -/
theorem abs_minimizer_sub_le_of_gPoly_mul_nonpos {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox δ : ℝ} (hδ : 0 ≤ δ) (hx_left : xApprox - δ ≠ 1) (hx_right : xApprox + δ ≠ 1)
    (hsign : (gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ) ≤ 0) :
    |minimizer hm hm0 - xApprox| ≤ δ := by
  have hsq_pos : 0 < (1 - (xApprox - δ)) ^ 2 * (1 - (xApprox + δ)) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_left.symm))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_right.symm))
  have hd_sign : deriv (f m) (xApprox - δ) * deriv (f m) (xApprox + δ) ≤ 0 := by
    rw [deriv_f_eq_gPoly_div hx_left m, deriv_f_eq_gPoly_div hx_right m, div_mul_div_comm]
    exact div_nonpos_of_nonpos_of_nonneg hsign hsq_pos.le
  exact abs_minimizer_sub_le_of_deriv_f_mul_nonpos hm hm0 hδ hd_sign

/-- **Section 6 strict sign-bracketing error bound (`gPoly`, unguarded)**: if
$g_m(x_{\mathrm{approx}} - \delta)\,g_m(x_{\mathrm{approx}} + \delta) < 0$ for $\delta \ge 0$, then
$|x_m - x_{\mathrm{approx}}| < \delta$ with no endpoint exclusion required. -/
theorem abs_minimizer_sub_lt_of_gPoly_mul_neg {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox δ : ℝ} (hδ : 0 ≤ δ)
    (hsign : (gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ) < 0) :
    |minimizer hm hm0 - xApprox| < δ := by
  have hx_left : xApprox - δ ≠ 1 := by
    intro h
    rw [h, gPoly_eval_one, zero_mul] at hsign
    exact lt_irrefl 0 hsign
  have hx_right : xApprox + δ ≠ 1 := by
    intro h
    rw [h, gPoly_eval_one, mul_zero] at hsign
    exact lt_irrefl 0 hsign
  have hsq_pos : 0 < (1 - (xApprox - δ)) ^ 2 * (1 - (xApprox + δ)) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_left.symm))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_right.symm))
  have hd_sign : deriv (f m) (xApprox - δ) * deriv (f m) (xApprox + δ) < 0 := by
    rw [deriv_f_eq_gPoly_div hx_left m, deriv_f_eq_gPoly_div hx_right m, div_mul_div_comm]
    exact div_neg_of_neg_of_pos hsign hsq_pos
  exact abs_minimizer_sub_lt_of_deriv_f_mul_neg hm hm0 hδ hd_sign

/-- **Section 6 sign-bracketing error bound (sharp repair)** in terms of
$g_{m,1}(x) = -(1/m) g_m(x)$: for positive even $m$, $\delta \ge 0$, and
$x_{\mathrm{approx}} \pm \delta \ne 1$, if
$g_{m,1}(x_{\mathrm{approx}} - \delta)\,g_{m,1}(x_{\mathrm{approx}} + \delta) \le 0$, then
$|x_m - x_{\mathrm{approx}}| \le \delta$. -/
theorem abs_minimizer_sub_le_of_perturbedPoly_one_mul_nonpos {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox δ : ℝ} (hδ : 0 ≤ δ) (hx_left : xApprox - δ ≠ 1) (hx_right : xApprox + δ ≠ 1)
    (hsign : (perturbedPoly m 1).eval (xApprox - δ) *
      (perturbedPoly m 1).eval (xApprox + δ) ≤ 0) :
    |minimizer hm hm0 - xApprox| ≤ δ := by
  rw [perturbedPoly_one_eval hm0, perturbedPoly_one_eval hm0] at hsign
  have hmul :
      (-(1 / (m : ℝ)) * (gPoly m).eval (xApprox - δ)) *
        (-(1 / (m : ℝ)) * (gPoly m).eval (xApprox + δ)) =
      (1 / (m : ℝ)) ^ 2 *
        ((gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ)) := by
    ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hc_pos : 0 < (1 / (m : ℝ)) ^ 2 := by positivity
  have hg_sign : (gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ) ≤ 0 :=
    nonpos_of_mul_nonpos_right (hmul ▸ hsign) hc_pos
  exact abs_minimizer_sub_le_of_gPoly_mul_nonpos hm hm0 hδ hx_left hx_right hg_sign

/-- **Section 6 strict sign-bracketing error bound (`perturbedPoly`, unguarded)**: if
$g_{m,1}(x_{\mathrm{approx}} - \delta)\,g_{m,1}(x_{\mathrm{approx}} + \delta) < 0$ for $\delta \ge
0$,
then $|x_m - x_{\mathrm{approx}}| < \delta$ with no endpoint exclusion required. -/
theorem abs_minimizer_sub_lt_of_perturbedPoly_one_mul_neg {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox δ : ℝ} (hδ : 0 ≤ δ)
    (hsign : (perturbedPoly m 1).eval (xApprox - δ) *
      (perturbedPoly m 1).eval (xApprox + δ) < 0) :
    |minimizer hm hm0 - xApprox| < δ := by
  rw [perturbedPoly_one_eval hm0, perturbedPoly_one_eval hm0] at hsign
  have hmul :
      (-(1 / (m : ℝ)) * (gPoly m).eval (xApprox - δ)) *
        (-(1 / (m : ℝ)) * (gPoly m).eval (xApprox + δ)) =
      (1 / (m : ℝ)) ^ 2 *
        ((gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ)) := by
    ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hc_pos : 0 < (1 / (m : ℝ)) ^ 2 := by positivity
  have hg_sign : (gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ) < 0 :=
    neg_of_mul_neg_right (hmul ▸ hsign) hc_pos.le
  exact abs_minimizer_sub_lt_of_gPoly_mul_neg hm hm0 hδ hg_sign

/-- **Section 6 significant-digits certification bound (sharp repair)** (`sec:numerical analysis`,
p. 8): for positive even $m$ and $p \in \mathbb{N}$, if
$x_{\mathrm{approx}} \pm 5 \cdot 10^{-(p+1)} \ne 1$ and
$g_m(x_{\mathrm{approx}} - 5 \cdot 10^{-(p+1)})\,
g_m(x_{\mathrm{approx}} + 5 \cdot 10^{-(p+1)}) \le 0$, then
$|x_m - x_{\mathrm{approx}}| \le 5 \cdot 10^{-(p+1)}$. -/
theorem abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox : ℝ} (p : ℕ)
    (hx_left : xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) ≠ 1)
    (hx_right : xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) ≠ 1)
    (hsign : (gPoly m).eval (xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
      (gPoly m).eval (xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0) :
    |minimizer hm hm0 - xApprox| ≤ 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) :=
  abs_minimizer_sub_le_of_gPoly_mul_nonpos hm hm0 (by positivity) hx_left hx_right hsign

/-- **Section 6 significant-digits certification bound (sharp repair)** in terms of $g_{m,1}$: for
positive even $m$ and $p \in \mathbb{N}$, if
$x_{\mathrm{approx}} \pm 5 \cdot 10^{-(p+1)} \ne 1$ and
$g_{m,1}(x_{\mathrm{approx}} - 5 \cdot 10^{-(p+1)})\,
g_{m,1}(x_{\mathrm{approx}} + 5 \cdot 10^{-(p+1)}) \le 0$, then
$|x_m - x_{\mathrm{approx}}| \le 5 \cdot 10^{-(p+1)}$. -/
theorem abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one {m : ℕ} (hm : Even m)
    (hm0 : 0 < m) {xApprox : ℝ} (p : ℕ)
    (hx_left : xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) ≠ 1)
    (hx_right : xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) ≠ 1)
    (hsign : (perturbedPoly m 1).eval (xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
      (perturbedPoly m 1).eval (xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0) :
    |minimizer hm hm0 - xApprox| ≤ 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) :=
  abs_minimizer_sub_le_of_perturbedPoly_one_mul_nonpos hm hm0 (by positivity)
    hx_left hx_right hsign

/-! ### Unconditional Section 6 bounds for `pertApprox` and forward bracketing -/

private lemma abs_lagrangeSeriesTerm_eq {m : ℕ} (hm0 : 0 < m) (n : ℕ) :
    |lagrangeSeriesTerm m n| =
      ((1 + (m : ℝ)) / (m : ℝ)) *
        (PowerSeries.coeff (n + 1) (lagrangeParamInv m) *
          ((m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ (n + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h1m_ne : 1 + (m : ℝ) ≠ 0 := h1m_pos.ne'
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hg_pos : 0 < Real.Gamma (((m : ℝ) * n + n + 1) / m) /
      Real.Gamma (((m : ℝ) + n + 1) / m) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))
  rw [lagrangeSeriesTerm_def, coeff_succ_lagrangeParamInv hm0, pow_succ']
  have hrpow : (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m) =
      (1 + (m : ℝ))⁻¹ * (1 + (m : ℝ)) ^ (-1 / (m : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1m_pos]
    congr 1; field_simp; ring
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hm_pos, abs_of_pos hg_pos,
    abs_of_pos hnf_pos,
    abs_of_pos (Real.rpow_pos_of_pos h1m_pos (-1 / (m : ℝ))),
    abs_of_pos (Real.rpow_pos_of_pos h1m_pos (-((m : ℝ) + 1) / m))]
  rw [hrpow]
  field_simp

/-- Total $\ell^1$ bound on the perturbation coefficients:
$\sum_{k=0}^\infty |a_k| \le 1$ for every positive even $m$. -/
theorem tsum_norm_pertCoeff_le_one {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ∑' k : ℕ, ‖pertCoeff m k‖ ≤ 1 := by
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  let t : ℝ := (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)
  have hlag_le : ∑' l : ℕ, |lagrangeSeriesTerm m l| ≤ 1 := by
    have hb := summable_lagrangeParamInv_eval_boundary hm2
    have hsplit := hb.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, pow_zero, mul_one, coeff_zero_lagrangeParamInv, zero_add] at hsplit
    have htsum_eq : ∑' l : ℕ, |lagrangeSeriesTerm m l| =
        ((1 + (m : ℝ)) / (m : ℝ)) *
          ∑' l : ℕ, PowerSeries.coeff l (lagrangeParamInv m) * t ^ l := by
      rw [← hsplit, ← tsum_mul_left]
      exact tsum_congr fun l ↦ abs_lagrangeSeriesTerm_eq hm0 l
    rw [htsum_eq]
    have hb_div := tsum_lagrangeParamInv_boundary_le_div hm2
    have hmul := mul_le_mul_of_nonneg_left hb_div (by positivity : 0 ≤ (1 + (m : ℝ)) / (m : ℝ))
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h1m_ne : 1 + (m : ℝ) ≠ 0 := h1m_pos.ne'
    rwa [show ((1 + (m : ℝ)) / (m : ℝ)) * ((m : ℝ) / (1 + (m : ℝ))) = 1 by field_simp] at hmul
  let f : ℕ × ℕ → ℝ := fun p ↦ pertDoubleTerm m p.1 p.2
  have hinner_eq : ∀ l : ℕ, pertScaledOuterTerm m 1 l = lagrangeSeriesTerm m l := fun l ↦ by
    rw [pertScaledOuterTerm_def, lagrangeSeriesTerm_def]
    simp only [mul_one, show 1 + 2 * (m : ℝ) - (m : ℝ) = 1 + (m : ℝ) by ring]
  have hinner_abs : ∀ l : ℕ,
      HasSum (fun j : ℕ ↦ |f (l, j)|) (|lagrangeSeriesTerm m l|) := fun l ↦ by
    simpa [f, hinner_eq l, abs_one] using
      hasSum_abs_pertDoubleTerm_inner hm hm0 (r := 1) (by norm_num) l
  have hprod_abs : Summable (fun p : ℕ × ℕ ↦ |f p|) := by
    rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
    refine ⟨fun l ↦ (hinner_abs l).summable, ?_⟩
    rw [show (fun l : ℕ ↦ ∑' j : ℕ, |f (l, j)|) = fun l : ℕ ↦ |lagrangeSeriesTerm m l| from
      funext fun l ↦ (hinner_abs l).tsum_eq]
    exact summable_norm_lagrangeSeriesTerm hm hm0
  let e := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
  let eAnt : ∀ k : ℕ, {p : ℕ × ℕ // p.1 + p.2 = k} ≃ Finset.antidiagonal k := fun k ↦
    ⟨fun x ↦ ⟨x.1, Finset.mem_antidiagonal.mpr x.2⟩,
     fun y ↦ ⟨y.1, Finset.mem_antidiagonal.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsig_abs := e.summable_iff.mpr hprod_abs
  have hfib_abs : ∀ k : ℕ, Summable (fun x : {p : ℕ × ℕ // p.1 + p.2 = k} ↦ |f (e ⟨k, x⟩)|) :=
    fun k ↦ ((eAnt k).summable_iff (f := fun y : Finset.antidiagonal k ↦ |f y.1|)).mpr
      (hasSum_fintype _).summable
  have hfiber_norm : ∀ k : ℕ,
      ‖pertCoeff m k‖ ≤ ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, |f (e ⟨k, x⟩)| := fun k ↦ by
    rw [Real.norm_eq_abs, ← sum_antidiagonal_pertDoubleTerm hm0 k]
    change |∑ p ∈ Finset.antidiagonal k, f p| ≤
      ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, (fun y : Finset.antidiagonal k ↦ |f y.1|) (eAnt k x)
    rw [(eAnt k).tsum_eq (fun y : Finset.antidiagonal k ↦ |f y.1|), tsum_fintype,
      Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal k) (fun p ↦ |f p|)]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum_le : ∑' k : ℕ, ‖pertCoeff m k‖ ≤ ∑' l : ℕ, |lagrangeSeriesTerm m l| := by
    calc ∑' k : ℕ, ‖pertCoeff m k‖
        ≤ ∑' k : ℕ, ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, |f (e ⟨k, x⟩)| :=
          (summable_norm_pertCoeff hm hm0).tsum_le_tsum hfiber_norm hsig_abs.sigma
      _ = ∑' s : Σ k : ℕ, {p : ℕ × ℕ // p.1 + p.2 = k}, |f (e s)| :=
          (hsig_abs.tsum_sigma' hfib_abs).symm
      _ = ∑' p : ℕ × ℕ, |f p| := e.tsum_eq (fun p ↦ |f p|)
      _ = ∑' l : ℕ, ∑' j : ℕ, |f (l, j)| := hprod_abs.tsum_prod
      _ = ∑' l : ℕ, |lagrangeSeriesTerm m l| :=
          tsum_congr fun l ↦ (hinner_abs l).tsum_eq
  exact hsum_le.trans hlag_le

private lemma add_two_mul_lt_four_pow {m : ℕ} (hm2 : 2 ≤ m) :
    1 + 2 * m < 4 ^ m := by
  induction m, hm2 using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4 : 16 ≤ 4 ^ k := by
      calc (16 : ℕ) = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 1 + 2 * (k + 1) = (1 + 2 * k) + 2 := by ring
      _ < 4 ^ k + 2 := by omega
      _ ≤ 4 ^ k + 3 * 4 ^ k := by omega
      _ = 4 ^ (k + 1) := by rw [pow_succ]; ring

/-- Every perturbation partial sum $\tilde{x}_{m,n}$ satisfies $\tilde{x}_{m,n} < 1/2$
unconditionally for all $m \in \mathbb{E}$ and $n \in \mathbb{N}_0$. -/
theorem pertApprox_lt_half {m : ℕ} (hm : Even m) (hm0 : 0 < m) (n : ℕ) :
    pertApprox m n < 1 / 2 := by
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h12m_pos : (0 : ℝ) < 1 + 2 * (m : ℝ) := by positivity
  have ha0_neg : pertCoeff m 0 < 0 := by rw [pertCoeff_zero, neg_lt_zero]; positivity
  have hsum_le : ∑ k ∈ Finset.range (n + 1), |pertCoeff m k| ≤ 1 := by
    have h1 := (summable_norm_pertCoeff hm hm0).sum_le_tsum (Finset.range (n + 1))
      (fun _ _ ↦ norm_nonneg _)
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (tsum_norm_pertCoeff_le_one hm hm0)
  have hdiff_le : pertApprox m n - 2 * pertCoeff m 0 ≤
      ∑ k ∈ Finset.range (n + 1), |pertCoeff m k| := by
    rw [pertApprox_def, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : pertCoeff m 0 - 2 * pertCoeff m 0 = |pertCoeff m 0| := by
      rw [abs_of_neg ha0_neg]; ring
    have htail : ∑ x ∈ Finset.range n, pertCoeff m (x + 1) ≤
        ∑ x ∈ Finset.range n, |pertCoeff m (x + 1)| :=
      Finset.sum_le_sum fun x _ ↦ le_abs_self _
    linarith
  have ha0_lt : pertCoeff m 0 < -1 / 4 := by
    rw [pertCoeff_zero]
    have hlt : (1 / 4 : ℝ) < (1 + 2 * (m : ℝ)) ^ (-1 / (m : ℝ)) := by
      refine lt_of_pow_lt_pow_left₀ m (by positivity) ?_
      rw [← Real.rpow_natCast ((1 + 2 * (m : ℝ)) ^ (-1 / (m : ℝ))) m,
        ← Real.rpow_mul h12m_pos.le, show (-1 / (m : ℝ)) * (m : ℝ) = -1 by field_simp,
        Real.rpow_neg_one, show (1 / 4 : ℝ) ^ m = ((4 : ℝ) ^ m)⁻¹ by rw [one_div, inv_pow],
        inv_lt_inv₀ (by positivity) h12m_pos]
      exact_mod_cast add_two_mul_lt_four_pow hm2
    linarith
  linarith

/-- For all $m \in \mathbb{E}$ and $n, p \in \mathbb{N}_0$,
$\tilde{x}_{m,n} + 5 \cdot 10^{-(p+1)} < 1$ holds unconditionally. -/
theorem pertApprox_add_five_mul_ten_pow_lt_one {m : ℕ} (hm : Even m) (hm0 : 0 < m) (n p : ℕ) :
    pertApprox m n + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) < 1 := by
  have h1 : pertApprox m n < 1 / 2 := pertApprox_lt_half hm hm0 n
  have h2 : 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) ≤ 1 / 2 := by
    have hpow : (10 : ℝ) ≤ (10 : ℝ) ^ (p + 1) := by
      calc (10 : ℝ) = (10 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (10 : ℝ) ^ (p + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show -(p + 1 : ℤ) = -((p + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have hinv : ((10 : ℝ) ^ (p + 1))⁻¹ ≤ (10 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hpow
    linarith
  linarith

/-- **Section 6 unconditional `pertApprox` certification (`gPoly`)**: for any $m \in \mathbb{E}$
and $n, p \in \mathbb{N}_0$, if
$g_m(\tilde{x}_{m,n} - 5 \cdot 10^{-(p+1)})\,g_m(\tilde{x}_{m,n} + 5 \cdot 10^{-(p+1)}) \le 0$,
then $|x_m - \tilde{x}_{m,n}| \le 5 \cdot 10^{-(p+1)}$ with zero extra endpoint hypotheses. -/
theorem abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly_pertApprox {m : ℕ} (hm : Even m)
    (hm0 : 0 < m) (n p : ℕ)
    (hsign : (gPoly m).eval (pertApprox m n - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
      (gPoly m).eval (pertApprox m n + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0) :
    |minimizer hm hm0 - pertApprox m n| ≤ 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) := by
  have hlt := pertApprox_add_five_mul_ten_pow_lt_one hm hm0 n p
  have hδ : 0 ≤ 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) := by positivity
  exact abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly hm hm0 p (by linarith) hlt.ne hsign

/-- **Section 6 unconditional `pertApprox` certification (`perturbedPoly`)**: for any
$m \in \mathbb{E}$ and $n, p \in \mathbb{N}_0$, if
$g_{m,1}(\tilde{x}_{m,n} - 5 \cdot 10^{-(p+1)})\,
g_{m,1}(\tilde{x}_{m,n} + 5 \cdot 10^{-(p+1)}) \le 0$, then
$|x_m - \tilde{x}_{m,n}| \le 5 \cdot 10^{-(p+1)}$ with zero extra endpoint hypotheses. -/
theorem abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one_pertApprox {m : ℕ}
    (hm : Even m) (hm0 : 0 < m) (n p : ℕ)
    (hsign : (perturbedPoly m 1).eval (pertApprox m n - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
      (perturbedPoly m 1).eval (pertApprox m n + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0) :
    |minimizer hm hm0 - pertApprox m n| ≤ 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) := by
  have hlt := pertApprox_add_five_mul_ten_pow_lt_one hm hm0 n p
  have hδ : 0 ≤ 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) := by positivity
  exact abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one hm hm0 p
    (by linarith) hlt.ne hsign

/-- Forward sign property to the left of $x_m$:
$f_m'(x_m - \varepsilon) < 0$ for $\varepsilon > 0$. -/
theorem deriv_f_sub_neg {m : ℕ} (hm : Even m) (hm0 : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    deriv (f m) (minimizer hm hm0 - ε) < 0 := by
  have hmono := strictMono_deriv_f hm hm0
  have hd0 := deriv_f_minimizer hm hm0
  exact hd0 ▸ hmono (by linarith)

/-- Forward sign property to the right of $x_m$:
$0 < f_m'(x_m + \varepsilon)$ for $\varepsilon > 0$. -/
theorem deriv_f_add_pos {m : ℕ} (hm : Even m) (hm0 : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    0 < deriv (f m) (minimizer hm hm0 + ε) := by
  have hmono := strictMono_deriv_f hm hm0
  have hd0 := deriv_f_minimizer hm hm0
  exact hd0 ▸ hmono (by linarith)

/-- **Section 6 forward sign-bracketing (`gPoly`)** (`hendrickson_leibovici_manuscript.tex:396`):
$g_m(x_m - \varepsilon)$ and $g_m(x_m + \varepsilon)$ have strictly opposite signs for all
$\varepsilon > 0$ with $x_m + \varepsilon \ne 1$. -/
theorem gPoly_eval_sub_mul_add_neg {m : ℕ} (hm : Even m) (hm0 : 0 < m) {ε : ℝ} (hε : 0 < ε)
    (h1 : minimizer hm hm0 + ε ≠ 1) :
    (gPoly m).eval (minimizer hm hm0 - ε) * (gPoly m).eval (minimizer hm hm0 + ε) < 0 := by
  have hne_left : minimizer hm hm0 - ε ≠ 1 := by linarith [(minimizer_mem_Ioc hm hm0).2]
  have hd_left : deriv (f m) (minimizer hm hm0 - ε) < 0 := deriv_f_sub_neg hm hm0 hε
  have hd_right : 0 < deriv (f m) (minimizer hm hm0 + ε) := deriv_f_add_pos hm hm0 hε
  rw [deriv_f_eq_gPoly_div hne_left m] at hd_left
  rw [deriv_f_eq_gPoly_div h1 m] at hd_right
  have hg_left : (gPoly m).eval (minimizer hm hm0 - ε) < 0 :=
    (div_neg_iff.mp hd_left).elim
      (fun h ↦ absurd h.2 (not_lt.mpr (sq_nonneg _)))
      (fun h ↦ h.1)
  have hg_right : 0 < (gPoly m).eval (minimizer hm hm0 + ε) :=
    (div_pos_iff.mp hd_right).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_lt.mpr (sq_nonneg _)))
  exact mul_neg_of_neg_of_pos hg_left hg_right

/-- Boundary case $\varepsilon = 1 - x_m$ where $g_m(x_m + \varepsilon) = 0$. -/
theorem gPoly_eval_sub_mul_add_boundary {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (gPoly m).eval (minimizer hm hm0 - (1 - minimizer hm hm0)) *
      (gPoly m).eval (minimizer hm hm0 + (1 - minimizer hm hm0)) = 0 := by
  rw [show minimizer hm hm0 + (1 - minimizer hm hm0) = 1 by ring, gPoly_eval_one, mul_zero]

/-- **Section 6 forward sign-bracketing (`perturbedPoly`)**: $g_{m,1}(x_m - \varepsilon)$ and
$g_{m,1}(x_m + \varepsilon)$ have strictly opposite signs for $\varepsilon > 0$ with
$x_m + \varepsilon \ne 1$. -/
theorem perturbedPoly_one_eval_sub_mul_add_neg {m : ℕ} (hm : Even m) (hm0 : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (h1 : minimizer hm hm0 + ε ≠ 1) :
    (perturbedPoly m 1).eval (minimizer hm hm0 - ε) *
      (perturbedPoly m 1).eval (minimizer hm hm0 + ε) < 0 := by
  rw [perturbedPoly_one_eval hm0, perturbedPoly_one_eval hm0]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hmul :
      (-(1 / (m : ℝ)) * (gPoly m).eval (minimizer hm hm0 - ε)) *
        (-(1 / (m : ℝ)) * (gPoly m).eval (minimizer hm hm0 + ε)) =
      (1 / (m : ℝ)) ^ 2 *
        ((gPoly m).eval (minimizer hm hm0 - ε) * (gPoly m).eval (minimizer hm hm0 + ε)) := by
    ring
  rw [hmul]
  exact mul_neg_of_pos_of_neg (by positivity) (gPoly_eval_sub_mul_add_neg hm hm0 hε h1)

/-- Interior bracket sufficiency (`deriv (f m)`): if $|x_m - x_{\mathrm{approx}}| < \delta$, then
$f_m'(x_{\mathrm{approx}} - \delta)\,f_m'(x_{\mathrm{approx}} + \delta) < 0$. -/
theorem deriv_f_mul_neg_of_abs_sub_lt {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox δ : ℝ} (hdist : |minimizer hm hm0 - xApprox| < δ) :
    deriv (f m) (xApprox - δ) * deriv (f m) (xApprox + δ) < 0 := by
  have hmono := strictMono_deriv_f hm hm0
  have hd0 := deriv_f_minimizer hm hm0
  rw [abs_lt] at hdist
  have hl : deriv (f m) (xApprox - δ) < 0 := hd0 ▸ hmono (by linarith)
  have hr : 0 < deriv (f m) (xApprox + δ) := hd0 ▸ hmono (by linarith)
  exact mul_neg_of_neg_of_pos hl hr

/-- Interior bracket sufficiency (`gPoly`): if $|x_m - x_{\mathrm{approx}}| < \delta$ and
$x_{\mathrm{approx}} + \delta \ne 1$, then
$g_m(x_{\mathrm{approx}} - \delta)\,g_m(x_{\mathrm{approx}} + \delta) < 0$. -/
theorem gPoly_mul_neg_of_abs_sub_lt {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox δ : ℝ} (hdist : |minimizer hm hm0 - xApprox| < δ) (hx_right : xApprox + δ ≠ 1) :
    (gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ) < 0 := by
  have hmem := minimizer_mem_Ioc hm hm0
  have hlt := abs_lt.mp hdist
  have hx_left : xApprox - δ ≠ 1 := by linarith [hmem.2]
  have hd_neg := deriv_f_mul_neg_of_abs_sub_lt hm hm0 hdist
  rw [deriv_f_eq_gPoly_div hx_left m, deriv_f_eq_gPoly_div hx_right m, div_mul_div_comm] at hd_neg
  have hsq_pos : 0 < (1 - (xApprox - δ)) ^ 2 * (1 - (xApprox + δ)) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_left.symm))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_right.symm))
  exact neg_of_div_neg_left hd_neg hsq_pos.le

/-- Interior bracket sufficiency (`perturbedPoly`): if $|x_m - x_{\mathrm{approx}}| < \delta$ and
$x_{\mathrm{approx}} + \delta \ne 1$, then
$g_{m,1}(x_{\mathrm{approx}} - \delta)\,g_{m,1}(x_{\mathrm{approx}} + \delta) < 0$. -/
theorem perturbedPoly_one_mul_neg_of_abs_sub_lt {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox δ : ℝ} (hdist : |minimizer hm hm0 - xApprox| < δ) (hx_right : xApprox + δ ≠ 1) :
    (perturbedPoly m 1).eval (xApprox - δ) * (perturbedPoly m 1).eval (xApprox + δ) < 0 := by
  rw [perturbedPoly_one_eval hm0, perturbedPoly_one_eval hm0]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hmul :
      (-(1 / (m : ℝ)) * (gPoly m).eval (xApprox - δ)) *
        (-(1 / (m : ℝ)) * (gPoly m).eval (xApprox + δ)) =
      (1 / (m : ℝ)) ^ 2 *
        ((gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ)) := by
    ring
  rw [hmul]
  exact mul_neg_of_pos_of_neg (by positivity) (gPoly_mul_neg_of_abs_sub_lt hm hm0 hdist hx_right)

/-- Leading base-10 exponent `-1` (`hendrickson_leibovici_manuscript.tex:396`):
$10^{-1} \le |x_m| < 1$ (since $x_m \in (-1, -1/2]$) for every positive even $m$. -/
theorem ten_pow_neg_one_le_abs_minimizer_lt_one {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (10 : ℝ) ^ (-1 : ℤ) ≤ |minimizer hm hm0| ∧ |minimizer hm hm0| < 1 := by
  have hmem := minimizer_mem_Ioc hm hm0
  have hneg : minimizer hm hm0 < 0 := by linarith [hmem.2]
  rw [abs_of_neg hneg]
  norm_num
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Significant-digits relative error bound (`hendrickson_leibovici_manuscript.tex:396`):
if $|x_m - x_{\mathrm{approx}}| \le 5 \cdot 10^{-(p+1)}$, then
$|x_{\mathrm{approx}} - x_m| / |x_m| \le 10^{-p}$. -/
theorem abs_sub_div_abs_minimizer_le_ten_pow {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox : ℝ} (p : ℕ)
    (habs : |minimizer hm hm0 - xApprox| ≤ 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) :
    |xApprox - minimizer hm hm0| / |minimizer hm hm0| ≤ (10 : ℝ) ^ (-(p : ℤ)) := by
  have hmem := minimizer_mem_Ioc hm hm0
  have hneg : minimizer hm hm0 < 0 := by linarith [hmem.2]
  have hhalf_le : (1 / 2 : ℝ) ≤ |minimizer hm hm0| := by
    rw [abs_of_neg hneg]
    linarith [hmem.2]
  have habs_pos : 0 < |minimizer hm hm0| := by linarith
  rw [abs_sub_comm]
  calc |minimizer hm hm0 - xApprox| / |minimizer hm hm0|
      ≤ (5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) / (1 / 2 : ℝ) := by
        gcongr
    _ = (10 : ℝ) * (10 : ℝ) ^ (-(p + 1 : ℤ)) := by ring
    _ = (10 : ℝ) ^ (-(p : ℤ)) := by
        rw [show (10 : ℝ) * (10 : ℝ) ^ (-(p + 1 : ℤ)) =
            (10 : ℝ) ^ (1 : ℤ) * (10 : ℝ) ^ (-(p + 1 : ℤ)) by rw [zpow_one],
          ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
        congr 1; omega

/-- Relative error $10^{-p}$ certification via `gPoly` sign bracketing. -/
theorem abs_sub_div_abs_minimizer_le_ten_pow_of_gPoly {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {xApprox : ℝ} (p : ℕ)
    (hx_left : xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) ≠ 1)
    (hx_right : xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) ≠ 1)
    (hsign : (gPoly m).eval (xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
      (gPoly m).eval (xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0) :
    |xApprox - minimizer hm hm0| / |minimizer hm hm0| ≤ (10 : ℝ) ^ (-(p : ℤ)) :=
  abs_sub_div_abs_minimizer_le_ten_pow hm hm0 p
    (abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly hm hm0 p hx_left hx_right hsign)

/-- Relative error $10^{-p}$ certification via `perturbedPoly` sign bracketing. -/
theorem abs_sub_div_abs_minimizer_le_ten_pow_of_perturbedPoly_one {m : ℕ} (hm : Even m)
    (hm0 : 0 < m) {xApprox : ℝ} (p : ℕ)
    (hx_left : xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) ≠ 1)
    (hx_right : xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ)) ≠ 1)
    (hsign : (perturbedPoly m 1).eval (xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
      (perturbedPoly m 1).eval (xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0) :
    |xApprox - minimizer hm hm0| / |minimizer hm hm0| ≤ (10 : ℝ) ^ (-(p : ℤ)) :=
  abs_sub_div_abs_minimizer_le_ten_pow hm hm0 p
    (abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one hm hm0 p hx_left hx_right hsign)

/-- Unconditional `pertApprox` relative error $10^{-p}$ certification via `gPoly`. -/
theorem abs_sub_div_abs_minimizer_le_ten_pow_of_gPoly_pertApprox {m : ℕ} (hm : Even m)
    (hm0 : 0 < m) (n p : ℕ)
    (hsign : (gPoly m).eval (pertApprox m n - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
      (gPoly m).eval (pertApprox m n + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0) :
    |pertApprox m n - minimizer hm hm0| / |minimizer hm hm0| ≤ (10 : ℝ) ^ (-(p : ℤ)) :=
  abs_sub_div_abs_minimizer_le_ten_pow hm hm0 p
    (abs_minimizer_sub_le_five_mul_ten_pow_of_gPoly_pertApprox hm hm0 n p hsign)

/-- Unconditional `pertApprox` relative error $10^{-p}$ certification via `perturbedPoly`. -/
theorem abs_sub_div_abs_minimizer_le_ten_pow_of_perturbedPoly_one_pertApprox {m : ℕ} (hm : Even m)
    (hm0 : 0 < m) (n p : ℕ)
    (hsign : (perturbedPoly m 1).eval (pertApprox m n - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
      (perturbedPoly m 1).eval (pertApprox m n + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0) :
    |pertApprox m n - minimizer hm hm0| / |minimizer hm hm0| ≤ (10 : ℝ) ^ (-(p : ℤ)) :=
  abs_sub_div_abs_minimizer_le_ten_pow hm hm0 p
    (abs_minimizer_sub_le_five_mul_ten_pow_of_perturbedPoly_one_pertApprox hm hm0 n p hsign)

/-- Non-vacuous joint-hypothesis witness for Section 6 sign bracketing at $m = 2$,
$x_{\mathrm{approx}} = -1/2$, $\delta = 1/4$, and $p = 1$. -/
theorem exists_gPoly_sign_bracket_witness :
    ∃ (m : ℕ) (_hm : Even m) (_hm0 : 0 < m) (xApprox δ : ℝ) (p : ℕ),
      0 ≤ δ ∧ xApprox - δ ≠ 1 ∧ xApprox + δ ≠ 1 ∧
        (gPoly m).eval (xApprox - δ) * (gPoly m).eval (xApprox + δ) ≤ 0 ∧
        (gPoly m).eval (xApprox - 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) *
          (gPoly m).eval (xApprox + 5 * (10 : ℝ) ^ (-(p + 1 : ℤ))) ≤ 0 := by
  refine ⟨2, even_two, zero_lt_two, -1 / 2, 1 / 4, 1, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · simp [gPoly_eval]; norm_num
  · simp [gPoly_eval]; norm_num

end Papers.arxiv_2105_00135
