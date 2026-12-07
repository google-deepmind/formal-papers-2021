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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2105_00135.Basic

import Papers.arxiv_2105_00135.LagrangeParamSeries

/-!
# Algebraic Special Cases, Transformed Root Equation, and Lagrange Inversion Series for $x_m$

This module formalizes the first part of Section 4 of Aaron Hendrickson and Claude F. Leibovici,
*Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$* (`arXiv:2105.00135v4`):

1. **Exact algebraic roots for $m = 2, 4$** (`minimizer_two`, `minimizer_four`):
   $x_2 = -1/2$ and
   $x_4 = -\frac{1}{4}\left(1 + \sqrt[3]{5/9}\left(\sqrt[3]{9 + 4\sqrt{6}} -
   \sqrt[3]{4\sqrt{6} - 9}\right)\right)$.
2. **Transformed root equation** (`zeta`, `minimizer_eq_neg_zeta_rpow`, `zeta_eq`):
   setting $\zeta = (-x_m)^{-m} > 1$ transforms $m x_m^{m+1} - (m+1) x_m^m + 1 = 0$ into
   $\zeta = 1 + m + m \zeta^{-1/m}$ (Eq. (2)).
3. **Lagrange inversion series** (`lagrangeSeriesTerm`, `summable_lagrangeSeriesTerm`,
   `summable_norm_lagrangeSeriesTerm`, `minimizer_eq_tsum_lagrangeSeriesTerm`):
   applying formal Lagrange inversion (`PowerSeries.lagrangeSeries`) to
   $\varphi_m(X) = (1 - X)^{-1/m}$ and passing to the boundary radius
   $t = m(1+m)^{-(m+1)/m}$ proves absolute convergence and the series representation
   $$x_m = -\frac{(1+m)^{-1/m}}{m} \sum_{n=0}^\infty
     \frac{\Gamma\left(\frac{mn + n + 1}{m}\right)}{\Gamma\left(\frac{m + n + 1}{m}\right)}
     \frac{\left(-m(1+m)^{-\frac{m+1}{m}}\right)^n}{n!}$$
   (Eq. (3)).

## Main declarations

* `Papers.arxiv_2105_00135.minimizer_two`, `Papers.arxiv_2105_00135.minimizer_four`: exact
  algebraic expressions for $x_2$ and $x_4$.
* `Papers.arxiv_2105_00135.zeta`, `Papers.arxiv_2105_00135.zeta_def`,
  `Papers.arxiv_2105_00135.one_lt_zeta`,
  `Papers.arxiv_2105_00135.minimizer_eq_neg_zeta_rpow`,
  `Papers.arxiv_2105_00135.zeta_eq`: transformed root $\zeta = (-x_m)^{-m}$ and Eq. (2).
* `Papers.arxiv_2105_00135.lagrangeSeriesTerm`,
  `Papers.arxiv_2105_00135.summable_lagrangeSeriesTerm`,
  `Papers.arxiv_2105_00135.summable_norm_lagrangeSeriesTerm`,
  `Papers.arxiv_2105_00135.minimizer_eq_tsum_lagrangeSeriesTerm`: Lagrange inversion series
  expansion of $x_m$ (Eq. (3)).

## Source correspondence

* `hendrickson_leibovici_manuscript.tex` (`arXiv:2105.00135v4`):
  * Section 4 (``): `minimizer_two`, `minimizer_four`.
  * Eq. (2) (``): `zeta`, `minimizer_eq_neg_zeta_rpow`, `zeta_eq`.
  * Eq. (3) (``): `lagrangeSeriesTerm`,
    `summable_lagrangeSeriesTerm`, `minimizer_eq_tsum_lagrangeSeriesTerm`.

## Formalization notes

* None.
-/

public section

namespace Papers.arxiv_2105_00135

open scoped PowerSeries

/-- Exact algebraic value $x_2 = -1/2$. -/
theorem minimizer_two :
    minimizer even_two zero_lt_two = -1 / 2 := by
  have hnh : deriv (f 2) (-1 / 2) = 0 := by
    rw [deriv_f_neg_half even_two]
    norm_num
  exact (minimizer_eq_of_deriv_eq_zero even_two zero_lt_two hnh).symm

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Exact algebraic value
$x_4 = -\frac{1}{4}\left(1 + \sqrt[3]{5/9}\left(\sqrt[3]{9 + 4\sqrt{6}} -
\sqrt[3]{4\sqrt{6} - 9}\right)\right)$. -/
theorem minimizer_four :
    minimizer (by decide : Even 4) (by decide : 0 < 4) =
      -(1 / 4 : ℝ) * (1 + (5 / 9 : ℝ) ^ (1 / 3 : ℝ) *
        ((9 + 4 * Real.sqrt 6) ^ (1 / 3 : ℝ) - (4 * Real.sqrt 6 - 9) ^ (1 / 3 : ℝ))) := by
  set a : ℝ := (5 / 9 : ℝ) ^ (1 / 3 : ℝ)
  set b : ℝ := (9 + 4 * Real.sqrt 6) ^ (1 / 3 : ℝ)
  set c : ℝ := (4 * Real.sqrt 6 - 9) ^ (1 / 3 : ℝ)
  set t : ℝ := a * (b - c)
  set x₀ : ℝ := -(1 / 4 : ℝ) * (1 + t)
  have hsqrt_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 6 ^ (2 : ℕ) = 6 := Real.sq_sqrt (by norm_num)
  have hb_arg : 0 < 9 + 4 * Real.sqrt 6 := by positivity
  have hc_arg : 0 < 4 * Real.sqrt 6 - 9 := by nlinarith
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hb_arg _
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hc_arg _
  have ha3 : a ^ (3 : ℕ) = 5 / 9 := rpow_one_third_cube (by norm_num)
  have hb3 : b ^ (3 : ℕ) = 9 + 4 * Real.sqrt 6 := rpow_one_third_cube hb_arg.le
  have hc3 : c ^ (3 : ℕ) = 4 * Real.sqrt 6 - 9 := rpow_one_third_cube hc_arg.le
  have habc_cube : (3 * a ^ (2 : ℕ) * b * c) ^ (3 : ℕ) = 5 ^ (3 : ℕ) := by
    calc
      (3 * a ^ (2 : ℕ) * b * c) ^ (3 : ℕ)
          = 27 * (a ^ (3 : ℕ)) ^ (2 : ℕ) * (b ^ (3 : ℕ)) * (c ^ (3 : ℕ)) := by ring
      _ = 27 * (5 / 9) ^ (2 : ℕ) * (9 + 4 * Real.sqrt 6) * (4 * Real.sqrt 6 - 9) := by
          rw [ha3, hb3, hc3]
      _ = 27 * (25 / 81) * (16 * Real.sqrt 6 ^ (2 : ℕ) - 81) := by ring
      _ = 27 * (25 / 81) * (16 * 6 - 81) := by rw [hsqrt_sq]
      _ = 5 ^ (3 : ℕ) := by norm_num
  have habc : 3 * a ^ (2 : ℕ) * b * c = 5 :=
    (Odd.strictMono_pow (by decide : Odd 3)).injective habc_cube
  have ht_cubic : t ^ (3 : ℕ) + 5 * t - 10 = 0 := by
    have h1 : t ^ (3 : ℕ) = a ^ (3 : ℕ) * (b ^ (3 : ℕ) - c ^ (3 : ℕ)) -
        (3 * a ^ (2 : ℕ) * b * c) * t := by
      dsimp [t]
      ring
    rw [h1, ha3, hb3, hc3, habc]
    ring
  have hg4 : (gPoly 4).eval x₀ = 0 := by
    rw [gPoly_eval]
    push_cast
    have hfac : 4 * x₀ ^ (5 : ℕ) - 5 * x₀ ^ (4 : ℕ) + 1 =
        -(1 / 256 : ℝ) * (t + 5) ^ (2 : ℕ) * (t ^ (3 : ℕ) + 5 * t - 10) := by
      dsimp [x₀]
      ring
    rw [hfac, ht_cubic]
    ring
  have hx0_ne1 : x₀ ≠ 1 := by
    intro h1
    have ht5 : t = -5 := by
      dsimp [x₀] at h1
      linarith
    rw [ht5] at ht_cubic
    norm_num at ht_cubic
  have hderiv : deriv (f 4) x₀ = 0 := by
    rw [deriv_f_eq_gPoly_div hx0_ne1 4, hg4, zero_div]
  exact (minimizer_eq_of_deriv_eq_zero (by decide : Even 4) (by decide : 0 < 4) hderiv).symm

/-- The transformed variable $\zeta_m = (-x_m)^{-m}$ in Section 4 (`eq:xformed_root_eq`). -/
noncomputable def zeta {m : ℕ} (hm : Even m) (hm0 : 0 < m) : ℝ :=
  (-minimizer hm hm0) ^ (-(m : ℤ))

theorem zeta_def {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    zeta hm hm0 = (-minimizer hm hm0) ^ (-(m : ℤ)) := by
  rfl

/-- For positive even $m$, $\zeta_m > 1$. -/
theorem one_lt_zeta {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    1 < zeta hm hm0 := by
  have hmem := minimizer_mem_Ioc hm hm0
  have hpos : 0 < -minimizer hm hm0 := by linarith [hmem.2]
  have hlt1 : -minimizer hm hm0 < 1 := by linarith [hmem.1]
  rw [zeta, zpow_neg, zpow_natCast]
  exact one_lt_inv₀ (pow_pos hpos m) |>.mpr (pow_lt_one₀ hpos.le hlt1 hm0.ne')

/-- Inversion $x_m = -\zeta_m^{-1/m}$ relating $x_m$ and $\zeta_m$. -/
theorem minimizer_eq_neg_zeta_rpow {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    minimizer hm hm0 = -(zeta hm hm0) ^ (-1 / (m : ℝ)) := by
  have hmem := minimizer_mem_Ioc hm hm0
  have hpos : 0 < -minimizer hm hm0 := by linarith [hmem.2]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  rw [zeta, zpow_neg, zpow_natCast, ← Real.rpow_natCast (-minimizer hm hm0) m,
    ← Real.rpow_neg hpos.le, ← Real.rpow_mul hpos.le]
  have hexp : -((m : ℝ)) * (-1 / (m : ℝ)) = 1 := by
    field_simp
  rw [hexp, Real.rpow_one, neg_neg]

/-- **Eq. (2)** (`eq:xformed_root_eq`): $\zeta_m = 1 + m + m \zeta_m^{-1/m}$ for positive even
$m$. -/
theorem zeta_eq {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    zeta hm hm0 = 1 + (m : ℝ) + (m : ℝ) * (zeta hm hm0) ^ (-1 / (m : ℝ)) := by
  have hx := minimizer_eq_neg_zeta_rpow hm hm0
  have hζ_pos : 0 < zeta hm hm0 := zero_lt_one.trans (one_lt_zeta hm hm0)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hg := gPoly_eval_minimizer hm hm0
  rw [gPoly_eval, hx] at hg
  push_cast at hg
  have hodd : Odd (m + 1) := hm.add_one
  rw [hodd.neg_pow, hm.neg_pow, ← Real.rpow_natCast _ (m + 1), ← Real.rpow_natCast _ m,
    ← Real.rpow_mul hζ_pos.le, ← Real.rpow_mul hζ_pos.le] at hg
  push_cast at hg
  have hexp1 : (-1 / (m : ℝ)) * ((m : ℝ) + 1) = -1 + (-1 / (m : ℝ)) := by
    field_simp
    ring
  have hexp2 : (-1 / (m : ℝ)) * (m : ℝ) = -1 := by
    field_simp
  rw [hexp1, hexp2, Real.rpow_add hζ_pos, Real.rpow_neg_one] at hg
  have hζ_ne : zeta hm hm0 ≠ 0 := hζ_pos.ne'
  have hmul : (zeta hm hm0) *
      ((m : ℝ) * -((zeta hm hm0)⁻¹ * (zeta hm hm0) ^ (-1 / (m : ℝ))) -
        ((m : ℝ) + 1) * (zeta hm hm0)⁻¹ + 1) = 0 := by
    rw [hg, mul_zero]
  have hsimp : (zeta hm hm0) *
      ((m : ℝ) * -((zeta hm hm0)⁻¹ * (zeta hm hm0) ^ (-1 / (m : ℝ))) -
        ((m : ℝ) + 1) * (zeta hm hm0)⁻¹ + 1) =
      zeta hm hm0 - (1 + (m : ℝ) + (m : ℝ) * (zeta hm hm0) ^ (-1 / (m : ℝ))) := by
    calc
      (zeta hm hm0) *
          ((m : ℝ) * -((zeta hm hm0)⁻¹ * (zeta hm hm0) ^ (-1 / (m : ℝ))) -
            ((m : ℝ) + 1) * (zeta hm hm0)⁻¹ + 1)
          = -((m : ℝ) * ((zeta hm hm0) * (zeta hm hm0)⁻¹) * (zeta hm hm0) ^ (-1 / (m : ℝ))) -
              ((m : ℝ) + 1) * ((zeta hm hm0) * (zeta hm hm0)⁻¹) + zeta hm hm0 := by ring
      _ = -((m : ℝ) * 1 * (zeta hm hm0) ^ (-1 / (m : ℝ))) - ((m : ℝ) + 1) * 1 + zeta hm hm0 := by
          rw [mul_inv_cancel₀ hζ_ne]
      _ = zeta hm hm0 - (1 + (m : ℝ) + (m : ℝ) * (zeta hm hm0) ^ (-1 / (m : ℝ))) := by ring
  rw [hsimp] at hmul
  linarith

/-- The $n$-th term of the Lagrange inversion series expansion Eq. (3) (`eq:xm_Lagrange_series`)
for $x_m$. -/
@[expose]
noncomputable def lagrangeSeriesTerm (m n : ℕ) : ℝ :=
  -(1 + (m : ℝ)) ^ (-1 / (m : ℝ)) / (m : ℝ) *
    (Real.Gamma (((m : ℝ) * n + n + 1) / m) / Real.Gamma (((m : ℝ) + n + 1) / m)) *
    ((-(m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ n / (n.factorial : ℝ))

theorem lagrangeSeriesTerm_def (m n : ℕ) :
    lagrangeSeriesTerm m n =
      -(1 + (m : ℝ)) ^ (-1 / (m : ℝ)) / (m : ℝ) *
        (Real.Gamma (((m : ℝ) * n + n + 1) / m) / Real.Gamma (((m : ℝ) + n + 1) / m)) *
        ((-(m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ n / (n.factorial : ℝ)) :=
  rfl

private lemma lagrangeSeriesTerm_eq_coeff {m : ℕ} (hm0 : 0 < m) (n : ℕ) :
    lagrangeSeriesTerm m n =
      ((1 + (m : ℝ)) / (m : ℝ)) *
        (PowerSeries.coeff (n + 1) (lagrangeParamInv m) *
          (-((m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m))) ^ (n + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h1m_ne : 1 + (m : ℝ) ≠ 0 := h1m_pos.ne'
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [lagrangeSeriesTerm_def, coeff_succ_lagrangeParamInv hm0, pow_succ']
  have hrpow : (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m) =
      (1 + (m : ℝ))⁻¹ * (1 + (m : ℝ)) ^ (-1 / (m : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1m_pos]
    congr 1
    field_simp
    ring
  rw [hrpow]
  field_simp

/-- Summability of the Lagrange inversion series Eq. (3) for every positive even $m$. -/
theorem summable_lagrangeSeriesTerm {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    Summable (lagrangeSeriesTerm m) := by
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  set t : ℝ := (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)
  have hb := (summable_nat_add_iff 1).mpr (summable_lagrangeParamInv_eval_boundary hm2)
  have hnorm : Summable (fun n : ℕ ↦ ‖lagrangeSeriesTerm m n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hb.mul_left ((1 + (m : ℝ)) / (m : ℝ)))
    rw [Real.norm_eq_abs, lagrangeSeriesTerm_eq_coeff hm0, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_of_pos (by positivity : 0 < (1 + (m : ℝ)) / (m : ℝ)),
      abs_of_pos (coeff_succ_lagrangeParamInv_pos hm0 n),
      abs_of_pos (by positivity : 0 < t)]
  exact hnorm.of_norm

/-- Absolute summability of the Lagrange inversion series Eq. (3) for every positive even $m$. -/
theorem summable_norm_lagrangeSeriesTerm {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    Summable (fun n : ℕ ↦ |lagrangeSeriesTerm m n|) := by
  simpa only [Real.norm_eq_abs] using (summable_lagrangeSeriesTerm hm hm0).norm

/-- **Eq. (3)** (`eq:xm_Lagrange_series`): Lagrange inversion series expansion of $x_m$ for
every positive even $m$. -/
theorem minimizer_eq_tsum_lagrangeSeriesTerm {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    minimizer hm hm0 = ∑' n : ℕ, lagrangeSeriesTerm m n := by
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  set t : ℝ := (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)
  have ht_pos : 0 < t := by positivity
  have hb := summable_lagrangeParamInv_eval_boundary hm2
  have hsum_neg : Summable (fun n : ℕ ↦ PowerSeries.coeff n (lagrangeParamInv m) * (-t) ^ n) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hb
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos ht_pos]
    cases n with
    | zero => simp [coeff_zero_lagrangeParamInv]
    | succ n => rw [abs_of_pos (coeff_succ_lagrangeParamInv_pos hm0 n)]
  set Lt : ℝ := ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-t) ^ n
  have hcont_L : ContinuousOn
      (fun r : ℝ ↦ ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n)
      (Set.Icc (0 : ℝ) t) := by
    refine continuousOn_tsum (u := fun n ↦ PowerSeries.coeff n (lagrangeParamInv m) * t ^ n)
      (fun n ↦ (continuous_const.mul ((continuous_neg.pow n))).continuousOn) hb fun n r hr ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hr.1]
    have hcoeff_nn : 0 ≤ PowerSeries.coeff n (lagrangeParamInv m) := by
      cases n with
      | zero => simp [coeff_zero_lagrangeParamInv]
      | succ n => exact (coeff_succ_lagrangeParamInv_pos hm0 n).le
    rw [abs_of_nonneg hcoeff_nn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 n) hcoeff_nn
  have hlim_L : Filter.Tendsto
      (fun r : ℝ ↦ ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n)
      (nhdsWithin t (Set.Iio t)) (nhds Lt) := by
    have hmem : Set.Icc (0 : ℝ) t ∈ nhdsWithin t (Set.Iio t) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT ht_pos) Set.Ioo_subset_Icc_self
    exact (hcont_L t ⟨ht_pos.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr hmem)
  have hfeq_t : (1 - Lt) * Lt ^ m = t ^ m := by
    have hlim_lhs : Filter.Tendsto
        (fun r : ℝ ↦
          (1 - ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n) *
            (∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n) ^ m)
        (nhdsWithin t (Set.Iio t)) (nhds ((1 - Lt) * Lt ^ m)) :=
      (tendsto_const_nhds.sub hlim_L).mul (hlim_L.pow m)
    have hlim_rhs : Filter.Tendsto (fun r : ℝ ↦ r ^ m)
        (nhdsWithin t (Set.Iio t)) (nhds (t ^ m)) :=
      (continuous_pow m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev_eq : (fun r : ℝ ↦
        (1 - ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n) *
          (∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n) ^ m) =ᶠ[
        nhdsWithin t (Set.Iio t)] (fun r : ℝ ↦ r ^ m) := by
      filter_upwards [Ioo_mem_nhdsLT ht_pos] with r hr
      have habs : |-r| < t := by
        rw [abs_neg]
        exact abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
      have h1 := lagrangeParamInv_eval_functional_eq_of_abs_lt hm2 habs
      dsimp only at h1
      rw [h1, hm.neg_pow]
    exact tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs
  have hL_neg_small : ∃ r₀ ∈ Set.Ioo (0 : ℝ) t,
      (∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r₀) ^ n) < 0 := by
    have ht_lt_one : t < 1 := by
      have h1m_gt1 : (1 : ℝ) < 1 + (m : ℝ) := by linarith
      have hpow_lt : (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m) < 1 / (m : ℝ) := by
        refine lt_of_pow_lt_pow_left₀ m (by positivity) ?_
        rw [div_pow, one_pow, ← Real.rpow_natCast ((1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) m,
          ← Real.rpow_mul h1m_pos.le]
        have hexp : (-((m : ℝ) + 1) / m) * (m : ℝ) = -(((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
        rw [hexp, Real.rpow_neg h1m_pos.le, Real.rpow_natCast, one_div,
          inv_lt_inv₀ (pow_pos h1m_pos _) (pow_pos hm_pos _)]
        have hbin : (m : ℝ) ^ m < (1 + (m : ℝ)) ^ m :=
          pow_lt_pow_left₀ (by linarith) hm_pos.le hm0.ne'
        have hmul : (1 + (m : ℝ)) ^ m * 1 < (1 + (m : ℝ)) ^ m * (1 + (m : ℝ)) :=
          mul_lt_mul_of_pos_left h1m_gt1 (pow_pos h1m_pos m)
        rw [pow_succ, mul_one] at *
        linarith
      calc
        t = (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m) := rfl
        _ < (m : ℝ) * (1 / (m : ℝ)) := mul_lt_mul_of_pos_left hpow_lt hm_pos
        _ = 1 := mul_one_div_cancel hm_pos.ne'
    have hL_bound : ∀ r ∈ Set.Ioo (0 : ℝ) t,
        (∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n) ≤
          -r + r ^ 2 * ((1 + (m : ℝ)) / t ^ 2) := by
      intro r hr
      have habs : |-r| < t := by
        rw [abs_neg]
        exact abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
      have hsum_r := summable_lagrangeParamInv_eval_of_abs_lt hm2 habs
      rw [← hsum_r.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 : PowerSeries.coeff 0 (lagrangeParamInv m) * (-r) ^ 0 = 0 := by
        simp [coeff_zero_lagrangeParamInv]
      have hc1 : PowerSeries.coeff 1 (lagrangeParamInv m) * (-r) ^ 1 = -r := by
        rw [coeff_succ_lagrangeParamInv hm0 0]
        simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, Nat.factorial_zero, Nat.cast_one,
          mul_one, pow_one]
        have hg : Real.Gamma (1 / (m : ℝ)) / Real.Gamma (((m : ℝ) + 1) / m) = (m : ℝ) := by
          have ha_ne : (1 / (m : ℝ)) ≠ 0 := by positivity
          have hg1 := Real.Gamma_add_one ha_ne
          have harg : 1 / (m : ℝ) + 1 = ((m : ℝ) + 1) / m := by
            field_simp
            ring
          rw [harg] at hg1
          have hg_pos : 0 < Real.Gamma (((m : ℝ) + 1) / m) := Real.Gamma_pos_of_pos (by positivity)
          rw [hg1]
          field_simp
        rw [hg]
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
      rw [hc0, hc1, zero_add]
      have htail_le : (∑' k : ℕ, PowerSeries.coeff (k + 2) (lagrangeParamInv m) * (-r) ^ (k + 2)) ≤
          r ^ 2 * ((1 + (m : ℝ)) / t ^ 2) := by
        have htail_sum := (summable_nat_add_iff 2).mpr hsum_r
        have hb2 : Summable (fun k : ℕ ↦
            (r / t) ^ 2 * (PowerSeries.coeff (k + 2) (lagrangeParamInv m) * t ^ (k + 2))) :=
          ((summable_nat_add_iff 2).mpr hb).mul_left ((r / t) ^ 2)
        have hle1 : (∑' k : ℕ, PowerSeries.coeff (k + 2) (lagrangeParamInv m) * (-r) ^ (k + 2)) ≤
            ∑' k : ℕ,
              (r / t) ^ 2 * (PowerSeries.coeff (k + 2) (lagrangeParamInv m) * t ^ (k + 2)) := by
          refine htail_sum.tsum_le_tsum (fun k ↦ ?_) hb2
          have hcoeff_pos : 0 < PowerSeries.coeff (k + 2) (lagrangeParamInv m) :=
            coeff_succ_lagrangeParamInv_pos hm0 (k + 1)
          have hpow_le : (-r) ^ (k + 2) ≤ (r / t) ^ 2 * t ^ (k + 2) := by
            calc
              (-r) ^ (k + 2) ≤ |(-r) ^ (k + 2)| := le_abs_self _
              _ = r ^ (k + 2) := by rw [abs_pow, abs_neg, abs_of_pos hr.1]
              _ = r ^ 2 * r ^ k := by rw [pow_add]; ring
              _ ≤ r ^ 2 * t ^ k :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le k) (sq_nonneg r)
              _ = (r / t) ^ 2 * t ^ (k + 2) := by
                have ht_ne : t ≠ 0 := ht_pos.ne'
                rw [div_pow, pow_add]
                field_simp
          calc
            PowerSeries.coeff (k + 2) (lagrangeParamInv m) * (-r) ^ (k + 2)
                ≤ PowerSeries.coeff (k + 2) (lagrangeParamInv m) *
                    ((r / t) ^ 2 * t ^ (k + 2)) :=
                  mul_le_mul_of_nonneg_left hpow_le hcoeff_pos.le
            _ = (r / t) ^ 2 * (PowerSeries.coeff (k + 2) (lagrangeParamInv m) * t ^ (k + 2)) := by
                  ring
        have hsum_le1 : (∑' k : ℕ, PowerSeries.coeff (k + 2) (lagrangeParamInv m) * t ^ (k + 2)) ≤
            1 + (m : ℝ) := by
          have hfull : (∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * t ^ n) ≤ 1 :=
            (tsum_lagrangeParamInv_boundary_le_div hm2).trans
              (div_le_one_of_le₀ (by linarith) (by positivity))
          have hsplit := hb.sum_add_tsum_nat_add 2
          rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
          have h0 : PowerSeries.coeff 0 (lagrangeParamInv m) * t ^ 0 = 0 := by
            simp [coeff_zero_lagrangeParamInv]
          have h1_nonneg : 0 ≤ PowerSeries.coeff 1 (lagrangeParamInv m) * t ^ 1 :=
            mul_nonneg (coeff_succ_lagrangeParamInv_pos hm0 0).le (pow_nonneg ht_pos.le 1)
          have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := hm_pos.le
          linarith
        rw [tsum_mul_left] at hle1
        have hrew : (r / t) ^ 2 *
            (∑' k : ℕ, PowerSeries.coeff (k + 2) (lagrangeParamInv m) * t ^ (k + 2)) =
            (∑' k : ℕ, PowerSeries.coeff (k + 2) (lagrangeParamInv m) * t ^ (k + 2)) *
              (r ^ 2 / t ^ 2) := by
          rw [div_pow]
          ring
        rw [hrew] at hle1
        have hmul_le : (∑' k : ℕ, PowerSeries.coeff (k + 2) (lagrangeParamInv m) * t ^ (k + 2)) *
            (r ^ 2 / t ^ 2) ≤ (1 + (m : ℝ)) * (r ^ 2 / t ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_le1 (by positivity)
        have hfinal : (1 + (m : ℝ)) * (r ^ 2 / t ^ 2) = r ^ 2 * ((1 + (m : ℝ)) / t ^ 2) := by
          ring
        linarith
      linarith
    set δ : ℝ := min (t / 2) (t ^ 2 / (2 * (1 + (m : ℝ))))
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < t := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht_pos)
    refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, ?_⟩
    have hb_δ := hL_bound δ ⟨hδ_pos, hδ_lt⟩
    have hδ_le : δ ≤ t ^ 2 / (2 * (1 + (m : ℝ))) := min_le_right _ _
    have hquad : δ ^ 2 * ((1 + (m : ℝ)) / t ^ 2) ≤ (1 / 2 : ℝ) * δ := by
      have h1 : δ * ((1 + (m : ℝ)) / t ^ 2) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (pow_pos ht_pos 2) (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hδ_le
        nlinarith
      calc
        δ ^ 2 * ((1 + (m : ℝ)) / t ^ 2) = δ * (δ * ((1 + (m : ℝ)) / t ^ 2)) := by ring
        _ ≤ δ * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h1 hδ_pos.le
        _ = (1 / 2 : ℝ) * δ := by ring
    linarith
  obtain ⟨r₀, hr₀, hLr₀_neg⟩ := hL_neg_small
  have hLt_le_zero : Lt ≤ 0 := by
    have hev_neg : ∀ᶠ r : ℝ in nhdsWithin t (Set.Iio t),
        (∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hr₀.2] with r hr
      by_contra hpos
      push Not at hpos
      have h0_in : (0 : ℝ) ∈ Set.Icc
          (∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r₀) ^ n)
          (∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n) :=
        ⟨hLr₀_neg.le, hpos.le⟩
      have hsub_Icc : Set.Icc r₀ r ⊆ Set.Icc (0 : ℝ) t :=
        Set.Icc_subset_Icc hr₀.1.le hr.2.le
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hr.1.le (hcont_L.mono hsub_Icc) h0_in
      have hc_mem : c ∈ Set.Ioo (0 : ℝ) t := ⟨lt_of_lt_of_le hr₀.1 hc.1, lt_of_le_of_lt hc.2 hr.2⟩
      have habs_c : |-c| < t := by
        rw [abs_neg]
        exact abs_lt.mpr ⟨by linarith [hc_mem.1], hc_mem.2⟩
      have hfeq_c := lagrangeParamInv_eval_functional_eq_of_abs_lt hm2 habs_c
      dsimp only at hfeq_c
      change (1 - (fun s : ℝ ↦ ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-s) ^ n) c) *
        ((fun s : ℝ ↦ ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-s) ^ n) c) ^ m =
        (-c) ^ m at hfeq_c
      rw [hce, zero_pow hm0.ne', mul_zero, hm.neg_pow] at hfeq_c
      have hc_pow_pos : 0 < c ^ m := pow_pos hc_mem.1 m
      linarith
    exact le_of_tendsto hlim_L hev_neg
  have hLt_neg : Lt < 0 := by
    refine lt_of_le_of_ne hLt_le_zero fun h0 ↦ ?_
    rw [h0, zero_pow hm0.ne', mul_zero] at hfeq_t
    have ht_pow_pos : 0 < t ^ m := pow_pos ht_pos m
    linarith
  set xstar : ℝ := ((1 + (m : ℝ)) / (m : ℝ)) * Lt
  have hxstar_eq_tsum : xstar = ∑' n : ℕ, lagrangeSeriesTerm m n := by
    have hsplit := hsum_neg.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hsplit
    have h0 : PowerSeries.coeff 0 (lagrangeParamInv m) * (-t) ^ 0 = 0 := by
      simp [coeff_zero_lagrangeParamInv]
    rw [h0, zero_add] at hsplit
    dsimp [xstar, Lt]
    rw [← hsplit, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    exact (lagrangeSeriesTerm_eq_coeff hm0 n).symm
  have hg_xstar : (gPoly m).eval xstar = 0 := by
    rw [gPoly_eval]
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h1m_ne : 1 + (m : ℝ) ≠ 0 := h1m_pos.ne'
    have hLt_rel : Lt = ((m : ℝ) / (1 + (m : ℝ))) * xstar := by
      dsimp [xstar]
      field_simp
    have htm : t ^ m = (m : ℝ) ^ m * ((1 + (m : ℝ)) ^ (m + 1))⁻¹ := by
      dsimp [t]
      rw [mul_pow, ← Real.rpow_natCast ((1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) m,
        ← Real.rpow_mul h1m_pos.le]
      have hexp : (-((m : ℝ) + 1) / m) * (m : ℝ) = -(((m + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
      rw [hexp, Real.rpow_neg h1m_pos.le, Real.rpow_natCast]
    rw [hLt_rel, htm] at hfeq_t
    have hpow_l : (((m : ℝ) / (1 + (m : ℝ))) * xstar) ^ m =
        ((m : ℝ) ^ m / (1 + (m : ℝ)) ^ m) * xstar ^ m := by
      rw [mul_pow, div_pow]
    rw [hpow_l] at hfeq_t
    have h1m_pow_ne : (1 + (m : ℝ)) ^ (m + 1) ≠ 0 := pow_ne_zero _ h1m_ne
    have hm_pow_ne : (m : ℝ) ^ m ≠ 0 := pow_ne_zero _ hm_ne
    have hclear : (1 + (m : ℝ)) ^ (m + 1) *
        ((1 - (m : ℝ) / (1 + (m : ℝ)) * xstar) *
          ((m : ℝ) ^ m / (1 + (m : ℝ)) ^ m * xstar ^ m)) =
        (1 + (m : ℝ)) ^ (m + 1) *
          ((m : ℝ) ^ m * ((1 + (m : ℝ)) ^ (m + 1))⁻¹) := by
      rw [hfeq_t]
    have hlhs : (1 + (m : ℝ)) ^ (m + 1) *
        ((1 - (m : ℝ) / (1 + (m : ℝ)) * xstar) *
          ((m : ℝ) ^ m / (1 + (m : ℝ)) ^ m * xstar ^ m)) =
        (m : ℝ) ^ m * (((m : ℝ) + 1) * xstar ^ m - (m : ℝ) * xstar ^ (m + 1)) := by
      rw [pow_succ]
      field_simp
      ring
    have hrhs : (1 + (m : ℝ)) ^ (m + 1) *
        ((m : ℝ) ^ m * ((1 + (m : ℝ)) ^ (m + 1))⁻¹) = (m : ℝ) ^ m := by
      field_simp
    rw [hlhs, hrhs] at hclear
    have hcancel : ((m : ℝ) + 1) * xstar ^ m - (m : ℝ) * xstar ^ (m + 1) = 1 :=
      mul_left_cancel₀ hm_pow_ne (by linarith)
    linarith
  have hxstar_ne1 : xstar ≠ 1 := by
    have : xstar < 0 := mul_neg_of_pos_of_neg (by positivity) hLt_neg
    linarith
  have hderiv_xstar : deriv (f m) xstar = 0 := by
    rw [deriv_f_eq_gPoly_div hxstar_ne1 m, hg_xstar, zero_div]
  rw [← hxstar_eq_tsum]
  exact (minimizer_eq_of_deriv_eq_zero hm hm0 hderiv_xstar).symm

end Papers.arxiv_2105_00135
