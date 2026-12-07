module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. S. Shahriyer, A. S. M. Badrudduza, S.
   Shabab, M. K. Kundu, H. Yu, "Opportunistic Relay in Multicast Channels with Generalized
   Shadowed Fading Effects: A Physical Layer Security Perspective", arXiv:2106.08810 (v2),
   https://arxiv.org/abs/2106.08810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08810.OrderStatistics

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Series-Density Integrals, Normalization, Probability Bounds, and PNSMC Duality

This module defines `sopmSeriesIntegral` and `esmcSeriesIntegral` on the multinomial-series
PDFs `minReceiverPDFSeries` and `maxEavesdropperPDFSeries`, establishes Lebesgue integrability
and dominated series interchange on `(0, ∞)`, proves unit normalization and `[0, 1]` probability
bounds for the order-statistic densities and outage/PNSMC integrals, bridges `sopmIntegral` and
`esmcIntegral` to their series counterparts, and proves the PNSMC-SOPM integral duality
$\Pr(\mathcal{C}_{s,m} > 0) = 1 - P_{\mathrm{out}}(0)$ (Eqs. (45), (46)).

## Main declarations

* `sopmSeriesIntegral`, `sopmSeriesIntegral_apply`, `sopmDoubleIntegralRaw`,
  `sopmDoubleIntegralRaw_apply`: double-integral SOPM on multinomial series and the raw printed
  Eq. (43) double integral omitting the leading `1 -`.
* `esmcSeriesIntegral`, `esmcSeriesIntegral_apply`: integral ESMC on multinomial series.
* `hasSum_kappaMu_mass`, `summable_pow_mul_kappaMu_mass`, `integrableOn_tsum_of_fin_sum_le`,
  `integrableOn_and_integral_kappaMuShadowedPDF`: summability and measure-theoretic interchange.
* `minReceiverPDFOrderStat_of_nonpos`, `maxEavesdropperPDFOrderStat_of_nonpos`,
  `integral_Ioi_minReceiverPDFOrderStat_eq_one`,
  `integral_Ioi_maxEavesdropperPDFOrderStat_eq_one`: support vanishing and unit normalization of
  the order-statistic PDFs.
* `sopmIntegral_eq_sopmSeriesIntegral`, `esmcIntegral_eq_esmcSeriesIntegral`,
  `sopmIntegral_bounds`, `pnsmcIntegral_bounds`: end-to-end equivalence between order-statistic
  and series integrals, and `[0, 1]` probability bounds.
* `pnsmcIntegral_eq_one_sub_sopmIntegral_zero`, `sopmTermPair_zero_eq`: PNSMC integral duality
  and zero-rate collapse (Eqs. (45), (46)).
* `sopmDoubleIntegralRaw_ne_sopmIntegral_counterexample`: unit-Rayleigh counterexample for the
  omitted `1 -` in Eq. (43) (`main.tex`, lines 614–626).

## Source correspondence

* `main.tex` (`arXiv:2106.08810v2`, Section III):
  - Eqs. (45) and (46): `pnsmcIntegral_eq_one_sub_sopmIntegral_zero`, `sopmTermPair_zero_eq`.
  - Eqs. (42), (43), and (47): `sopmSeriesIntegral`, `sopmDoubleIntegralRaw`,
    `esmcSeriesIntegral`, `sopmIntegral_eq_sopmSeriesIntegral`,
    `esmcIntegral_eq_esmcSeriesIntegral`.

## Formalization notes

* In `main.tex` (`arXiv:2106.08810v2`), Eq. (43)
  (lines 614–626) omits the leading `1 -` present in Eq. (42) (yielding
  $1 - P_{\mathrm{out}}(\xi_s)$ whenever $P_{\mathrm{out}}(\xi_s) \neq 1/2$) and prints the
  differentials in reversed order `d\lambda_c^* d\lambda_b^*`; `sopmSeriesIntegral` restores `1 -`
  and the matching integration order, and `sopmDoubleIntegralRaw_ne_sopmIntegral_counterexample`
  disproves the literal printed Eq. (43) at symmetric unit Rayleigh parameters with
  $\xi_s = 1$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_08810

/-! ### Series-Density Integral Definitions for SOPM and ESMC -/

/-- Double-integral SOPM $P_{\mathrm{out}}(\xi_s)$ evaluated on the multinomial-series PDFs
`minReceiverPDFSeries` and `maxEavesdropperPDFSeries` for positive integer cluster counts
$\mu_a, \mu_b, \mu_c \ge 1$. -/
def sopmSeriesIntegral (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) : ℝ :=
  1 - ∫ lam_c in Ioi (0 : ℝ),
    maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c *
      ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
        minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b

/-- Evaluation lemma for `sopmSeriesIntegral`. -/
@[simp, grind =]
theorem sopmSeriesIntegral_apply (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) :
    sopmSeriesIntegral P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s =
      1 - ∫ lam_c in Ioi (0 : ℝ),
        maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b := by
  simp only [sopmSeriesIntegral]

/-- Un-repaired double-integral expression as printed in Eq. (43) (`main.tex`, lines
614–626), omitting the leading `1 -` present in Eq. (42). -/
def sopmDoubleIntegralRaw (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) : ℝ :=
  ∫ lam_c in Ioi (0 : ℝ),
    maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c *
      ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
        minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b

/-- Evaluation lemma for `sopmDoubleIntegralRaw`. -/
@[simp, grind =]
theorem sopmDoubleIntegralRaw_apply (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) :
    sopmDoubleIntegralRaw P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s =
      ∫ lam_c in Ioi (0 : ℝ),
        maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b := by
  simp only [sopmDoubleIntegralRaw]

/-- Integral ESMC $\langle \mathcal{C}_{s,m} \rangle$ evaluated on the multinomial-series PDFs
`minReceiverPDFSeries` and `maxEavesdropperPDFSeries` for positive integer cluster counts
$\mu_a, \mu_b, \mu_c \ge 1$. -/
def esmcSeriesIntegral (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) : ℝ :=
  (∫ lam_b in Ioi (0 : ℝ), Real.logb 2 (1 + lam_b) *
    minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b) -
  (∫ lam_c in Ioi (0 : ℝ), Real.logb 2 (1 + lam_c) *
    maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c)

/-- Evaluation lemma for `esmcSeriesIntegral`. -/
@[simp, grind =]
theorem esmcSeriesIntegral_apply (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) :
    esmcSeriesIntegral P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac =
      (∫ lam_b in Ioi (0 : ℝ), Real.logb 2 (1 + lam_b) *
        minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b) -
      (∫ lam_c in Ioi (0 : ℝ), Real.logb 2 (1 + lam_c) *
        maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c) := by
  simp only [esmcSeriesIntegral]

/-! ### Summability and Multinomial Bounds for Series Interchange -/

private lemma kappaMuSeriesCoeff_mul_gamma_div_pow {κ μ m avgSnr : ℝ} (hκ : 0 ≤ κ) (hμ : 0 < μ)
    (hm : 0 < m) (hsnr : 0 < avgSnr) (n : ℕ) :
    kappaMuSeriesCoeff κ μ m avgSnr n * Real.Gamma (μ + (n : ℝ)) /
        kappaMuRate κ μ avgSnr ^ (μ + (n : ℝ)) =
      (m / (μ * κ + m)) ^ m *
        (Real.Gamma (m + (n : ℝ)) / (Real.Gamma m * (n.factorial : ℝ))) *
        (μ * κ / (μ * κ + m)) ^ n := by
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hGμn : Real.Gamma (μ + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  have h1κ : (1 + κ) ≠ 0 := by linarith
  have hμκm : (μ * κ + m) ≠ 0 := by positivity
  rw [kappaMuSeriesCoeff_apply, kappaMuAlpha1_apply, kappaMuRate_apply, kappaMuAlpha3_apply]
  have hr_eq : kappaMuRate κ μ avgSnr = μ * (1 + κ) / avgSnr := kappaMuRate_apply _ _ _
  rw [← hr_eq, Real.rpow_add hr, Real.rpow_natCast, hr_eq]
  have hpow1 : (μ * (1 + κ) / avgSnr) ^ μ = μ ^ μ * (1 + κ) ^ μ / avgSnr ^ μ := by
    rw [Real.div_rpow (by positivity) hsnr.le, Real.mul_rpow hμ.le (by positivity)]
  have hpow2 : (μ * (1 + κ) / avgSnr) ^ n = μ ^ n * (1 + κ) ^ n / avgSnr ^ n := by
    rw [div_pow, mul_pow]
  have hpow3 : (μ ^ 2 * κ * (1 + κ) / ((μ * κ + m) * avgSnr)) ^ n =
      μ ^ (2 * n) * κ ^ n * (1 + κ) ^ n / ((μ * κ + m) ^ n * avgSnr ^ n) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
  have hpowm : (m / (μ * κ + m)) ^ m = m ^ m / (μ * κ + m) ^ m :=
    Real.div_rpow hm.le (by positivity : 0 ≤ μ * κ + m) m
  have hpowr : (μ * κ / (μ * κ + m)) ^ n = μ ^ n * κ ^ n / (μ * κ + m) ^ n := by
    rw [div_pow, mul_pow]
  rw [hpow1, hpow2, hpow3, hpowm, hpowr,
    show μ ^ (2 * n) = μ ^ n * μ ^ n by rw [← pow_add]; ring_nf]
  field_simp [hGμ, hGm, hGμn, hfac, hμ.ne', hm.ne', hsnr.ne', h1κ, hμκm]

/-- Unit normalization of the $\kappa$-$\mu$ shadowed fading series weights. -/
theorem hasSum_kappaMu_mass {κ μ m avgSnr : ℝ} (hκ : 0 ≤ κ) (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) :
    HasSum (fun n : ℕ ↦ kappaMuSeriesCoeff κ μ m avgSnr n * Real.Gamma (μ + (n : ℝ)) /
      kappaMuRate κ μ avgSnr ^ (μ + (n : ℝ))) 1 := by
  have hr := kappaMuRate_pos hμ hsnr hκ
  refine (hasSum_kappaMuNormalizedWeight hμ hm hsnr hκ).congr_fun fun n ↦ ?_
  rw [Real.rpow_neg hr.le, div_eq_mul_inv]
  ring

/-- Polynomial-moment summability of the $\kappa$-$\mu$ shadowed fading weights. -/
theorem summable_pow_mul_kappaMu_mass (k : ℕ) {κ μ m avgSnr : ℝ} (hκ : 0 ≤ κ)
    (hμ : 0 < μ) (hm : 0 < m) (hsnr : 0 < avgSnr) :
    Summable (fun n : ℕ ↦ ((n : ℝ) ^ k) *
      (kappaMuSeriesCoeff κ μ m avgSnr n * Real.Gamma (μ + (n : ℝ)) /
        kappaMuRate κ μ avgSnr ^ (μ + (n : ℝ)))) := by
  set rho := μ * κ / (μ * κ + m)
  have hrho0 : 0 ≤ rho := by positivity
  have hrho1 : rho < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  set q := (1 + rho) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hqrho : 0 < q - rho := by dsimp [q]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((m + q) / (q - rho))
  have hstep : ∀ j ≥ N,
      (Real.Gamma (m + ((j + 1 : ℕ) : ℝ)) / (Real.Gamma m * ((j + 1).factorial : ℝ))) *
          rho ^ (j + 1) ≤
        q * ((Real.Gamma (m + (j : ℝ)) / (Real.Gamma m * (j.factorial : ℝ))) * rho ^ j) := by
    intro j hj
    have hjN : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hj
    have hmul_ineq : (m + (j : ℝ)) * rho ≤ q * ((j : ℝ) + 1) := by
      have h1 : m + q < (N : ℝ) * (q - rho) := (div_lt_iff₀ hqrho).1 hN
      have h2 : (N : ℝ) * (q - rho) ≤ (j : ℝ) * (q - rho) :=
        mul_le_mul_of_nonneg_right hjN hqrho.le
      nlinarith
    have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
    have hGmj : 0 < Real.Gamma (m + (j : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    have hrew : ((m + (j : ℝ)) * Real.Gamma (m + (j : ℝ)) /
        (Real.Gamma m * (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ)))) * (rho ^ j * rho) =
        ((m + (j : ℝ)) * rho / ((j : ℝ) + 1)) *
          ((Real.Gamma (m + (j : ℝ)) / (Real.Gamma m * (j.factorial : ℝ))) * rho ^ j) := by
      push_cast
      field_simp [hGm.ne', hfac, show (j : ℝ) + 1 ≠ 0 by positivity]
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (div_le_iff₀ (by positivity)).2 hmul_ineq
  have htail : ∀ n : ℕ,
      (Real.Gamma (m + ((n + N : ℕ) : ℝ)) / (Real.Gamma m * ((n + N).factorial : ℝ))) *
          rho ^ (n + N) ≤
        q ^ n * ((Real.Gamma (m + (N : ℝ)) / (Real.Gamma m * (N.factorial : ℝ))) * rho ^ N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + N = (n + N) + 1 by omega]
      calc (Real.Gamma (m + (((n + N) + 1 : ℕ) : ℝ)) /
            (Real.Gamma m * (((n + N) + 1).factorial : ℝ))) * rho ^ ((n + N) + 1)
        _ ≤ q * ((Real.Gamma (m + ((n + N : ℕ) : ℝ)) /
              (Real.Gamma m * ((n + N).factorial : ℝ))) * rho ^ (n + N)) :=
          hstep (n + N) (by omega)
        _ ≤ q * (q ^ n * ((Real.Gamma (m + (N : ℝ)) /
              (Real.Gamma m * (N.factorial : ℝ))) * rho ^ N)) :=
          mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (n + 1) * ((Real.Gamma (m + (N : ℝ)) /
              (Real.Gamma m * (N.factorial : ℝ))) * rho ^ N) := by
          rw [pow_succ']; ring
  rw [← summable_nat_add_iff N]
  set B : ℝ := (m / (μ * κ + m)) ^ m *
    ((Real.Gamma (m + (N : ℝ)) / (Real.Gamma m * (N.factorial : ℝ))) * rho ^ N)
  have hgeom_shift : Summable (fun n : ℕ ↦ B * (((n + N : ℕ) : ℝ) ^ k * q ^ n)) := by
    have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
    have hshift : Summable (fun n : ℕ ↦ ((n + N : ℕ) : ℝ) ^ k * q ^ n) := by
      have h := ((summable_pow_mul_geometric_of_norm_lt_one k hq_norm).comp_injective
        (fun a b hab ↦ by linarith : Function.Injective (· + N)))
      have hdiv : Summable (fun n : ℕ ↦ ((n + N : ℕ) : ℝ) ^ k * q ^ (n + N) / q ^ N) :=
        h.div_const (q ^ N)
      refine hdiv.congr fun n ↦ ?_
      rw [pow_add, mul_div_assoc, mul_div_cancel_right₀ _ (pow_ne_zero N hq0.ne')]
    exact hshift.mul_left B
  refine hgeom_shift.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · have h1 := kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ (n + N)
    have h2 : 0 < Real.Gamma (μ + ((n + N : ℕ) : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < kappaMuRate κ μ avgSnr ^ (μ + ((n + N : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (kappaMuRate_pos hμ hsnr hκ) _
    positivity
  · rw [kappaMuSeriesCoeff_mul_gamma_div_pow hκ hμ hm hsnr (n + N)]
    have hbase_nn : 0 ≤ (m / (μ * κ + m)) ^ m :=
      Real.rpow_nonneg (div_nonneg hm.le (by positivity)) m
    have hmul := mul_le_mul_of_nonneg_left (htail n) hbase_nn
    have hrew : ((m / (μ * κ + m)) ^ m *
        (Real.Gamma (m + ((n + N : ℕ) : ℝ)) / (Real.Gamma m * ((n + N).factorial : ℝ))) *
        rho ^ (n + N)) =
        (m / (μ * κ + m)) ^ m *
          ((Real.Gamma (m + ((n + N : ℕ) : ℝ)) / (Real.Gamma m * ((n + N).factorial : ℝ))) *
            rho ^ (n + N)) := by ring
    rw [hrew]
    calc (((n + N : ℕ) : ℝ) ^ k) * ((m / (μ * κ + m)) ^ m *
          ((Real.Gamma (m + ((n + N : ℕ) : ℝ)) / (Real.Gamma m * ((n + N).factorial : ℝ))) *
            rho ^ (n + N)))
      _ ≤ (((n + N : ℕ) : ℝ) ^ k) * ((m / (μ * κ + m)) ^ m * (q ^ n *
          ((Real.Gamma (m + (N : ℝ)) / (Real.Gamma m * (N.factorial : ℝ))) * rho ^ N))) :=
        mul_le_mul_of_nonneg_left hmul (pow_nonneg (Nat.cast_nonneg _) k)
      _ = B * (((n + N : ℕ) : ℝ) ^ k * q ^ n) := by
        dsimp [B]; ring

/-! ### Measure-Theoretic Series Interchange and Single-Hop Distribution Bounds -/

/-- Tonelli/dominated series interchange for nonnegative measurable series on a set `s`. -/
theorem integrableOn_tsum_of_fin_sum_le {ι : Type*} [Countable ι]
    {F : ι → ℝ → ℝ} {G : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hF_meas : ∀ i, Measurable (F i)) (hF_nn : ∀ i x, x ∈ s → 0 ≤ F i x)
    (hG_int : IntegrableOn G s) (hle : ∀ (u : Finset ι) (x : ℝ), x ∈ s → ∑ i ∈ u, F i x ≤ G x) :
    (∀ x ∈ s, Summable fun i ↦ F i x) ∧
      (∀ x ∈ s, ∑' i, F i x ≤ G x) ∧
      IntegrableOn (fun x ↦ ∑' i, F i x) s ∧
      (Summable fun i ↦ ∫ x in s, F i x) ∧
      (∫ x in s, ∑' i, F i x = ∑' i, ∫ x in s, F i x) := by
  have hsum : ∀ x ∈ s, Summable fun i ↦ F i x := fun x hx ↦
    summable_of_sum_le (fun i ↦ hF_nn i x hx) (fun u ↦ hle u x hx)
  have htsum_le : ∀ x ∈ s, ∑' i, F i x ≤ G x := fun x hx ↦
    Real.tsum_le_of_sum_le (fun i ↦ hF_nn i x hx) (fun u ↦ hle u x hx)
  have hF_int : ∀ i, IntegrableOn (F i) s := by
    intro i
    refine hG_int.mono' (hF_meas i).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (hF_nn i x hx)]
    simpa only [Finset.sum_singleton] using hle {i} x hx
  have hsum_int : Summable fun i ↦ ∫ x in s, F i x := by
    refine summable_of_sum_le (c := ∫ x in s, G x)
      (fun i ↦ setIntegral_nonneg hs (hF_nn i)) fun u ↦ ?_
    rw [← integral_finsetSum u fun i _ ↦ hF_int i]
    exact setIntegral_mono_on (integrable_finsetSum u fun i _ ↦ hF_int i) hG_int hs
      (hle u)
  have hsum_norm : Summable fun i ↦ ∫ x in s, ‖F i x‖ := by
    refine hsum_int.congr fun i ↦ ?_
    refine setIntegral_congr_fun hs fun x hx ↦ ?_
    exact (Real.norm_of_nonneg (hF_nn i x hx)).symm
  have htsum_int : IntegrableOn (fun x ↦ ∑' i, F i x) s := by
    refine hG_int.mono' (Measurable.tsum hF_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (tsum_nonneg fun i ↦ hF_nn i x hx)]
    exact htsum_le x hx
  refine ⟨hsum, htsum_le, htsum_int, hsum_int, ?_⟩
  exact (integral_tsum_of_summable_integral_norm hF_int hsum_norm).symm

private lemma measurable_kappaMuShadowedPDF (κ μ m avgSnr : ℝ) :
    Measurable (kappaMuShadowedPDF κ μ m avgSnr) := by
  have hfun : kappaMuShadowedPDF κ μ m avgSnr = fun lam ↦ if 0 < lam then
      ∑' n : ℕ, kappaMuSeriesCoeff κ μ m avgSnr n *
        Real.exp (-(kappaMuRate κ μ avgSnr * lam)) * lam ^ (μ - 1 + (n : ℝ)) else 0 := by
    ext lam
    rcases le_or_gt lam 0 with h | h
    · rw [kappaMuShadowedPDF_of_nonpos h, ite_eq_right (not_lt.2 h)]
    · rw [kappaMuShadowedPDF_of_pos h, ite_eq_left h]
  rw [hfun]
  refine Measurable.ite measurableSet_Ioi (Measurable.tsum fun n ↦ ?_) measurable_const
  fun_prop

/-- Lebesgue integrability and unit integral of `kappaMuShadowedPDF` on `(0, ∞)`. -/
theorem integrableOn_and_integral_kappaMuShadowedPDF {κ μ m avgSnr : ℝ} (hκ : 0 ≤ κ)
    (hμ : 0 < μ) (hm : 0 < m) (hsnr : 0 < avgSnr) :
    IntegrableOn (kappaMuShadowedPDF κ μ m avgSnr) (Ioi 0) ∧
      ∫ lam in Ioi (0 : ℝ), kappaMuShadowedPDF κ μ m avgSnr lam = 1 := by
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  let term : ℕ → ℝ → ℝ := fun n lam ↦
    kappaMuSeriesCoeff κ μ m avgSnr n * Real.exp (-(kappaMuRate κ μ avgSnr * lam)) *
      lam ^ (μ - 1 + (n : ℝ))
  have hterm_meas : ∀ n : ℕ, Measurable (term n) := fun n ↦ by
    dsimp only [term]
    fun_prop
  have hterm_nn : ∀ (n : ℕ) (lam : ℝ), lam ∈ Ioi (0 : ℝ) → 0 ≤ term n lam := by
    intro n lam (hlam : 0 < lam)
    have hc := kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n
    positivity
  have hterm_eq : ∀ (n : ℕ) (lam : ℝ),
      term n lam = kappaMuSeriesCoeff κ μ m avgSnr n *
        (lam ^ ((μ + (n : ℝ)) - 1) * Real.exp (-(kappaMuRate κ μ avgSnr * lam))) := by
    intro n lam
    dsimp only [term]
    rw [show μ - 1 + (n : ℝ) = (μ + (n : ℝ)) - 1 by ring]
    ring
  have hF_int : ∀ n : ℕ, IntegrableOn (term n) (Ioi 0) := by
    intro n
    have hint := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (by positivity : 0 < μ + (n : ℝ)) hr le_rfl
    exact IntegrableOn.congr_fun (hint.const_mul (kappaMuSeriesCoeff κ μ m avgSnr n))
      (fun lam _ ↦ (hterm_eq n lam).symm) measurableSet_Ioi
  have hF_eval : ∀ n : ℕ,
      ∫ lam in Ioi (0 : ℝ), term n lam =
        kappaMuSeriesCoeff κ μ m avgSnr n * Real.Gamma (μ + (n : ℝ)) /
          kappaMuRate κ μ avgSnr ^ (μ + (n : ℝ)) := by
    intro n
    have h1 : ∫ lam in Ioi (0 : ℝ), term n lam =
        kappaMuSeriesCoeff κ μ m avgSnr n *
          ∫ lam in Ioi (0 : ℝ),
            lam ^ ((μ + (n : ℝ)) - 1) * Real.exp (-(kappaMuRate κ μ avgSnr * lam)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ hterm_eq n lam
    rw [h1, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity : 0 < μ + (n : ℝ)) hr,
      Real.rpow_neg hr.le]
    ring
  have hF_sum : Summable fun n : ℕ ↦ ∫ lam in Ioi (0 : ℝ), ‖term n lam‖ := by
    have hnorm : ∀ n : ℕ, ∫ lam in Ioi (0 : ℝ), ‖term n lam‖ = ∫ lam in Ioi (0 : ℝ), term n lam :=
      fun n ↦ setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦
        Real.norm_of_nonneg (hterm_nn n lam hlam)
    simp_rw [hnorm, hF_eval]
    exact (hasSum_kappaMu_mass hκ hμ hm hsnr).summable
  have hsum_int : Summable fun n : ℕ ↦ ∫ lam in Ioi (0 : ℝ), term n lam := by
    simp_rw [hF_eval]
    exact (hasSum_kappaMu_mass hκ hμ hm hsnr).summable
  have hcongr : ∀ lam ∈ Ioi (0 : ℝ), kappaMuShadowedPDF κ μ m avgSnr lam = ∑' n : ℕ, term n lam :=
    fun lam (hlam : 0 < lam) ↦ kappaMuShadowedPDF_of_pos hlam
  have hint_tsum : IntegrableOn (fun lam ↦ ∑' n : ℕ, term n lam) (Ioi 0) := by
    refine ⟨(Measurable.tsum hterm_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · have hle : ∀ lam ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (∑' n : ℕ, term n lam) ≤ ∑' n : ℕ, ENNReal.ofReal (term n lam) := by
        intro lam hlam
        by_cases hs : Summable fun n : ℕ ↦ term n lam
        · rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterm_nn n lam hlam) hs]
        · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
          exact bot_le
      have hlin_le : ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (∑' n : ℕ, term n lam) ≤
          ∫⁻ lam in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (term n lam) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam using hle lam hlam
      refine hlin_le.trans_lt ?_
      rw [lintegral_tsum fun n ↦ (hterm_meas n).ennreal_ofReal.aemeasurable]
      have hterm_lin : ∀ n : ℕ,
          ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (term n lam) =
            ENNReal.ofReal (∫ lam in Ioi (0 : ℝ), term n lam) := by
        intro n
        refine (ofReal_integral_eq_lintegral_ofReal (hF_int n) ?_).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
        exact hterm_nn n lam hlam
      simp_rw [hterm_lin]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ setIntegral_nonneg measurableSet_Ioi (hterm_nn n)) hsum_int]
      exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      exact tsum_nonneg fun n ↦ hterm_nn n lam hlam
  refine ⟨IntegrableOn.congr_fun hint_tsum (fun lam hlam ↦ (hcongr lam hlam).symm)
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  simp_rw [hF_eval]
  exact (hasSum_kappaMu_mass hκ hμ hm hsnr).tsum_eq

private lemma measurable_kappaMuCCDFSeries {μ : ℝ} (hμ : 0 < μ) (κ m avgSnr : ℝ) :
    Measurable (kappaMuCCDFSeries κ μ m avgSnr) := by
  have hfun : kappaMuCCDFSeries κ μ m avgSnr = fun lam ↦ ∑' n : ℕ,
      kappaMuSeriesCoeff κ μ m avgSnr n * kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
        Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * lam) := by
    ext lam; exact kappaMuCCDFSeries_apply _ _ _ _ _
  rw [hfun]
  refine Measurable.tsum fun n ↦ ?_
  have hc : Continuous fun lam : ℝ ↦
      Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * lam) :=
    (Real.continuous_upperIncompleteGamma (by positivity)).comp (continuous_const.mul continuous_id)
  exact Measurable.const_mul hc.measurable _

private lemma bestRelay_meas_and_bounds (P : ℕ)
    {κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 0 < μ_1) (hμ_2 : 0 < μ_2) (hκ_1 : 0 ≤ κ_1) (hκ_2 : 0 ≤ κ_2)
    (hm_1 : 0 < m_1) (hm_2 : 0 < m_2) (hsnr_1 : 0 < avgSnr_1) (hsnr_2 : 0 < avgSnr_2) :
    Measurable (bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2) ∧
      Measurable (bestRelayPDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2) ∧
      (∀ lam : ℝ, 0 ≤ bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam) ∧
      (∀ lam : ℝ, bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ≤ 1) ∧
      (∀ lam : ℝ, 0 ≤ bestRelayPDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam) ∧
      (∀ lam : ℝ, bestRelayPDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ≤
        (P : ℝ) * (kappaMuShadowedPDF κ_1 μ_1 m_1 avgSnr_1 lam +
          kappaMuShadowedPDF κ_2 μ_2 m_2 avgSnr_2 lam)) := by
  have hm1 := measurable_kappaMuShadowedPDF κ_1 μ_1 m_1 avgSnr_1
  have hm2 := measurable_kappaMuShadowedPDF κ_2 μ_2 m_2 avgSnr_2
  have hc1 := measurable_kappaMuCCDFSeries hμ_1 κ_1 m_1 avgSnr_1
  have hc2 := measurable_kappaMuCCDFSeries hμ_2 κ_2 m_2 avgSnr_2
  have hcdf_m : Measurable (bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2) := by
    have hfun : bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 = fun lam ↦
        (1 - kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam *
          kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam) ^ P := by
      ext lam; simp only [bestRelayCDF_apply, dualHopCDF_apply]
    rw [hfun]; fun_prop
  have hpdf_m : Measurable (bestRelayPDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2) := by
    have hfun : bestRelayPDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 = fun lam ↦
        (P : ℝ) * (kappaMuShadowedPDF κ_1 μ_1 m_1 avgSnr_1 lam *
            kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam +
          kappaMuShadowedPDF κ_2 μ_2 m_2 avgSnr_2 lam *
            kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam) *
          (1 - kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam *
            kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam) ^ (P - 1) := by
      ext lam; simp only [bestRelayPDF_apply, dualHopPDF_apply, dualHopCDF_apply]
    rw [hfun]; fun_prop
  have hbounds : ∀ lam : ℝ,
      0 ≤ bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ∧
      bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ≤ 1 ∧
      0 ≤ bestRelayPDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ∧
      bestRelayPDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ≤
        (P : ℝ) * (kappaMuShadowedPDF κ_1 μ_1 m_1 avgSnr_1 lam +
          kappaMuShadowedPDF κ_2 μ_2 m_2 avgSnr_2 lam) := by
    intro lam
    have hc1_nn := kappaMuCCDFSeries_nonneg hμ_1 hm_1 hsnr_1 hκ_1 lam
    have hc1_le := kappaMuCCDFSeries_le_one hμ_1 hm_1 hsnr_1 hκ_1 lam
    have hc2_nn := kappaMuCCDFSeries_nonneg hμ_2 hm_2 hsnr_2 hκ_2 lam
    have hc2_le := kappaMuCCDFSeries_le_one hμ_2 hm_2 hsnr_2 hκ_2 lam
    have hp1 := kappaMuShadowedPDF_nonneg hμ_1 hm_1 hsnr_1 hκ_1 lam
    have hp2 := kappaMuShadowedPDF_nonneg hμ_2 hm_2 hsnr_2 hκ_2 lam
    have hprod_nn : 0 ≤ kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam *
        kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam := mul_nonneg hc1_nn hc2_nn
    have hprod_le : kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam *
        kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam ≤ 1 := by nlinarith
    have hcdf_nn : 0 ≤ dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam := by
      rw [dualHopCDF_apply]; linarith
    have hcdf_le : dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ≤ 1 := by
      rw [dualHopCDF_apply]; linarith
    have hdh_nn : 0 ≤ dualHopPDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam := by
      rw [dualHopPDF_apply]; positivity
    have hdh_le : dualHopPDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ≤
        kappaMuShadowedPDF κ_1 μ_1 m_1 avgSnr_1 lam +
          kappaMuShadowedPDF κ_2 μ_2 m_2 avgSnr_2 lam := by
      rw [dualHopPDF_apply]
      exact add_le_add (mul_le_of_le_one_right hp1 hc2_le) (mul_le_of_le_one_right hp2 hc1_le)
    refine ⟨by rw [bestRelayCDF_apply]; exact pow_nonneg hcdf_nn P,
      by rw [bestRelayCDF_apply]; exact pow_le_one₀ hcdf_nn hcdf_le,
      by rw [bestRelayPDF_apply]; positivity, ?_⟩
    rw [bestRelayPDF_apply]
    calc (P : ℝ) * dualHopPDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam *
          dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ^ (P - 1)
      _ ≤ (P : ℝ) * (kappaMuShadowedPDF κ_1 μ_1 m_1 avgSnr_1 lam +
            kappaMuShadowedPDF κ_2 μ_2 m_2 avgSnr_2 lam) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdh_le (Nat.cast_nonneg P))
          (pow_le_one₀ hcdf_nn hcdf_le) (pow_nonneg hcdf_nn _) (by positivity)
      _ = (P : ℝ) * (kappaMuShadowedPDF κ_1 μ_1 m_1 avgSnr_1 lam +
            kappaMuShadowedPDF κ_2 μ_2 m_2 avgSnr_2 lam) := by ring
  exact ⟨hcdf_m, hpdf_m, fun lam ↦ (hbounds lam).1, fun lam ↦ (hbounds lam).2.1,
    fun lam ↦ (hbounds lam).2.2.1, fun lam ↦ (hbounds lam).2.2.2⟩

private lemma integrableOn_minReceiverPDFOrderStat {P Q G_Q : ℕ}
    {κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab : ℝ}
    (hGQ : 1 ≤ G_Q) (hμ_a : 0 < μ_a) (hμ_b : 0 < μ_b)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hm_a : 0 < m_a) (hm_b : 0 < m_b)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) :
    IntegrableOn
      (minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab) (Ioi 0) := by
  have hμ_btot : 0 < (G_Q : ℝ) * μ_b := mul_pos (Nat.cast_pos.2 hGQ) hμ_b
  have hm_btot : 0 < (G_Q : ℝ) * m_b := mul_pos (Nat.cast_pos.2 hGQ) hm_b
  obtain ⟨hcdf_m, hpdf_m, hcdf_nn, hcdf_le, hpdf_nn, hpdf_le⟩ :=
    bestRelay_meas_and_bounds P hμ_a hμ_btot hκ_a hκ_b hm_a hm_btot hsnr_sa hsnr_ab
  have hbound : IntegrableOn (fun lam ↦ ((Q : ℝ) * (P : ℝ)) *
      (kappaMuShadowedPDF κ_a μ_a m_a avgSnr_sa lam +
        kappaMuShadowedPDF κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam)) (Ioi 0) :=
    ((integrableOn_and_integral_kappaMuShadowedPDF hκ_a hμ_a hm_a hsnr_sa).1.add
      (integrableOn_and_integral_kappaMuShadowedPDF hκ_b hμ_btot hm_btot hsnr_ab).1).const_mul _
  have hmeas : Measurable
      (minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab) := by
    have hfun : minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab =
        fun lam ↦ (Q : ℝ) *
          bestRelayPDF P κ_a μ_a m_a avgSnr_sa κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam *
          (1 - bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam) ^
            (Q - 1) := by
      ext lam; exact minReceiverPDFOrderStat_apply _ _ _ _ _ _ _ _ _ _ _ _
    rw [hfun]; fun_prop
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
  have h1 : 0 ≤ 1 - bestRelayCDF P κ_a μ_a m_a avgSnr_sa
      κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam := by linarith [hcdf_le lam]
  have hmin_nn : 0 ≤ minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa
      κ_b μ_b m_b avgSnr_ab lam := by
    rw [minReceiverPDFOrderStat_apply]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg Q) (hpdf_nn lam)) (pow_nonneg h1 _)
  rw [Real.norm_of_nonneg hmin_nn, minReceiverPDFOrderStat_apply]
  have hpowQ : (1 - bestRelayCDF P κ_a μ_a m_a avgSnr_sa
      κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam) ^ (Q - 1) ≤ 1 :=
    pow_le_one₀ h1 (by linarith [hcdf_nn lam])
  calc (Q : ℝ) * bestRelayPDF P κ_a μ_a m_a avgSnr_sa κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam *
        (1 - bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam) ^
          (Q - 1)
    _ ≤ (Q : ℝ) * ((P : ℝ) * (kappaMuShadowedPDF κ_a μ_a m_a avgSnr_sa lam +
          kappaMuShadowedPDF κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam)) * 1 := by
      have hP : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      have hQ : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      have ha := kappaMuShadowedPDF_nonneg hμ_a hm_a hsnr_sa hκ_a lam
      have hb := kappaMuShadowedPDF_nonneg hμ_btot hm_btot hsnr_ab hκ_b lam
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hpdf_le lam) hQ)
        hpowQ (pow_nonneg h1 _) (by positivity)
    _ = ((Q : ℝ) * (P : ℝ)) * (kappaMuShadowedPDF κ_a μ_a m_a avgSnr_sa lam +
          kappaMuShadowedPDF κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam) := by ring

private lemma integrableOn_maxEavesdropperPDFOrderStat {P W G_W : ℕ}
    {κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac : ℝ}
    (hGW : 1 ≤ G_W) (hμ_a : 0 < μ_a) (hμ_c : 0 < μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_c : 0 ≤ κ_c) (hm_a : 0 < m_a) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ac : 0 < avgSnr_ac) :
    IntegrableOn
      (maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac)
      (Ioi 0) := by
  have hμ_ctot : 0 < (G_W : ℝ) * μ_c := mul_pos (Nat.cast_pos.2 hGW) hμ_c
  have hm_ctot : 0 < (G_W : ℝ) * m_c := mul_pos (Nat.cast_pos.2 hGW) hm_c
  obtain ⟨hcdf_m, hpdf_m, hcdf_nn, hcdf_le, hpdf_nn, hpdf_le⟩ :=
    bestRelay_meas_and_bounds P hμ_a hμ_ctot hκ_a hκ_c hm_a hm_ctot hsnr_sa hsnr_ac
  have hbound : IntegrableOn (fun lam ↦ ((W : ℝ) * (P : ℝ)) *
      (kappaMuShadowedPDF κ_a μ_a m_a avgSnr_sa lam +
        kappaMuShadowedPDF κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam)) (Ioi 0) :=
    ((integrableOn_and_integral_kappaMuShadowedPDF hκ_a hμ_a hm_a hsnr_sa).1.add
      (integrableOn_and_integral_kappaMuShadowedPDF hκ_c hμ_ctot hm_ctot hsnr_ac).1).const_mul _
  have hmeas : Measurable
      (maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac) := by
    have hfun : maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac =
        fun lam ↦ (W : ℝ) *
          bestRelayPDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam *
          bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam ^
            (W - 1) := by
      ext lam; exact maxEavesdropperPDFOrderStat_apply _ _ _ _ _ _ _ _ _ _ _ _
    rw [hfun]; fun_prop
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
  have hmax_nn : 0 ≤ maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa
      κ_c μ_c m_c avgSnr_ac lam := by
    rw [maxEavesdropperPDFOrderStat_apply]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg W) (hpdf_nn lam)) (pow_nonneg (hcdf_nn lam) _)
  rw [Real.norm_of_nonneg hmax_nn, maxEavesdropperPDFOrderStat_apply]
  have hpowW : bestRelayCDF P κ_a μ_a m_a avgSnr_sa
      κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam ^ (W - 1) ≤ 1 :=
    pow_le_one₀ (hcdf_nn lam) (hcdf_le lam)
  calc (W : ℝ) * bestRelayPDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam *
        bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam ^ (W - 1)
    _ ≤ (W : ℝ) * ((P : ℝ) * (kappaMuShadowedPDF κ_a μ_a m_a avgSnr_sa lam +
          kappaMuShadowedPDF κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam)) * 1 := by
      have hP : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      have hW : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
      have ha := kappaMuShadowedPDF_nonneg hμ_a hm_a hsnr_sa hκ_a lam
      have hc := kappaMuShadowedPDF_nonneg hμ_ctot hm_ctot hsnr_ac hκ_c lam
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hpdf_le lam) hW)
        hpowW (pow_nonneg (hcdf_nn lam) _) (by positivity)
    _ = ((W : ℝ) * (P : ℝ)) * (kappaMuShadowedPDF κ_a μ_a m_a avgSnr_sa lam +
          kappaMuShadowedPDF κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam) := by ring

/-! ### PNSMC Integral Duality and Zero-Threshold Collapse (Eqs. (45), (46)) -/

/-- Integral duality $\Pr(\mathcal{C}_{s,m} > 0) = 1 - P_{\mathrm{out}}(0)$ between the PNSMC
double integral and the zero-rate SOPM double integral over `(0, ∞) × (0, ∞)` (valid for all
`P, Q, W : ℕ`, generalizing `1 ≤ P, Q, W`). -/
theorem pnsmcIntegral_eq_one_sub_sopmIntegral_zero {P Q W G_Q G_W : ℕ}
    {κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab κ_c μ_c m_c avgSnr_ac : ℝ}
    (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W) (hμ_a : 0 < μ_a) (hμ_b : 0 < μ_b) (hμ_c : 0 < μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac) :
    pnsmcIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac =
      1 - sopmIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac 0 := by
  let f : ℝ → ℝ := minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
  let g : ℝ → ℝ := maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac
  have hf_int : Integrable f (volume.restrict (Ioi 0)) :=
    integrableOn_minReceiverPDFOrderStat hGQ hμ_a hμ_b hκ_a hκ_b hm_a hm_b hsnr_sa hsnr_ab
  have hg_int : Integrable g (volume.restrict (Ioi 0)) :=
    integrableOn_maxEavesdropperPDFOrderStat hGW hμ_a hμ_c hκ_a hκ_c hm_a hm_c hsnr_sa hsnr_ac
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (μ.prod μ) :=
    hf_int.mul_prod hg_int
  let T : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.2 < p.1 }
  have hT : MeasurableSet T := measurableSet_lt measurable_snd measurable_fst
  have hswap := integral_integral_swap (f := fun x y ↦ T.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
    (x, y)) (hprod_int.indicator hT)
  have hlhs : ∫ lam_b, ∫ lam_c, T.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (lam_b, lam_c) ∂μ ∂μ =
      pnsmcIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac := by
    rw [pnsmcIntegral_def]
    change ∫ lam_b in Ioi (0 : ℝ), ∫ lam_c in Ioi (0 : ℝ),
        T.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (lam_b, lam_c) =
      ∫ lam_b in Ioi (0 : ℝ), f lam_b * ∫ lam_c in Ioc (0 : ℝ) lam_b, g lam_c
    refine setIntegral_congr_fun measurableSet_Ioi fun lam_b _ ↦ ?_
    have hind : (fun lam_c : ℝ ↦ T.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (lam_b, lam_c)) =
        (Iio lam_b).indicator (fun lam_c ↦ f lam_b * g lam_c) := by
      ext lam_c
      simp [T, Set.indicator_apply, Set.mem_Iio]
    rw [hind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hrhs : ∫ lam_c, ∫ lam_b, T.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (lam_b, lam_c) ∂μ ∂μ =
      1 - sopmIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac 0 := by
    have hsopm : 1 - sopmIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac 0 =
        ∫ lam_c in Ioi (0 : ℝ), g lam_c * ∫ lam_b in Ioi lam_c, f lam_b := by
      rw [sopmIntegral_def]
      change 1 - (1 - ∫ lam_c in Ioi (0 : ℝ),
          g lam_c * ∫ lam_b in Ioi (sopmThreshold 0 lam_c), f lam_b) = _
      have hth : ∀ lam_c : ℝ, sopmThreshold 0 lam_c = lam_c := fun lam_c ↦ by
        rw [sopmThreshold_apply, Real.rpow_zero]; ring
      simp_rw [hth]
      ring
    rw [hsopm]
    change ∫ lam_c in Ioi (0 : ℝ), ∫ lam_b in Ioi (0 : ℝ),
        T.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (lam_b, lam_c) = _
    refine setIntegral_congr_fun measurableSet_Ioi fun lam_c (hlam_c : 0 < lam_c) ↦ ?_
    have hind : (fun lam_b : ℝ ↦ T.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (lam_b, lam_c)) =
        (Ioi lam_c).indicator (fun lam_b ↦ f lam_b * g lam_c) := by
      ext lam_b
      simp [T, Set.indicator_apply, Set.mem_Ioi]
    rw [hind, setIntegral_indicator measurableSet_Ioi,
      show Ioi (0 : ℝ) ∩ Ioi lam_c = Ioi lam_c from inter_eq_right.2 (Ioi_subset_Ioi hlam_c.le),
      integral_mul_const, mul_comm]
  rw [← hlhs, hswap, hrhs]

/-- At target secrecy rate $\xi_s = 0$ ($p = 0, q = 1$), `sopmTermPair` collapses from the double
finite sum over `f_2, f_4` to the single finite sum over `f_2 ∈ Finset.range (J_3 + 1)`
(Eq. (46), line 674 of `main.tex`, specializing Eq. (44) at $\xi_s = 0$). -/
theorem sopmTermPair_zero_eq (J_1 J_6 : ℝ) (J_3 J_8 : ℕ) (J_5 J_10 : ℝ) :
    sopmTermPair J_1 J_6 J_3 J_8 J_5 J_10 0 =
      ∑ f_2 ∈ Finset.range (J_3 + 1),
        J_6 * (J_1 * (J_3.factorial : ℝ) / ((f_2.factorial : ℝ) * J_5 ^ (J_3 - f_2 + 1))) *
          ((J_8 + f_2).factorial : ℝ) / (J_10 + J_5) ^ (J_8 + f_2 + 1) := by
  rw [sopmTermPair_apply]
  refine Finset.sum_congr rfl fun f_2 _ ↦ ?_
  rw [Finset.sum_eq_single f_2]
  · simp
  · intro f_4 hf_4 hne
    have hlt : f_4 < f_2 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hf_4)) hne
    have hsub : f_2 - f_4 ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [Real.rpow_zero, sub_self, zero_pow hsub]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.2 (Nat.lt_succ_self f_2))

/-! ### Order-Statistic Density Normalization, Probability Bounds, and Integral Equivalence -/

/-- Vanishing of `minReceiverPDFOrderStat` on `(-∞, 0]`. -/
theorem minReceiverPDFOrderStat_of_nonpos (P Q G_Q : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam = 0 := by
  simp [minReceiverPDFOrderStat_apply, bestRelayPDF_apply, dualHopPDF_apply,
    kappaMuShadowedPDF_of_nonpos hlam]

/-- Vanishing of `maxEavesdropperPDFOrderStat` on `(-∞, 0]`. -/
theorem maxEavesdropperPDFOrderStat_of_nonpos (P W G_W : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam = 0 := by
  simp [maxEavesdropperPDFOrderStat_apply, bestRelayPDF_apply, dualHopPDF_apply,
    kappaMuShadowedPDF_of_nonpos hlam]

/-- Pointwise agreement of `minReceiverPDFOrderStat` and `minReceiverPDFSeries` on all of `ℝ`
(both sides vanish on `(-∞, 0]`). -/
theorem minReceiverPDFOrderStat_eq_series_real {P Q G_Q μ_a μ_b : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hGQ : 1 ≤ G_Q) (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hm_a : 0 < m_a) (hm_b : 0 < m_b)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (lam : ℝ) :
    minReceiverPDFOrderStat P Q G_Q κ_a (μ_a : ℝ) m_a avgSnr_sa
        κ_b (μ_b : ℝ) m_b avgSnr_ab lam =
      minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [minReceiverPDFOrderStat_of_nonpos _ _ _ _ _ _ _ _ _ _ _ hlam,
      minReceiverPDFSeries_of_nonpos _ _ _ _ _ _ _ _ _ _ _ hlam]
  · exact minReceiverPDFOrderStat_eq_series hP hQ hGQ hμ_a hμ_b hκ_a hκ_b hm_a hm_b
      hsnr_sa hsnr_ab hlam

/-- Pointwise agreement of `maxEavesdropperPDFOrderStat` and `maxEavesdropperPDFSeries` on all
of `ℝ` (both sides vanish on `(-∞, 0]`). -/
theorem maxEavesdropperPDFOrderStat_eq_series_real {P W G_W μ_a μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac : ℝ}
    (hP : 1 ≤ P) (hW : 1 ≤ W) (hGW : 1 ≤ G_W) (hμ_a : 1 ≤ μ_a) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_c : 0 ≤ κ_c) (hm_a : 0 < m_a) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ac : 0 < avgSnr_ac) (lam : ℝ) :
    maxEavesdropperPDFOrderStat P W G_W κ_a (μ_a : ℝ) m_a avgSnr_sa
        κ_c (μ_c : ℝ) m_c avgSnr_ac lam =
      maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [maxEavesdropperPDFOrderStat_of_nonpos _ _ _ _ _ _ _ _ _ _ _ hlam,
      maxEavesdropperPDFSeries_of_nonpos _ _ _ _ _ _ _ _ _ _ _ hlam]
  · exact maxEavesdropperPDFOrderStat_eq_series hP hW hGW hμ_a hμ_c hκ_a hκ_c hm_a hm_c
      hsnr_sa hsnr_ac hlam

private lemma continuous_bestRelayCDF (P : ℕ)
    {κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 0 < μ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1) (hκ_1 : 0 ≤ κ_1)
    (hμ_2 : 0 < μ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (hκ_2 : 0 ≤ κ_2) :
    Continuous (bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2) := by
  have hc1 := continuous_kappaMuCCDFSeries hμ_1 hm_1 hsnr_1 hκ_1
  have hc2 := continuous_kappaMuCCDFSeries hμ_2 hm_2 hsnr_2 hκ_2
  have hfun : bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 = fun lam ↦
      (1 - kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam *
        kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam) ^ P := by
    ext lam; simp only [bestRelayCDF_apply, dualHopCDF_apply]
  rw [hfun]
  exact (continuous_const.sub (hc1.mul hc2)).pow P

/-- Unit normalization of the worst-case multicast receiver SNR order-statistic PDF
`minReceiverPDFOrderStat` on `(0, ∞)` for `1 ≤ P, Q, G_Q`. -/
theorem integral_Ioi_minReceiverPDFOrderStat_eq_one {P Q G_Q : ℕ}
    {κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hGQ : 1 ≤ G_Q)
    (hμ_a : 0 < μ_a) (hμ_b : 0 < μ_b) (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) :
    ∫ lam in Ioi (0 : ℝ),
      minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam = 1 := by
  have hμ_btot : 0 < (G_Q : ℝ) * μ_b := mul_pos (Nat.cast_pos.2 hGQ) hμ_b
  have hm_btot : 0 < (G_Q : ℝ) * m_b := mul_pos (Nat.cast_pos.2 hGQ) hm_b
  let F : ℝ → ℝ := fun lam ↦
    1 - (1 - bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam) ^ Q
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    have hcontB := continuous_bestRelayCDF P hμ_a hm_a hsnr_sa hκ_a hμ_btot hm_btot hsnr_ab hκ_b
    exact (continuous_const.sub ((continuous_const.sub hcontB).pow Q)).continuousWithinAt
  have hderiv : ∀ lam ∈ Ioi (0 : ℝ),
      HasDerivAt F
        (minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam) lam := by
    intro lam (hlam : 0 < lam)
    have hB := hasDerivAt_bestRelayCDF (P := P) hμ_a hm_a hsnr_sa hκ_a hμ_btot hm_btot
      hsnr_ab hκ_b hlam
    refine (((hB.const_sub (1 : ℝ)).pow Q).const_sub (1 : ℝ)).congr_deriv ?_
    rw [minReceiverPDFOrderStat_apply]
    ring
  have hint := integrableOn_minReceiverPDFOrderStat (P := P) (Q := Q) hGQ hμ_a hμ_b hκ_a hκ_b
    hm_a hm_b hsnr_sa hsnr_ab
  have hlim : Tendsto F atTop (𝓝 1) := by
    have hB := tendsto_bestRelayCDF_atTop_one P hμ_a hm_a hsnr_sa hκ_a hμ_btot hm_btot hsnr_ab hκ_b
    have hpow := (tendsto_const_nhds (x := (1 : ℝ)).sub hB).pow Q
    rw [sub_self, zero_pow (by omega : Q ≠ 0)] at hpow
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hpow
    rwa [sub_zero] at h1
  have h0 : F 0 = 0 := by
    dsimp only [F]
    rw [bestRelayCDF_zero hP hμ_a hm_a hsnr_sa hκ_a hμ_btot hm_btot hsnr_ab hκ_b,
      sub_zero, one_pow, sub_self]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim, h0, sub_zero]

/-- Unit normalization of the best-case eavesdropper SNR order-statistic PDF
`maxEavesdropperPDFOrderStat` on `(0, ∞)` for `1 ≤ P, W, G_W`. -/
theorem integral_Ioi_maxEavesdropperPDFOrderStat_eq_one {P W G_W : ℕ}
    {κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac : ℝ}
    (hP : 1 ≤ P) (hW : 1 ≤ W) (hGW : 1 ≤ G_W)
    (hμ_a : 0 < μ_a) (hμ_c : 0 < μ_c) (hκ_a : 0 ≤ κ_a) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_c : 0 < m_c) (hsnr_sa : 0 < avgSnr_sa) (hsnr_ac : 0 < avgSnr_ac) :
    ∫ lam in Ioi (0 : ℝ),
      maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam = 1 := by
  have hμ_ctot : 0 < (G_W : ℝ) * μ_c := mul_pos (Nat.cast_pos.2 hGW) hμ_c
  have hm_ctot : 0 < (G_W : ℝ) * m_c := mul_pos (Nat.cast_pos.2 hGW) hm_c
  let G : ℝ → ℝ := fun lam ↦
    bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam ^ W
  have hcont : ContinuousWithinAt G (Ici 0) 0 := by
    have hcontB := continuous_bestRelayCDF P hμ_a hm_a hsnr_sa hκ_a hμ_ctot hm_ctot hsnr_ac hκ_c
    exact (hcontB.pow W).continuousWithinAt
  have hderiv : ∀ lam ∈ Ioi (0 : ℝ),
      HasDerivAt G
        (maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam)
        lam := by
    intro lam (hlam : 0 < lam)
    have hB := hasDerivAt_bestRelayCDF (P := P) hμ_a hm_a hsnr_sa hκ_a hμ_ctot hm_ctot
      hsnr_ac hκ_c hlam
    refine (hB.pow W).congr_deriv ?_
    rw [maxEavesdropperPDFOrderStat_apply]
    ring
  have hint := integrableOn_maxEavesdropperPDFOrderStat (P := P) (W := W) hGW hμ_a hμ_c hκ_a hκ_c
    hm_a hm_c hsnr_sa hsnr_ac
  have hlim : Tendsto G atTop (𝓝 1) := by
    have hB := tendsto_bestRelayCDF_atTop_one P hμ_a hm_a hsnr_sa hκ_a hμ_ctot hm_ctot hsnr_ac hκ_c
    have hpow := hB.pow W
    rwa [one_pow] at hpow
  have h0 : G 0 = 0 := by
    dsimp only [G]
    rw [bestRelayCDF_zero hP hμ_a hm_a hsnr_sa hκ_a hμ_ctot hm_ctot hsnr_ac hκ_c,
      zero_pow (by omega : W ≠ 0)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim, h0, sub_zero]

/-- Equivalence between the order-statistic SOPM double integral `sopmIntegral` and the
multinomial-series SOPM double integral `sopmSeriesIntegral` (Eq. (42)) for all
`ξ_s : ℝ`. -/
theorem sopmIntegral_eq_sopmSeriesIntegral {P Q W G_Q G_W μ_a μ_b μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W)
    (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac)
    (ξ_s : ℝ) :
    sopmIntegral P Q W G_Q G_W κ_a (μ_a : ℝ) m_a avgSnr_sa κ_b (μ_b : ℝ) m_b avgSnr_ab
        κ_c (μ_c : ℝ) m_c avgSnr_ac ξ_s =
      sopmSeriesIntegral P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s := by
  rw [sopmIntegral_def, sopmSeriesIntegral_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun lam_c (hlam_c : 0 < lam_c) ↦ ?_
  rw [maxEavesdropperPDFOrderStat_eq_series hP hW hGW hμ_a hμ_c hκ_a hκ_c hm_a hm_c
    hsnr_sa hsnr_ac hlam_c]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun lam_b _ ↦ ?_
  exact minReceiverPDFOrderStat_eq_series_real hP hQ hGQ hμ_a hμ_b hκ_a hκ_b hm_a hm_b
    hsnr_sa hsnr_ab lam_b

/-- Equivalence between the order-statistic ESMC integral `esmcIntegral` and the
multinomial-series ESMC integral `esmcSeriesIntegral` (Eq. (47)). -/
theorem esmcIntegral_eq_esmcSeriesIntegral {P Q W G_Q G_W μ_a μ_b μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W)
    (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac) :
    esmcIntegral P Q W G_Q G_W κ_a (μ_a : ℝ) m_a avgSnr_sa κ_b (μ_b : ℝ) m_b avgSnr_ab
        κ_c (μ_c : ℝ) m_c avgSnr_ac =
      esmcSeriesIntegral P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac := by
  rw [esmcIntegral_def, esmcSeriesIntegral_apply]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun lam_b (hlam_b : 0 < lam_b) ↦ ?_
    rw [minReceiverPDFOrderStat_eq_series hP hQ hGQ hμ_a hμ_b hκ_a hκ_b hm_a hm_b
      hsnr_sa hsnr_ab hlam_b]
  · refine setIntegral_congr_fun measurableSet_Ioi fun lam_c (hlam_c : 0 < lam_c) ↦ ?_
    rw [maxEavesdropperPDFOrderStat_eq_series hP hW hGW hμ_a hμ_c hκ_a hκ_c hm_a hm_c
      hsnr_sa hsnr_ac hlam_c]

/-- Probability bounds `0 ≤ sopmIntegral ≤ 1` for `1 ≤ P, Q, W, G_Q, G_W` and all `ξ_s : ℝ`. -/
theorem sopmIntegral_bounds {P Q W G_Q G_W : ℕ}
    {κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab κ_c μ_c m_c avgSnr_ac : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W)
    (hμ_a : 0 < μ_a) (hμ_b : 0 < μ_b) (hμ_c : 0 < μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac)
    (ξ_s : ℝ) :
    0 ≤ sopmIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac ξ_s ∧
      sopmIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac ξ_s ≤ 1 := by
  let f := minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
  let g := maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac
  have hμ_btot : 0 < (G_Q : ℝ) * μ_b := mul_pos (Nat.cast_pos.2 hGQ) hμ_b
  have hm_btot : 0 < (G_Q : ℝ) * m_b := mul_pos (Nat.cast_pos.2 hGQ) hm_b
  have hμ_ctot : 0 < (G_W : ℝ) * μ_c := mul_pos (Nat.cast_pos.2 hGW) hμ_c
  have hm_ctot : 0 < (G_W : ℝ) * m_c := mul_pos (Nat.cast_pos.2 hGW) hm_c
  obtain ⟨_, _, hbcdf_nn, hbcdf_le, hbpdf_nn, _⟩ :=
    bestRelay_meas_and_bounds P hμ_a hμ_btot hκ_a hκ_b hm_a hm_btot hsnr_sa hsnr_ab
  obtain ⟨_, hgB_m, hccdf_nn, _, hcpdf_nn, _⟩ :=
    bestRelay_meas_and_bounds P hμ_a hμ_ctot hκ_a hκ_c hm_a hm_ctot hsnr_sa hsnr_ac
  have hf_nn : ∀ lam, 0 ≤ f lam := fun lam ↦ by
    dsimp only [f]
    rw [minReceiverPDFOrderStat_apply]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg Q) (hbpdf_nn lam))
      (pow_nonneg (sub_nonneg.2 (hbcdf_le lam)) _)
  have hg_nn : ∀ lam, 0 ≤ g lam := fun lam ↦ by
    dsimp only [g]
    rw [maxEavesdropperPDFOrderStat_apply]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg W) (hcpdf_nn lam))
      (pow_nonneg (hccdf_nn lam) _)
  have hf_int := integrableOn_minReceiverPDFOrderStat (P := P) (Q := Q) hGQ hμ_a hμ_b hκ_a hκ_b
    hm_a hm_b hsnr_sa hsnr_ab
  have hg_int := integrableOn_maxEavesdropperPDFOrderStat (P := P) (W := W) hGW hμ_a hμ_c hκ_a hκ_c
    hm_a hm_c hsnr_sa hsnr_ac
  have hf_one := integral_Ioi_minReceiverPDFOrderStat_eq_one hP hQ hGQ hμ_a hμ_b hκ_a hκ_b
    hm_a hm_b hsnr_sa hsnr_ab
  have hg_one := integral_Ioi_maxEavesdropperPDFOrderStat_eq_one hP hW hGW hμ_a hμ_c hκ_a hκ_c
    hm_a hm_c hsnr_sa hsnr_ac
  have hind_eq : ∀ t : ℝ, (Ioi t).indicator f = (Ioi (max t 0)).indicator f := by
    intro t
    ext lam
    rcases le_or_gt lam 0 with hlam | hlam
    · have hf0 : f lam = 0 :=
        minReceiverPDFOrderStat_of_nonpos _ _ _ _ _ _ _ _ _ _ _ hlam
      simp [Set.indicator_apply, hf0]
    · simp [Set.indicator_apply, max_lt_iff, hlam]
  have htail_eq : ∀ t : ℝ, ∫ lam in Ioi t, f lam = ∫ lam in Ioi (max t 0), f lam := fun t ↦ by
    rw [← integral_indicator measurableSet_Ioi, hind_eq t, integral_indicator measurableSet_Ioi]
  let tail : ℝ → ℝ := fun t ↦ ∫ lam in Ioi (max t 0), f lam
  have htail_nn : ∀ t : ℝ, 0 ≤ tail t := fun t ↦
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hf_nn _
  have htail_le : ∀ t : ℝ, tail t ≤ 1 := fun t ↦
    (setIntegral_mono_set hf_int (ae_of_all _ hf_nn)
      (Ioi_subset_Ioi (le_max_right t 0)).eventuallySubset).trans_eq hf_one
  have htail_anti : Antitone tail := fun t₁ t₂ ht12 ↦
    setIntegral_mono_set (hf_int.mono_set (Ioi_subset_Ioi (le_max_right t₁ 0)))
      (ae_of_all _ hf_nn) (Ioi_subset_Ioi (max_le_max_right 0 ht12)).eventuallySubset
  have hg_meas : Measurable g := by
    have hfun : g = fun lam ↦ (W : ℝ) *
        bestRelayPDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam *
        bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam ^
          (W - 1) := by
      ext lam; exact maxEavesdropperPDFOrderStat_apply _ _ _ _ _ _ _ _ _ _ _ _
    have hc_meas :=
      (continuous_bestRelayCDF P hμ_a hm_a hsnr_sa hκ_a hμ_ctot hm_ctot hsnr_ac hκ_c).measurable
    rw [hfun]; exact ((measurable_const.mul hgB_m).mul (hc_meas.pow_const _))
  have hth_meas : Measurable (sopmThreshold ξ_s) := by
    have hfun : sopmThreshold ξ_s = fun lam_c ↦ (2 : ℝ) ^ ξ_s * (1 + lam_c) - 1 := by
      ext lam_c; exact sopmThreshold_apply ξ_s lam_c
    rw [hfun]; fun_prop
  have houter_int :
      IntegrableOn (fun lam_c ↦ g lam_c * tail (sopmThreshold ξ_s lam_c)) (Ioi 0) := by
    refine hg_int.mono'
      (hg_meas.mul (htail_anti.measurable.comp hth_meas)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam_c _
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn lam_c) (htail_nn _))]
    exact mul_le_of_le_one_right (hg_nn lam_c) (htail_le _)
  have houter_nn : 0 ≤ ∫ lam_c in Ioi (0 : ℝ),
      g lam_c * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), f lam_b :=
    setIntegral_nonneg measurableSet_Ioi fun lam_c _ ↦ by
      rw [htail_eq]; exact mul_nonneg (hg_nn lam_c) (htail_nn _)
  have houter_le : ∫ lam_c in Ioi (0 : ℝ),
      g lam_c * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), f lam_b ≤ 1 := by
    have hrew : ∫ lam_c in Ioi (0 : ℝ),
        g lam_c * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), f lam_b =
        ∫ lam_c in Ioi (0 : ℝ), g lam_c * tail (sopmThreshold ξ_s lam_c) :=
      setIntegral_congr_fun measurableSet_Ioi fun lam_c _ ↦ by rw [htail_eq]
    rw [hrew, ← hg_one]
    exact setIntegral_mono_on houter_int hg_int measurableSet_Ioi fun lam_c _ ↦
      mul_le_of_le_one_right (hg_nn lam_c) (htail_le _)
  rw [sopmIntegral_def]
  change 0 ≤ 1 - ∫ lam_c in Ioi (0 : ℝ), g lam_c *
      ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), f lam_b ∧
    1 - ∫ lam_c in Ioi (0 : ℝ), g lam_c *
      ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), f lam_b ≤ 1
  exact ⟨by linarith, by linarith⟩

/-- Probability bounds `0 ≤ pnsmcIntegral ≤ 1` for `1 ≤ P, Q, W, G_Q, G_W`. -/
theorem pnsmcIntegral_bounds {P Q W G_Q G_W : ℕ}
    {κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab κ_c μ_c m_c avgSnr_ac : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W)
    (hμ_a : 0 < μ_a) (hμ_b : 0 < μ_b) (hμ_c : 0 < μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac) :
    0 ≤ pnsmcIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac ∧
      pnsmcIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac ≤ 1 := by
  have hb := sopmIntegral_bounds hP hQ hW hGQ hGW hμ_a hμ_b hμ_c hκ_a hκ_b hκ_c
    hm_a hm_b hm_c hsnr_sa hsnr_ab hsnr_ac 0
  rw [pnsmcIntegral_eq_one_sub_sopmIntegral_zero hGQ hGW hμ_a hμ_b hμ_c hκ_a hκ_b hκ_c
    hm_a hm_b hm_c hsnr_sa hsnr_ab hsnr_ac]
  exact ⟨by linarith, by linarith⟩

private lemma unitRayleigh_kappaMuSeriesCoeff (n : ℕ) :
    kappaMuSeriesCoeff 0 1 1 1 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [kappaMuSeriesCoeff_apply, kappaMuAlpha1_apply, kappaMuAlpha3_apply]
  | succ n => simp [kappaMuSeriesCoeff_apply, kappaMuAlpha3_apply]

private lemma unitRayleigh_kappaMuShadowedPDF {lam : ℝ} (hlam : 0 < lam) :
    kappaMuShadowedPDF 0 1 1 1 lam = Real.exp (-lam) := by
  rw [kappaMuShadowedPDF_of_pos hlam]
  simp_rw [unitRayleigh_kappaMuSeriesCoeff]
  rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
  simp [kappaMuRate_apply]

private lemma unitRayleigh_kappaMuCCDFSeries {lam : ℝ} (hlam : 0 ≤ lam) :
    kappaMuCCDFSeries 0 1 1 1 lam = Real.exp (-lam) := by
  rw [kappaMuCCDFSeries_apply]
  simp_rw [unitRayleigh_kappaMuSeriesCoeff]
  rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
  simp [kappaMuRate_apply, Real.upperIncompleteGamma_one_left hlam]

/-- Concrete unit-Rayleigh counterexample (`ξ_s = 1`) showing that the literal printed
Eq. (43) double integral `sopmDoubleIntegralRaw` (`main.tex`, lines 614–626, omitting `1 -`)
evaluates to `Real.exp (-2) / 3` whereas `sopmIntegral` equals `1 - Real.exp (-2) / 3`. -/
theorem sopmDoubleIntegralRaw_ne_sopmIntegral_counterexample :
    sopmDoubleIntegralRaw 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 1 ≠
      sopmIntegral 1 1 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 1 := by
  have hmin_eq : ∀ {lam : ℝ}, 0 < lam →
      minReceiverPDFSeries 1 1 1 1 1 0 1 1 0 1 1 lam = 2 * Real.exp (-2 * lam) := by
    intro lam hlam
    have h1 := minReceiverPDFOrderStat_eq_series (P := 1) (Q := 1) (G_Q := 1)
      (μ_a := 1) (μ_b := 1) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one hlam
    simp only [Nat.cast_one] at h1
    rw [← h1, minReceiverPDFOrderStat_apply, bestRelayPDF_apply, dualHopPDF_apply]
    simp only [one_mul, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
      unitRayleigh_kappaMuShadowedPDF hlam, unitRayleigh_kappaMuCCDFSeries hlam.le]
    rw [← Real.exp_add]
    ring_nf
  have hmax_eq : ∀ {lam : ℝ}, 0 < lam →
      maxEavesdropperPDFSeries 1 1 1 1 1 0 1 1 0 1 1 lam = 2 * Real.exp (-2 * lam) := by
    intro lam hlam
    have h1 := maxEavesdropperPDFOrderStat_eq_series (P := 1) (W := 1) (G_W := 1)
      (μ_a := 1) (μ_c := 1) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one hlam
    simp only [Nat.cast_one] at h1
    rw [← h1, maxEavesdropperPDFOrderStat_apply, bestRelayPDF_apply, dualHopPDF_apply]
    simp only [one_mul, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
      unitRayleigh_kappaMuShadowedPDF hlam, unitRayleigh_kappaMuCCDFSeries hlam.le]
    rw [← Real.exp_add]
    ring_nf
  have hinner : ∀ {lam_c : ℝ}, 0 < lam_c →
      ∫ lam_b in Ioi (sopmThreshold 1 lam_c),
          minReceiverPDFSeries 1 1 1 1 1 0 1 1 0 1 1 lam_b =
        Real.exp (-2 * (2 * lam_c + 1)) := by
    intro lam_c hlam_c
    have hth : sopmThreshold 1 lam_c = 2 * lam_c + 1 := by
      rw [sopmThreshold_apply, Real.rpow_one]; ring
    rw [hth]
    have hcongr :
        ∫ lam_b in Ioi (2 * lam_c + 1), minReceiverPDFSeries 1 1 1 1 1 0 1 1 0 1 1 lam_b =
          2 * ∫ lam_b in Ioi (2 * lam_c + 1),
            lam_b ^ ((1 : ℝ) - 1) * Real.exp (-((2 : ℝ) * lam_b)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun lam_b (hlam_b : 2 * lam_c + 1 < lam_b) ↦ ?_
      rw [hmin_eq (by linarith)]
      simp only [sub_self, Real.rpow_zero, one_mul]
      ring_nf
    rw [hcongr, Real.integral_Ioi_rpow_mul_exp_neg_mul 1 (by norm_num) (by linarith),
      Real.rpow_neg (by norm_num), Real.rpow_one,
      Real.upperIncompleteGamma_one_left (by positivity)]
    have hexp : -(2 * (2 * lam_c + 1)) = -2 * (2 * lam_c + 1) := by ring
    rw [hexp]
    ring
  have hraw : sopmDoubleIntegralRaw 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 1 = Real.exp (-2) / 3 := by
    rw [sopmDoubleIntegralRaw_apply]
    have hcongr :
        ∫ lam_c in Ioi (0 : ℝ),
            maxEavesdropperPDFSeries 1 1 1 1 1 0 1 1 0 1 1 lam_c *
              ∫ lam_b in Ioi (sopmThreshold 1 lam_c),
                minReceiverPDFSeries 1 1 1 1 1 0 1 1 0 1 1 lam_b =
          2 * Real.exp (-2) * ∫ lam_c in Ioi (0 : ℝ),
            lam_c ^ ((1 : ℝ) - 1) * Real.exp (-((6 : ℝ) * lam_c)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun lam_c (hlam_c : 0 < lam_c) ↦ ?_
      rw [hmax_eq hlam_c, hinner hlam_c]
      simp only [sub_self, Real.rpow_zero, one_mul]
      calc 2 * Real.exp (-2 * lam_c) * Real.exp (-2 * (2 * lam_c + 1))
        _ = 2 * (Real.exp (-2 * lam_c) * Real.exp (-4 * lam_c + (-2))) := by
            ring_nf
        _ = 2 * Real.exp (-2 * lam_c + (-4 * lam_c + (-2))) := by
            rw [← Real.exp_add]
        _ = 2 * Real.exp (-2 + (-(6 * lam_c))) := by ring_nf
        _ = 2 * (Real.exp (-2) * Real.exp (-(6 * lam_c))) := by rw [Real.exp_add]
        _ = 2 * Real.exp (-2) * Real.exp (-(6 * lam_c)) := by ring
    rw [hcongr,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 1) (by norm_num),
      Real.rpow_neg (by norm_num), Real.rpow_one, Real.Gamma_one, mul_one]
    ring
  have hsopm : sopmIntegral 1 1 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 1 = 1 - Real.exp (-2) / 3 := by
    have heq := sopmIntegral_eq_sopmSeriesIntegral (P := 1) (Q := 1) (W := 1) (G_Q := 1) (G_W := 1)
      (μ_a := 1) (μ_b := 1) (μ_c := 1) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one 1
    simp only [Nat.cast_one] at heq
    rw [heq, sopmSeriesIntegral_apply, ← sopmDoubleIntegralRaw_apply, hraw]
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  rw [hraw, hsopm]
  linarith

end Papers.arxiv_2106_08810

end
