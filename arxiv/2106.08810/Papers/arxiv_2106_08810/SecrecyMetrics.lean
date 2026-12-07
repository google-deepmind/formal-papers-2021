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

public import Papers.arxiv_2106_08810.SopmClosedForm

import Mathlib.Data.Finsupp.Encodable

/-!
# Closed-Form Ergodic Secrecy Multicast Capacity (ESMC) and Counterexamples

This module proves the closed-form series evaluation of the ergodic secrecy multicast capacity
(ESMC) in terms of the exponential integral $E_1$ (Eqs. (47), (48) of
`arXiv:2106.08810v2`) and constructs concrete unit-parameter counterexamples disproving the two
sign typos in the raw printed formulas Eq. (44) (line 588) and Eq. (48) (line 703).

## Main declarations

* `esmcSeriesIntegral_eq_esmcClosedForm`, `esmcIntegral_eq_esmcClosedForm`: closed-form series
  evaluation of ESMC (Eqs. (47), (48)).
* `sopmClosedFormRaw_ne_sopmSeriesIntegral_counterexample`,
  `sopmClosedFormRaw_ne_sopmIntegral_counterexample`: unit-parameter counterexamples showing that
  the raw printed SOPM formula `sopmClosedFormRaw` (Eq. (44), line 588) evaluates to `1`
  rather than `1 / 2`.
* `esmcClosedFormRaw_ne_esmcSeriesIntegral_counterexample`,
  `esmcClosedFormRaw_ne_esmcIntegral_counterexample`: unit-parameter counterexamples showing that
  the raw printed ESMC formula `esmcClosedFormRaw` (Eq. (48), line 703) evaluates to
  `Real.exp 2 * Real.expIntegralE1 2 / Real.log 2 > 0` rather than `0`.
* `multiNode_nondegenerate_witness`: joint instantiation of all SOPM, PNSMC, and ESMC theorems
  on a heterogeneous `P = Q = W = G_Q = G_W = 2` network.

## Source correspondence

* `main.tex` (`arXiv:2106.08810v2`, Section III):
  - Eqs. (47) and (48): `esmcSeriesIntegral_eq_esmcClosedForm`,
    `esmcIntegral_eq_esmcClosedForm`.

## Formalization notes

* In `main.tex` (`arXiv:2106.08810v2`), Eq. (44)
  (line 588) prints a minus sign before the second inner series ($\mathcal{J}_2 / \omega_6$ branch)
  inside $1 - [\cdots]$ (`sopmClosedFormRaw_ne_sopmIntegral_counterexample`).
* Eq. (48) (line 703) prints a minus sign before the second inner series
  ($\mathcal{J}_7 / D_8$ branch) inside $-\sum [\cdots]$
  (`esmcClosedFormRaw_ne_esmcIntegral_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_08810

/-! ### ESMC Closed-Form Evaluation (Eqs. (47), (48)) -/

private lemma esmcSingleTerm_mul (a coeff : ℝ) (deg : ℕ) (rate : ℝ) :
    esmcSingleTerm (a * coeff) deg rate = a * esmcSingleTerm coeff deg rate := by
  rw [esmcSingleTerm_apply, esmcSingleTerm_apply]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

private lemma esmcSingleTerm_eq_integral (coeff : ℝ) (deg : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    esmcSingleTerm coeff deg rate =
      coeff * ∫ x in Ioi (0 : ℝ), Real.logb 2 (1 + x) * x ^ deg * Real.exp (-(rate * x)) := by
  rw [Real.integral_Ioi_logb_two_one_add_mul_pow_exp_neg deg hrate, esmcSingleTerm_apply]
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  set D := deg - d
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hDfac : (D.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero D)
  have hrate_p : rate ^ (deg + 1) ≠ 0 := (pow_pos hrate _).ne'
  have hrate_D : rate ^ D ≠ 0 := (pow_pos hrate _).ne'
  have hexp_p : Real.exp (-rate) ≠ 0 := (Real.exp_pos _).ne'
  have hterm1 :
      (-1 : ℝ) ^ (D - 1 : ℤ) * (-Real.expIntegralE1 rate) / ((1 / rate) ^ D * Real.exp (-rate)) =
        (-1 : ℝ) ^ D * rate ^ D * Real.exp rate * Real.expIntegralE1 rate := by
    have hneg1 : (-1 : ℝ) ^ (D - 1 : ℤ) * (-1 : ℝ) = (-1 : ℝ) ^ D := by
      have h1 : (-1 : ℝ) ^ (D - 1 : ℤ) * (-1 : ℝ) ^ (1 : ℤ) = (-1 : ℝ) ^ ((D - 1 : ℤ) + 1) :=
        (zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) _ _).symm
      rw [zpow_one, sub_add_cancel, zpow_natCast] at h1
      exact h1
    rw [one_div, inv_pow, Real.exp_neg]
    calc (-1 : ℝ) ^ (D - 1 : ℤ) * (-Real.expIntegralE1 rate) / ((rate ^ D)⁻¹ * (Real.exp rate)⁻¹)
      _ = ((-1 : ℝ) ^ (D - 1 : ℤ) * (-1 : ℝ)) * Real.expIntegralE1 rate *
            (rate ^ D * Real.exp rate) := by
          field_simp [hrate_D, (Real.exp_pos rate).ne']
      _ = (-1 : ℝ) ^ D * rate ^ D * Real.exp rate * Real.expIntegralE1 rate := by
          rw [hneg1]; ring
  have hsum_j :
      (∑ j ∈ Finset.Icc 1 D, ((j - 1).factorial : ℝ) / ((-1 / rate) ^ (D - j))) =
        ∑ j ∈ Finset.Icc 1 D, ((j - 1).factorial : ℝ) * (-rate) ^ (D - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinv : -1 / rate = (-rate)⁻¹ := by ring
    rw [hinv, inv_pow, div_inv_eq_mul]
  rw [hterm1, hsum_j]
  field_simp [hlog, hDfac, hrate_p]

private lemma integrableOn_mul_kappaMuShadowedPDF {κ μ m avgSnr : ℝ} (hκ : 0 ≤ κ)
    (hμ : 0 < μ) (hm : 0 < m) (hsnr : 0 < avgSnr) :
    IntegrableOn (fun lam : ℝ ↦ lam * kappaMuShadowedPDF κ μ m avgSnr lam) (Ioi 0) := by
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  let term : ℕ → ℝ → ℝ := fun n lam ↦
    kappaMuSeriesCoeff κ μ m avgSnr n * Real.exp (-(kappaMuRate κ μ avgSnr * lam)) *
      lam ^ ((μ + 1 + (n : ℝ)) - 1)
  have hterm_meas : ∀ n : ℕ, Measurable (term n) := fun n ↦ by dsimp only [term]; fun_prop
  have hterm_nn : ∀ (n : ℕ) (lam : ℝ), lam ∈ Ioi (0 : ℝ) → 0 ≤ term n lam := by
    intro n lam (hlam : 0 < lam)
    have := kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n; positivity
  have hF_int : ∀ n : ℕ, IntegrableOn (term n) (Ioi 0) := fun n ↦ by
    have hbase := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (by positivity : 0 < μ + 1 + (n : ℝ)) hr le_rfl
    exact IntegrableOn.congr_fun (hbase.const_mul (kappaMuSeriesCoeff κ μ m avgSnr n))
      (fun lam _ ↦ by dsimp only [term]; ring) measurableSet_Ioi
  have hF_eval : ∀ n : ℕ,
      ∫ lam in Ioi (0 : ℝ), term n lam =
        (μ + (n : ℝ)) / kappaMuRate κ μ avgSnr *
          (kappaMuSeriesCoeff κ μ m avgSnr n * Real.Gamma (μ + (n : ℝ)) /
            kappaMuRate κ μ avgSnr ^ (μ + (n : ℝ))) := by
    intro n
    have h1 : ∫ lam in Ioi (0 : ℝ), term n lam =
        kappaMuSeriesCoeff κ μ m avgSnr n * ∫ lam in Ioi (0 : ℝ),
          lam ^ ((μ + 1 + (n : ℝ)) - 1) * Real.exp (-(kappaMuRate κ μ avgSnr * lam)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by dsimp only [term]; ring
    have hr_neg : kappaMuRate κ μ avgSnr ^ (-((μ + (n : ℝ)) + 1)) =
        (kappaMuRate κ μ avgSnr ^ (μ + (n : ℝ)))⁻¹ * (kappaMuRate κ μ avgSnr)⁻¹ := by
      rw [Real.rpow_neg hr.le, Real.rpow_add hr, Real.rpow_one, mul_inv]
    rw [h1,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity : 0 < μ + 1 + (n : ℝ)) hr,
      show μ + 1 + (n : ℝ) = (μ + (n : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by positivity), hr_neg]
    have hrp : kappaMuRate κ μ avgSnr ^ (μ + (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hr.ne', hrp]
  have hsum_int : Summable fun n : ℕ ↦ ∫ lam in Ioi (0 : ℝ), term n lam := by
    simp_rw [hF_eval]
    have h0 := (hasSum_kappaMu_mass hκ hμ hm hsnr).summable.mul_left (μ / kappaMuRate κ μ avgSnr)
    have h1 := (summable_pow_mul_kappaMu_mass 1 hκ hμ hm hsnr).mul_left (1 / kappaMuRate κ μ avgSnr)
    refine (h0.add h1).congr fun n ↦ ?_
    simp only [pow_one]; ring
  have hcongr : ∀ lam ∈ Ioi (0 : ℝ),
      lam * kappaMuShadowedPDF κ μ m avgSnr lam = ∑' n : ℕ, term n lam := by
    intro lam (hlam : 0 < lam)
    rw [kappaMuShadowedPDF_of_pos hlam, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [term]
    have hpow : lam ^ (μ + 1 + (n : ℝ) - 1) = lam * lam ^ (μ - 1 + (n : ℝ)) := by
      rw [show μ + 1 + (n : ℝ) - 1 = 1 + (μ - 1 + (n : ℝ)) by ring, Real.rpow_add hlam,
        Real.rpow_one]
    rw [hpow]
    ring
  have hint_tsum : IntegrableOn (fun lam ↦ ∑' n : ℕ, term n lam) (Ioi 0) := by
    refine ⟨(Measurable.tsum hterm_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · have hlin_le : ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (∑' n : ℕ, term n lam) ≤
          ∫⁻ lam in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (term n lam) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
        by_cases hs : Summable fun n : ℕ ↦ term n lam
        · rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterm_nn n lam hlam) hs]
        · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]; exact bot_le
      refine hlin_le.trans_lt ?_
      rw [lintegral_tsum fun n ↦ (hterm_meas n).ennreal_ofReal.aemeasurable]
      have hterm_lin : ∀ n : ℕ,
          ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (term n lam) =
            ENNReal.ofReal (∫ lam in Ioi (0 : ℝ), term n lam) := fun n ↦
        (ofReal_integral_eq_lintegral_ofReal (hF_int n) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
          exact hterm_nn n lam hlam)).symm
      simp_rw [hterm_lin]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ setIntegral_nonneg measurableSet_Ioi (hterm_nn n)) hsum_int]
      exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      exact tsum_nonneg fun n ↦ hterm_nn n lam hlam
  exact IntegrableOn.congr_fun hint_tsum (fun lam hlam ↦ (hcongr lam hlam).symm) measurableSet_Ioi

private lemma esmcDualHop_integral_eq {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (k : ℕ) :
    IntegrableOn (fun lam : ℝ ↦ Real.logb 2 (1 + lam) *
        dualHopPartitionSeries μ_1 μ_2 k κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam) (Ioi 0) ∧
      (∫ lam in Ioi (0 : ℝ), Real.logb 2 (1 + lam) *
          dualHopPartitionSeries μ_1 μ_2 k κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam =
        ∑' g : multinomialPartitionSet μ_1 μ_2 k,
          let w := multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1
          let rate := kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 + kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
            multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
              (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1
          let b1 := ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_2 + e_4),
            esmcSingleTerm
              (w * receiverBranch1Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_2 e_4 e_10)
              (μ_1 + multinomialPowerSum g.1 + s_2 + e_10 - 1) rate
          let b2 := ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_1 + s_3),
            esmcSingleTerm
              (w * receiverBranch2Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_3 e_5 e_11)
              (μ_2 + multinomialPowerSum g.1 + e_5 + e_11 - 1) rate
          b1 + b2) := by
  let X := multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmeas_logb : Measurable fun lam : ℝ ↦ Real.logb 2 (1 + lam) := by
    simp_rw [Real.logb]
    exact (Real.measurable_log.comp (measurable_const.add measurable_id)).div_const _
  have hlogb_nn : ∀ lam : ℝ, 0 < lam → 0 ≤ Real.logb 2 (1 + lam) := fun lam hlam ↦
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlogb_le : ∀ lam : ℝ, 0 < lam → Real.logb 2 (1 + lam) ≤ lam / Real.log 2 := by
    intro lam hlam
    rw [Real.logb]
    exact div_le_div_of_nonneg_right
      ((Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)) hlog2.le
  have hi1 := (integrableOn_mul_kappaMuShadowedPDF hκ_1 (Nat.cast_pos.2 hμ_1) hm_1
    hsnr_1).const_mul (Real.log 2)⁻¹
  have hi2 := (integrableOn_mul_kappaMuShadowedPDF hκ_2 (Nat.cast_pos.2 hμ_2) hm_2
    hsnr_2).const_mul (Real.log 2)⁻¹
  have htsum1 := integrableOn_tsum_of_fin_sum_le
    (F := fun (x : X) (lam : ℝ) ↦ Real.logb 2 (1 + lam) *
      dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam)
    measurableSet_Ioi
    (fun x : X ↦ hmeas_logb.mul
      (measurable_dualHopBranch1Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2))
    (fun x lam (hlam : 0 < lam) ↦ mul_nonneg (hlogb_nn lam hlam)
      (dualHopBranch1Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam.le k x.1
        x.2.1 x.2.2))
    hi1
    (fun u lam (hlam : 0 < lam) ↦ by
      rw [← Finset.mul_sum]
      calc Real.logb 2 (1 + lam) * ∑ x ∈ u, dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1
            κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam
        _ ≤ (lam / Real.log 2) * kappaMuShadowedPDF κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam :=
          mul_le_mul (hlogb_le lam hlam)
            (branch1_fin_sum_le hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam k u)
            (Finset.sum_nonneg fun x _ ↦ dualHopBranch1Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2
              hm_2 hsnr_2 hlam.le k x.1 x.2.1 x.2.2) (by positivity)
        _ = (Real.log 2)⁻¹ * (lam * kappaMuShadowedPDF κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam) := by ring)
  have htsum2 := integrableOn_tsum_of_fin_sum_le
    (F := fun (x : X) (lam : ℝ) ↦ Real.logb 2 (1 + lam) *
      dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam)
    measurableSet_Ioi
    (fun x : X ↦ hmeas_logb.mul
      (measurable_dualHopBranch2Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2))
    (fun x lam (hlam : 0 < lam) ↦ mul_nonneg (hlogb_nn lam hlam)
      (dualHopBranch2Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam.le k x.1
        x.2.1 x.2.2))
    hi2
    (fun u lam (hlam : 0 < lam) ↦ by
      rw [← Finset.mul_sum]
      calc Real.logb 2 (1 + lam) * ∑ x ∈ u, dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1
            κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam
        _ ≤ (lam / Real.log 2) * kappaMuShadowedPDF κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam :=
          mul_le_mul (hlogb_le lam hlam)
            (branch2_fin_sum_le hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam k u)
            (Finset.sum_nonneg fun x _ ↦ dualHopBranch2Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2
              hm_2 hsnr_2 hlam.le k x.1 x.2.1 x.2.2) (by positivity)
        _ = (Real.log 2)⁻¹ * (lam * kappaMuShadowedPDF κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) := by ring)
  have hcongr : ∀ lam ∈ Ioi (0 : ℝ),
      Real.logb 2 (1 + lam) *
          dualHopPartitionSeries μ_1 μ_2 k κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam =
        (∑' x : X, Real.logb 2 (1 + lam) *
            dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam) +
          (∑' x : X, Real.logb 2 (1 + lam) *
            dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2
              k x.1 x.2.1 x.2.2 lam) := by
    intro lam _
    rw [dualHopPartitionSeries_apply, mul_add, tsum_mul_left, tsum_mul_left]
  refine ⟨IntegrableOn.congr_fun (htsum1.2.2.1.add htsum2.2.2.1)
    (fun lam hlam ↦ (hcongr lam hlam).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add htsum1.2.2.1 htsum2.2.2.1, htsum1.2.2.2.2, htsum2.2.2.2.2]
  have hr1 : 0 < kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 :=
    kappaMuRate_pos (Nat.cast_pos.2 hμ_1) hsnr_1 hκ_1
  have hr2 : 0 < kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 :=
    kappaMuRate_pos (Nat.cast_pos.2 hμ_2) hsnr_2 hκ_2
  have hrate_pos : ∀ g : multinomialPartitionSet μ_1 μ_2 k,
      0 < kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 + kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
        multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
          (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 := fun g ↦ by
    have : 0 ≤ multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
        (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 := by
      rw [multinomialRateSum_apply]
      exact Finsupp.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have hs1_g : Summable fun g : multinomialPartitionSet μ_1 μ_2 k ↦
      ∑' p : ℕ × ℕ, ∫ lam in Ioi (0 : ℝ), Real.logb 2 (1 + lam) *
        dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g p.1 p.2 lam :=
    (htsum1.2.2.2.1.comp_injective
      (i := fun q : Σ _ : multinomialPartitionSet μ_1 μ_2 k, ℕ × ℕ ↦ (q.1, q.2))
      (fun a b h ↦ by cases a; cases b; cases h; rfl)).sigma
  have hs2_g : Summable fun g : multinomialPartitionSet μ_1 μ_2 k ↦
      ∑' p : ℕ × ℕ, ∫ lam in Ioi (0 : ℝ), Real.logb 2 (1 + lam) *
        dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g p.1 p.2 lam :=
    (htsum2.2.2.2.1.comp_injective
      (i := fun q : Σ _ : multinomialPartitionSet μ_1 μ_2 k, ℕ × ℕ ↦ (q.1, q.2))
      (fun a b h ↦ by cases a; cases b; cases h; rfl)).sigma
  rw [htsum1.2.2.2.1.tsum_prod, htsum2.2.2.2.1.tsum_prod, ← hs1_g.tsum_add hs2_g]
  refine tsum_congr fun g ↦ ?_
  have hg1 := htsum1.2.2.2.1.comp_injective (i := fun p : ℕ × ℕ ↦ (g, p))
    (fun a b h ↦ by simpa using congrArg Prod.snd h)
  have hg2 := htsum2.2.2.2.1.comp_injective (i := fun p : ℕ × ℕ ↦ (g, p))
    (fun a b h ↦ by simpa using congrArg Prod.snd h)
  dsimp only [Function.comp_def] at hg1 hg2
  rw [hg1.tsum_prod, hg2.tsum_prod]
  dsimp only
  congr 1
  · refine tsum_congr fun s_2 ↦ tsum_congr fun e_4 ↦ ?_
    simp_rw [dualHopBranch1Term_apply]
    have hcongr_b1 : ∀ lam ∈ Ioi (0 : ℝ),
        Real.logb 2 (1 + lam) * (∑ e_10 ∈ Finset.range (μ_2 + e_4),
            multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
              receiverBranch1Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_2 e_4 e_10 *
              lam ^ (μ_1 + multinomialPowerSum g.1 + s_2 + e_10 - 1) *
              Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 +
                kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
                multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
                  (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam))) =
          ∑ e_10 ∈ Finset.range (μ_2 + e_4),
            (multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
              receiverBranch1Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_2 e_4 e_10) *
              (Real.logb 2 (1 + lam) *
                lam ^ (μ_1 + multinomialPowerSum g.1 + s_2 + e_10 - 1) *
                Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 +
                  kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
                  multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
                    (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam))) := by
      intro lam _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_10 _ ↦ ?_
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_b1,
      integral_finsetSum _ fun e_10 _ ↦
        (Real.integrableOn_logb_two_one_add_mul_pow_exp_neg _ (hrate_pos g)).const_mul _]
    refine Finset.sum_congr rfl fun e_10 _ ↦ ?_
    rw [integral_const_mul, esmcSingleTerm_eq_integral _ _ (hrate_pos g)]
  · refine tsum_congr fun s_3 ↦ tsum_congr fun e_5 ↦ ?_
    simp_rw [dualHopBranch2Term_apply]
    have hcongr_b2 : ∀ lam ∈ Ioi (0 : ℝ),
        Real.logb 2 (1 + lam) * (∑ e_11 ∈ Finset.range (μ_1 + s_3),
            multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
              receiverBranch2Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_3 e_5 e_11 *
              lam ^ (μ_2 + multinomialPowerSum g.1 + e_5 + e_11 - 1) *
              Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 +
                kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
                multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
                  (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam))) =
          ∑ e_11 ∈ Finset.range (μ_1 + s_3),
            (multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
              receiverBranch2Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_3 e_5 e_11) *
              (Real.logb 2 (1 + lam) *
                lam ^ (μ_2 + multinomialPowerSum g.1 + e_5 + e_11 - 1) *
                Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 +
                  kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
                  multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
                    (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam))) := by
      intro lam _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_11 _ ↦ ?_
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_b2,
      integral_finsetSum _ fun e_11 _ ↦
        (Real.integrableOn_logb_two_one_add_mul_pow_exp_neg _ (hrate_pos g)).const_mul _]
    refine Finset.sum_congr rfl fun e_11 _ ↦ ?_
    rw [integral_const_mul, esmcSingleTerm_eq_integral _ _ (hrate_pos g)]

/-- Closed-form series evaluation of the ergodic secrecy multicast capacity (Eqs. (47), (48),
valid for all `P, Q, W : ℕ`, generalizing `1 ≤ P, Q, W`). -/
theorem esmcSeriesIntegral_eq_esmcClosedForm {P Q W G_Q G_W μ_a μ_b μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ}
    (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W) (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac) :
    esmcSeriesIntegral P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac =
      esmcClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac := by
  have hμ_btot : 1 ≤ G_Q * μ_b := Nat.mul_pos hGQ hμ_b
  have hμ_ctot : 1 ≤ G_W * μ_c := Nat.mul_pos hGW hμ_c
  have hm_btot : 0 < (G_Q : ℝ) * m_b := mul_pos (Nat.cast_pos.2 hGQ) hm_b
  have hm_ctot : 0 < (G_W : ℝ) * m_c := mul_pos (Nat.cast_pos.2 hGW) hm_c
  have hmain_congr : ∀ lam_b ∈ Ioi (0 : ℝ),
      Real.logb 2 (1 + lam_b) *
          minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b =
        ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
          ((P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9) *
            (Real.logb 2 (1 + lam_b) *
              dualHopPartitionSeries μ_a (G_Q * μ_b) e_9 κ_a m_a avgSnr_sa
                κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam_b) := by
    intro lam_b (hlam_b : 0 < lam_b)
    rw [minReceiverPDFSeries_eq_sum hGQ hμ_a hμ_b hκ_a hκ_b hm_a hm_b hsnr_sa hsnr_ab hlam_b,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_8 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_9 _ ↦ ?_
    ring
  have heve_congr : ∀ lam_c ∈ Ioi (0 : ℝ),
      Real.logb 2 (1 + lam_c) *
          maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c =
        ∑ e_14 ∈ Finset.range (P * W),
          ((P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14) *
            (Real.logb 2 (1 + lam_c) *
              dualHopPartitionSeries μ_a (G_W * μ_c) e_14 κ_a m_a avgSnr_sa
                κ_c ((G_W : ℝ) * m_c) avgSnr_ac lam_c) := by
    intro lam_c (hlam_c : 0 < lam_c)
    rw [maxEavesdropperPDFSeries_eq_sum hGW hμ_a hμ_c hκ_a hκ_c hm_a hm_c hsnr_sa hsnr_ac hlam_c,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_14 _ ↦ ?_
    ring
  have hmain_int : ∀ e_9 : ℕ, IntegrableOn (fun lam_b : ℝ ↦
      Real.logb 2 (1 + lam_b) *
        dualHopPartitionSeries μ_a (G_Q * μ_b) e_9 κ_a m_a avgSnr_sa
          κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam_b) (Ioi 0) := fun e_9 ↦
    (esmcDualHop_integral_eq hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b hm_btot hsnr_ab e_9).1
  have heve_int : ∀ e_14 : ℕ, IntegrableOn (fun lam_c : ℝ ↦
      Real.logb 2 (1 + lam_c) *
        dualHopPartitionSeries μ_a (G_W * μ_c) e_14 κ_a m_a avgSnr_sa
          κ_c ((G_W : ℝ) * m_c) avgSnr_ac lam_c) (Ioi 0) := fun e_14 ↦
    (esmcDualHop_integral_eq hμ_a hκ_a hm_a hsnr_sa hμ_ctot hκ_c hm_ctot hsnr_ac e_14).1
  rw [esmcSeriesIntegral_apply, esmcClosedForm_apply, esmcClosedFormSigned_def,
    setIntegral_congr_fun measurableSet_Ioi hmain_congr,
    setIntegral_congr_fun measurableSet_Ioi heve_congr,
    integral_finsetSum _ fun e_8 _ ↦ integrable_finsetSum _ fun e_9 _ ↦
      (hmain_int e_9).const_mul _,
    integral_finsetSum _ fun e_14 _ ↦ (heve_int e_14).const_mul _]
  congr 1
  · refine Finset.sum_congr rfl fun e_8 _ ↦ ?_
    rw [integral_finsetSum _ fun e_9 _ ↦ (hmain_int e_9).const_mul _]
    refine Finset.sum_congr rfl fun e_9 _ ↦ ?_
    rw [integral_const_mul,
      (esmcDualHop_integral_eq hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b hm_btot hsnr_ab e_9).2,
      ← tsum_mul_left]
    refine tsum_congr fun g ↦ ?_
    dsimp only
    rw [mul_add, ← tsum_mul_left, ← tsum_mul_left]
    congr 1
    · refine tsum_congr fun s_2 ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e_4 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_10 _ ↦ ?_
      rw [← esmcSingleTerm_mul]
      congr 1; ring
    · refine tsum_congr fun s_3 ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e_5 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_11 _ ↦ ?_
      rw [← esmcSingleTerm_mul]
      congr 1; ring
  · refine Finset.sum_congr rfl fun e_14 _ ↦ ?_
    rw [integral_const_mul,
      (esmcDualHop_integral_eq hμ_a hκ_a hm_a hsnr_sa hμ_ctot hκ_c hm_ctot hsnr_ac e_14).2,
      ← tsum_mul_left]
    refine tsum_congr fun h ↦ ?_
    dsimp only
    rw [mul_add, ← tsum_mul_left, ← tsum_mul_left, one_mul]
    congr 1
    · refine tsum_congr fun s_4 ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e_6 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_15 _ ↦ ?_
      rw [← esmcSingleTerm_mul]
      congr 1; ring
    · refine tsum_congr fun s_5 ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e_7 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_16 _ ↦ ?_
      rw [← esmcSingleTerm_mul]
      congr 1; ring

/-- End-to-end closed-form series evaluation of the ESMC order-statistic integral `esmcIntegral`
(Eqs. (47), (48)). -/
theorem esmcIntegral_eq_esmcClosedForm {P Q W G_Q G_W μ_a μ_b μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W)
    (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac) :
    esmcIntegral P Q W G_Q G_W κ_a (μ_a : ℝ) m_a avgSnr_sa κ_b (μ_b : ℝ) m_b avgSnr_ab
        κ_c (μ_c : ℝ) m_c avgSnr_ac =
      esmcClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac := by
  rw [esmcIntegral_eq_esmcSeriesIntegral hP hQ hW hGQ hGW hμ_a hμ_b hμ_c hκ_a hκ_b hκ_c
    hm_a hm_b hm_c hsnr_sa hsnr_ab hsnr_ac,
    esmcSeriesIntegral_eq_esmcClosedForm hGQ hGW hμ_a hμ_b hμ_c hκ_a hκ_b hκ_c
      hm_a hm_b hm_c hsnr_sa hsnr_ab hsnr_ac]

/-! ### Source Discrepancy Counterexamples (Eq. (44), Line 588 and Eq. (48), Line 703) -/

private lemma unit_kappaMuSeriesCoeff (n : ℕ) :
    kappaMuSeriesCoeff 0 1 1 1 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [kappaMuSeriesCoeff_apply, kappaMuAlpha1_apply, kappaMuAlpha3_apply]
  | succ n =>
    simp [kappaMuSeriesCoeff_apply, kappaMuAlpha3_apply]

private lemma unit_multinomialPartition_unique (g : multinomialPartitionSet 1 1 0) :
    g = ⟨0, mem_multinomialPartitionSet_iff.2 rfl⟩ := by
  ext idx
  have hg : g.1.sum (fun _ v ↦ v) = 0 := mem_multinomialPartitionSet_iff.1 g.2
  rw [Finsupp.sum, Finset.sum_eq_zero_iff] at hg
  by_cases hmem : idx ∈ g.1.support
  · exact hg idx hmem
  · exact Finsupp.notMem_support_iff.1 hmem

private lemma unit_multinomialTupleWeight_zero (μ_1 μ_2 : ℕ)
    (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ) :
    multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 0 = 1 := by
  rw [multinomialTupleWeight_apply, Finsupp.multinomial_eq, Finsupp.support_zero,
    Nat.multinomial_empty, Finsupp.prod_zero_index, Nat.cast_one, mul_one]

private lemma unit_receiverBranch1Coeff (s e r : ℕ) :
    receiverBranch1Coeff 1 1 0 1 1 0 1 1 s e r =
      if s = 0 ∧ e = 0 then (r.factorial : ℝ)⁻¹ else 0 := by
  rw [receiverBranch1Coeff_apply, Nat.cast_one, unit_kappaMuSeriesCoeff s,
    unit_kappaMuSeriesCoeff e]
  rcases eq_or_ne s 0 with rfl | hs <;> rcases eq_or_ne e 0 with rfl | he <;>
    simp_all [kappaMuRate_apply]

private lemma unit_receiverBranch2Coeff (s e r : ℕ) :
    receiverBranch2Coeff 1 1 0 1 1 0 1 1 s e r =
      if s = 0 ∧ e = 0 then (r.factorial : ℝ)⁻¹ else 0 := by
  rw [receiverBranch2Coeff_apply, Nat.cast_one, unit_kappaMuSeriesCoeff s,
    unit_kappaMuSeriesCoeff e]
  rcases eq_or_ne s 0 with rfl | hs <;> rcases eq_or_ne e 0 with rfl | he <;>
    simp_all [kappaMuRate_apply]

private lemma tsum_nat_eq_zero_eval {f : ℕ → ℝ} (hf : ∀ n : ℕ, n ≠ 0 → f n = 0) :
    (∑' n : ℕ, f n) = f 0 :=
  tsum_eq_single 0 fun n hn ↦ hf n hn

/-- Concrete unit-parameter counterexample showing that the raw printed SOPM formula
`sopmClosedFormRaw` (Eq. (44), line 588 of `main.tex`, which writes `-` instead of `+`
before the second inner series inside `1 - [...]`) disagrees with `sopmSeriesIntegral`
(`sopmClosedFormRaw ... = 1` whereas `sopmSeriesIntegral ... = 1 / 2`). -/
theorem sopmClosedFormRaw_ne_sopmSeriesIntegral_counterexample :
    sopmClosedFormRaw 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 0 ≠
      sopmSeriesIntegral 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 0 := by
  have heq_series :
      sopmSeriesIntegral 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 0 =
        sopmClosedForm 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 0 :=
    sopmSeriesIntegral_eq_sopmClosedForm le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one le_rfl
  let g0 : multinomialPartitionSet 1 1 0 := ⟨0, mem_multinomialPartitionSet_iff.2 rfl⟩
  have htsum_g : ∀ f : multinomialPartitionSet 1 1 0 → ℝ, (∑' g, f g) = f g0 := fun f ↦
    tsum_eq_single g0 fun g hg ↦ absurd (unit_multinomialPartition_unique g) hg
  have hterm0 : sopmTermPair 1 1 0 0 2 2 0 = 1 / 8 := by
    rw [sopmTermPair_apply]
    norm_num
  have hinner1 : ∀ (c : ℝ) (J_3 : ℕ),
      (∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (1 + e_6),
          sopmTermPair c (1 * if s_4 = 0 ∧ e_6 = 0 then (e_15.factorial : ℝ)⁻¹ else 0)
            J_3 (1 + s_4 + e_15 - 1) (1 + 1) (1 + 1) 0) +
        (∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (1 + s_5),
          sopmTermPair c (1 * if s_5 = 0 ∧ e_7 = 0 then (e_16.factorial : ℝ)⁻¹ else 0)
            J_3 (1 + e_7 + e_16 - 1) (1 + 1) (1 + 1) 0) =
        sopmTermPair c 1 J_3 0 2 2 0 + sopmTermPair c 1 J_3 0 2 2 0 := by
    intro c J_3
    congr 1
    · rw [tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
        tsum_nat_eq_zero_eval (fun e he ↦ by simp [he])]
      simp [show (1 + 1 : ℝ) = 2 by norm_num]
    · rw [tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
        tsum_nat_eq_zero_eval (fun e he ↦ by simp [he])]
      simp [show (1 + 1 : ℝ) = 2 by norm_num]
  have hclosed : sopmClosedForm 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 0 = 1 / 2 := by
    rw [sopmClosedForm_apply, sopmClosedFormSigned_def]
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, add_zero, mul_one,
      multicastBinomCoeff_apply, eavesdropperBinomCoeff_apply, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, kappaMuRate_apply, div_one]
    rw [htsum_g, htsum_g]
    simp only [g0, unit_multinomialTupleWeight_zero, multinomialRateSum_apply,
      Finsupp.sum_zero_index, multinomialPowerSum_apply, mul_one, add_zero,
      unit_receiverBranch1Coeff, unit_receiverBranch2Coeff]
    simp_rw [hinner1]
    rw [tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
      tsum_nat_eq_zero_eval (fun e he ↦ by simp [he]),
      tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
      tsum_nat_eq_zero_eval (fun e he ↦ by simp [he])]
    simp only [add_zero, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, Nat.sub_self]
    norm_num [hterm0]
  have hraw : sopmClosedFormRaw 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 0 = 1 := by
    rw [sopmClosedFormRaw_apply, sopmClosedFormSigned_def]
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, add_zero, mul_one,
      multicastBinomCoeff_apply, eavesdropperBinomCoeff_apply, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, kappaMuRate_apply, div_one]
    rw [htsum_g, htsum_g]
    simp only [g0, unit_multinomialTupleWeight_zero, multinomialRateSum_apply,
      Finsupp.sum_zero_index, multinomialPowerSum_apply, mul_one, add_zero,
      unit_receiverBranch1Coeff, unit_receiverBranch2Coeff]
    simp_rw [hinner1]
    rw [tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
      tsum_nat_eq_zero_eval (fun e he ↦ by simp [he]),
      tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
      tsum_nat_eq_zero_eval (fun e he ↦ by simp [he])]
    simp only [add_zero, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, Nat.sub_self]
    norm_num [hterm0]
  rw [heq_series, hclosed, hraw]
  norm_num

/-- Concrete unit-parameter counterexample showing that the raw printed ESMC formula
`esmcClosedFormRaw` (Eq. (48), line 703 of `main.tex`, which writes `-` instead of `+`
before the second inner series inside `-\sum [\cdots]`) disagrees with `esmcSeriesIntegral`
(`esmcClosedFormRaw ... = Real.exp 2 * Real.expIntegralE1 2 / Real.log 2 > 0` whereas
`esmcSeriesIntegral ... = 0`). -/
theorem esmcClosedFormRaw_ne_esmcSeriesIntegral_counterexample :
    esmcClosedFormRaw 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 ≠
      esmcSeriesIntegral 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 := by
  have heq_series :
      esmcSeriesIntegral 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 =
        esmcClosedForm 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 :=
    esmcSeriesIntegral_eq_esmcClosedForm le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  let g0 : multinomialPartitionSet 1 1 0 := ⟨0, mem_multinomialPartitionSet_iff.2 rfl⟩
  have htsum_g : ∀ f : multinomialPartitionSet 1 1 0 → ℝ, (∑' g, f g) = f g0 := fun f ↦
    tsum_eq_single g0 fun g hg ↦ absurd (unit_multinomialPartition_unique g) hg
  have heterm0 : esmcSingleTerm 1 0 2 = Real.exp 2 * Real.expIntegralE1 2 / (2 * Real.log 2) := by
    rw [esmcSingleTerm_apply]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, pow_one, one_mul, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.sum_empty, add_zero, pow_zero, Real.exp_neg]
    have hexp : (Real.exp 2)⁻¹ ≠ 0 := inv_ne_zero (Real.exp_pos 2).ne'
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hneg : (-1 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) = -1 := by norm_num
    rw [hneg]
    field_simp [hexp, hlog]
  have hclosed : esmcClosedForm 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 = 0 := by
    rw [esmcClosedForm_apply, esmcClosedFormSigned_def]
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, add_zero, mul_one,
      multicastBinomCoeff_apply, eavesdropperBinomCoeff_apply, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, kappaMuRate_apply, div_one]
    rw [htsum_g, htsum_g]
    simp only [g0, unit_multinomialTupleWeight_zero, multinomialRateSum_apply,
      Finsupp.sum_zero_index, multinomialPowerSum_apply, mul_one, add_zero,
      unit_receiverBranch1Coeff, unit_receiverBranch2Coeff]
    rw [tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
      tsum_nat_eq_zero_eval (fun e he ↦ by simp [he]),
      tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
      tsum_nat_eq_zero_eval (fun e he ↦ by simp [he])]
    simp only [add_zero, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, mul_one, and_self, ↓reduceIte, Nat.sub_self, show (1 + 1 : ℝ) = 2 by norm_num]
    rw [heterm0]
    ring
  have hraw :
      esmcClosedFormRaw 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 =
        Real.exp 2 * Real.expIntegralE1 2 / Real.log 2 := by
    rw [esmcClosedFormRaw_apply, esmcClosedFormSigned_def]
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, add_zero, mul_one,
      multicastBinomCoeff_apply, eavesdropperBinomCoeff_apply, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, kappaMuRate_apply, div_one]
    rw [htsum_g, htsum_g]
    simp only [g0, unit_multinomialTupleWeight_zero, multinomialRateSum_apply,
      Finsupp.sum_zero_index, multinomialPowerSum_apply, mul_one, add_zero,
      unit_receiverBranch1Coeff, unit_receiverBranch2Coeff]
    rw [tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
      tsum_nat_eq_zero_eval (fun e he ↦ by simp [he]),
      tsum_nat_eq_zero_eval (fun s hs ↦ by simp [hs]),
      tsum_nat_eq_zero_eval (fun e he ↦ by simp [he])]
    simp only [add_zero, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, mul_one, and_self, ↓reduceIte, Nat.sub_self, show (1 + 1 : ℝ) = 2 by norm_num]
    rw [heterm0]
    ring
  rw [heq_series, hclosed, hraw]
  have hpos : 0 < Real.exp 2 * Real.expIntegralE1 2 / Real.log 2 :=
    div_pos (mul_pos (Real.exp_pos 2) (Real.expIntegralE1_pos (by norm_num)))
      (Real.log_pos (by norm_num))
  exact hpos.ne'

/-- Integral-level counterexample witness: the raw printed SOPM formula `sopmClosedFormRaw`
(Eq. (44), line 588 of `main.tex`) disagrees with the true order-statistic integral
`sopmIntegral` at symmetric unit Rayleigh parameters. -/
theorem sopmClosedFormRaw_ne_sopmIntegral_counterexample :
    sopmClosedFormRaw 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 0 ≠
      sopmIntegral 1 1 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 0 := by
  have heq :
      sopmIntegral 1 1 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 0 =
        sopmSeriesIntegral 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 0 := by
    simpa only [Nat.cast_one] using
      sopmIntegral_eq_sopmSeriesIntegral (P := 1) (Q := 1) (W := 1) (G_Q := 1) (G_W := 1)
        (μ_a := 1) (μ_b := 1) (μ_c := 1) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
        le_rfl le_rfl le_rfl le_rfl zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        zero_lt_one 0
  rw [heq]
  exact sopmClosedFormRaw_ne_sopmSeriesIntegral_counterexample

/-- Integral-level counterexample witness: the raw printed ESMC formula `esmcClosedFormRaw`
(Eq. (48), line 703 of `main.tex`) disagrees with the true order-statistic integral
`esmcIntegral` at symmetric unit Rayleigh parameters. -/
theorem esmcClosedFormRaw_ne_esmcIntegral_counterexample :
    esmcClosedFormRaw 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 ≠
      esmcIntegral 1 1 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 := by
  have heq :
      esmcIntegral 1 1 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 =
        esmcSeriesIntegral 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 1 1 := by
    simpa only [Nat.cast_one] using
      esmcIntegral_eq_esmcSeriesIntegral (P := 1) (Q := 1) (W := 1) (G_Q := 1) (G_W := 1)
        (μ_a := 1) (μ_b := 1) (μ_c := 1) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
        le_rfl le_rfl le_rfl le_rfl zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        zero_lt_one
  rw [heq]
  exact esmcClosedFormRaw_ne_esmcSeriesIntegral_counterexample

/-- Non-degenerate multi-node joint witness (`P = Q = W = G_Q = G_W = 2`,
`μ_a = μ_b = μ_c = 2`, heterogeneous positive `(κ, m, avgSnr)`, `ξ_s = 1`) jointly satisfying all
hypotheses of order-statistic normalization, probability bounds, and closed-form SOPM, PNSMC, and
ESMC evaluations. -/
theorem multiNode_nondegenerate_witness :
    (∫ lam in Ioi (0 : ℝ),
        minReceiverPDFOrderStat 2 2 2 (1 / 2) 2 3 2 (1 / 3) 2 4 5 lam = 1) ∧
      (∫ lam in Ioi (0 : ℝ),
        maxEavesdropperPDFOrderStat 2 2 2 (1 / 2) 2 3 2 (1 / 4) 2 2 1 lam = 1) ∧
      (0 ≤ sopmIntegral 2 2 2 2 2 (1 / 2) 2 3 2 (1 / 3) 2 4 5 (1 / 4) 2 2 1 1 ∧
        sopmIntegral 2 2 2 2 2 (1 / 2) 2 3 2 (1 / 3) 2 4 5 (1 / 4) 2 2 1 1 ≤ 1) ∧
      (0 ≤ pnsmcIntegral 2 2 2 2 2 (1 / 2) 2 3 2 (1 / 3) 2 4 5 (1 / 4) 2 2 1 ∧
        pnsmcIntegral 2 2 2 2 2 (1 / 2) 2 3 2 (1 / 3) 2 4 5 (1 / 4) 2 2 1 ≤ 1) ∧
      sopmIntegral 2 2 2 2 2 (1 / 2) 2 3 2 (1 / 3) 2 4 5 (1 / 4) 2 2 1 1 =
        sopmClosedForm 2 2 2 2 2 2 2 2 (1 / 2) 3 2 (1 / 3) 4 5 (1 / 4) 2 1 1 ∧
      pnsmcIntegral 2 2 2 2 2 (1 / 2) 2 3 2 (1 / 3) 2 4 5 (1 / 4) 2 2 1 =
        pnsmcClosedForm 2 2 2 2 2 2 2 2 (1 / 2) 3 2 (1 / 3) 4 5 (1 / 4) 2 1 ∧
      esmcIntegral 2 2 2 2 2 (1 / 2) 2 3 2 (1 / 3) 2 4 5 (1 / 4) 2 2 1 =
        esmcClosedForm 2 2 2 2 2 2 2 2 (1 / 2) 3 2 (1 / 3) 4 5 (1 / 4) 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact integral_Ioi_minReceiverPDFOrderStat_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact integral_Ioi_maxEavesdropperPDFOrderStat_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact sopmIntegral_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
  · exact pnsmcIntegral_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · simpa only [Nat.cast_ofNat] using
      sopmIntegral_eq_sopmClosedForm (P := 2) (Q := 2) (W := 2) (G_Q := 2) (G_W := 2)
        (μ_a := 2) (μ_b := 2) (μ_c := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  · simpa only [Nat.cast_ofNat] using
      pnsmcIntegral_eq_pnsmcClosedForm (P := 2) (Q := 2) (W := 2) (G_Q := 2) (G_W := 2)
        (μ_a := 2) (μ_b := 2) (μ_c := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
  · simpa only [Nat.cast_ofNat] using
      esmcIntegral_eq_esmcClosedForm (P := 2) (Q := 2) (W := 2) (G_Q := 2) (G_W := 2)
        (μ_a := 2) (μ_b := 2) (μ_c := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)

end Papers.arxiv_2106_08810

end
