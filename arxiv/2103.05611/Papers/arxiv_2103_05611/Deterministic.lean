module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2103_05611.DeterministicRegular

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Optimal Deterministic Pricing Mechanisms: Monotone Hazard Rate Case ($\alpha = 1$)

This module formalizes the monotone hazard rate ($\alpha = 1$) deterministic pricing solution
from Section 4 (`thm:deterministic_perf_close`) and Appendix D (`thm:deterministic_perf_pb` for
$\alpha = 1$ and its closed-form optimization) of Amine Allouah, Achraf Bahamou, and Omar Besbes,
*Optimal Pricing with a Single Point* (`arXiv:2103.05611v2`), building on
`Papers.arxiv_2103_05611.DeterministicRegular`.

## Main definitions

* `Papers.arxiv_2103_05611.muOneQ`, `Papers.arxiv_2103_05611.muQ`,
  `Papers.arxiv_2103_05611.muQInv`, `Papers.arxiv_2103_05611.betaQ`,
  `Papers.arxiv_2103_05611.rhoQ`: MHR reserve transforms $\mu_{1,q}(p)$, $\mu_q(p) =
  1/\mu_{1,q}(p)$, $\mu_q^{-1}(x)$, $\beta_q(x)$, and intermediate-regime ratio $\rho(q)$.
* `Papers.arxiv_2103_05611.mhrRatio1`, `Papers.arxiv_2103_05611.mhrRatio2`: MHR left- and
  right-regime deterministic worst-case ratios $R_1(p), R_2(p)$.
* `Papers.arxiv_2103_05611.qHat`: unique root $\hat{q} \in (0, 1)$ of
  $W(1 / (-\log q)) W(e / q) = 1$, satisfying $0.52 < \hat{q} < 0.53$.
* `Papers.arxiv_2103_05611.optDetPriceMhr`, `Papers.arxiv_2103_05611.optDetRatioMhr`: optimal
  deterministic posted price $p^*_d(w, q)$ and maximin ratio for MHR distributions ($\alpha = 1$).

## Main results

* `Papers.arxiv_2103_05611.detRatioPb_one_eq`,
  `Papers.arxiv_2103_05611.maximinRatio_detMechSet_mhr_eq_sSup`: MHR inner infimum reduction
  (`thm:deterministic_perf_pb`, $\alpha = 1$).
* `Papers.arxiv_2103_05611.existsUnique_lambertW_prod_eq_one`,
  `Papers.arxiv_2103_05611.qHat_bounds`: existence, uniqueness, and numerical enclosure
  $\hat{q} \in (0.52, 0.53)$ of the threshold conversion rate.
* `Papers.arxiv_2103_05611.maximinRatio_detMechSet_mhr`,
  `Papers.arxiv_2103_05611.worstCaseRatio_optDetPriceMhr`: closed-form maximin ratio and
  attainment for MHR distributions (`thm:deterministic_perf_close`, $\alpha = 1$).

## Formalization notes

* In `v1` (commented-out block at `Main_MS_paper_R1.tex:2930-2932`), the $\alpha = 1$ branch
  printed the formula for $\mu_{1,q}(p) = 1/\mu_q(p)$ under the symbol $\mu_q(p)$;
  `arXiv:2103.05611v2` (`Main_MS_paper_R1.tex:2907-2920, 3366-3375`) uses $\mu_{\alpha,q}(p)$ and
  $1/\mu_{1,q}(p)$, matching `muOneQ` and `muQ` here.
* `existsUnique_lambertW_prod_eq_one` quantifies over `Set.Ioo 0 1` rather than `[0, 1]`
  (`Main_MS_paper_R1.tex:1692, 2966`) to exclude the undefined endpoints $q \in \{0, 1\}$.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2103_05611

/-! ### MHR ($\alpha = 1$) inner infimum specialization (`thm:deterministic_perf_pb`) -/

/-- Lower-regime critical reserve $\mu_{1,q}(p) = \mu_{\alpha=1,q}(p)$
(`Main_MS_paper_R1.tex:2918, 3366`). -/
def muOneQ (q p : ℝ) : ℝ :=
  let η := -Real.log q
  1 - (Real.sqrt ((η * (1 - p)) ^ 2 + 4 * η * (1 - p)) - η * (1 - p)) / 2

theorem muOneQ_def (q p : ℝ) :
    muOneQ q p =
      let η := -Real.log q
      1 - (Real.sqrt ((η * (1 - p)) ^ 2 + 4 * η * (1 - p)) - η * (1 - p)) / 2 := by
  rfl

/-- Repaired MHR multiplier $\mu_q(p) = 1 / \mu_{1,q}(p) =
(2 + \eta(1 - p) + \sqrt{(\eta(1 - p))^2 + 4\eta(1 - p)}) / 2$
(`Main_MS_paper_R1.tex:3374--3378`). -/
def muQ (q p : ℝ) : ℝ :=
  let η := -Real.log q
  (2 + η * (1 - p) + Real.sqrt ((η * (1 - p)) ^ 2 + 4 * η * (1 - p))) / 2

theorem muQ_def (q p : ℝ) :
    muQ q p =
      let η := -Real.log q
      (2 + η * (1 - p) + Real.sqrt ((η * (1 - p)) ^ 2 + 4 * η * (1 - p))) / 2 := by
  rfl

/-- Inverse multiplier transform $\mu_q^{-1}(x) = 1 - (x + 1/x - 2) / (-\log q)$. -/
def muQInv (q x : ℝ) : ℝ :=
  1 - (x + x⁻¹ - 2) / (-Real.log q)

theorem muQInv_def (q x : ℝ) :
    muQInv q x = 1 - (x + x⁻¹ - 2) / (-Real.log q) := by
  rfl

/-- Left-regime worst-case ratio $R_1(p) = p (q / e) \mu_q(p) e^{\mu_q(p)}$ for MHR
distributions ($\alpha = 1$). -/
def mhrRatio1 (p q : ℝ) : ℝ :=
  p * (q / Real.exp 1) * muQ q p * Real.exp (muQ q p)

theorem mhrRatio1_def (p q : ℝ) :
    mhrRatio1 p q = p * (q / Real.exp 1) * muQ q p * Real.exp (muQ q p) := by
  rfl

/-- Right-regime worst-case ratio $R_2(p) = p e \log(q^{-1}) q^p$ for MHR distributions
($\alpha = 1$). -/
def mhrRatio2 (p q : ℝ) : ℝ :=
  p * Real.exp 1 * (-Real.log q) * q ^ p

theorem mhrRatio2_def (p q : ℝ) :
    mhrRatio2 p q = p * Real.exp 1 * (-Real.log q) * q ^ p := by
  rfl

private lemma rLower_one_one (q : ℝ) : rLower 1 1 q = 1 / (1 - Real.log q) := by
  rw [rLower_def, gammaAlphaInv_one_eq]; ring

private lemma muAlpha_one_eq (q p : ℝ) : muAlpha 1 q p = muOneQ q p := by
  rw [muAlpha_def, muOneQ_def, gammaAlphaInv_one_eq]
  simp

private lemma muOneQ_mul_muQ {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : p ≤ 1) :
    muOneQ q p * muQ q p = 1 := by
  rw [muOneQ_def, muQ_def]; dsimp only
  have hη : 0 ≤ -Real.log q := (neg_pos.2 (Real.log_neg hq0 hq1)).le
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hrad : 0 ≤ (-Real.log q * (1 - p)) ^ 2 + 4 * -Real.log q * (1 - p) := by
    nlinarith [mul_nonneg hη h1p]
  have hsq := Real.sq_sqrt hrad
  linear_combination -hsq / 4

private lemma muQ_sq_eq {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : p ≤ 1) :
    muQ q p ^ 2 - (2 + (-Real.log q) * (1 - p)) * muQ q p + 1 = 0 := by
  rw [muQ_def]; dsimp only
  have hη : 0 ≤ -Real.log q := (neg_pos.2 (Real.log_neg hq0 hq1)).le
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hrad : 0 ≤ (-Real.log q * (1 - p)) ^ 2 + 4 * -Real.log q * (1 - p) := by
    nlinarith [mul_nonneg hη h1p]
  have hsq := Real.sq_sqrt hrad
  linear_combination hsq / 4

private lemma one_le_muQ {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : p ≤ 1) :
    1 ≤ muQ q p := by
  rw [muQ_def]; dsimp only
  have hη : 0 ≤ -Real.log q := (neg_pos.2 (Real.log_neg hq0 hq1)).le
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp1
  linarith [mul_nonneg hη h1p,
    Real.sqrt_nonneg ((-Real.log q * (1 - p)) ^ 2 + 4 * -Real.log q * (1 - p))]

private lemma muQ_one (q : ℝ) : muQ q 1 = 1 := by
  simp [muQ_def]

private lemma muQInv_muQ {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : p ≤ 1) :
    muQInv q (muQ q p) = p := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  have hx0 : 0 < muQ q p := zero_lt_one.trans_le (one_le_muQ hq0 hq1 hp1)
  have hquad := muQ_sq_eq hq0 hq1 hp1
  rw [muQInv_def]
  field_simp [hη.ne', hlog_ne, hx0.ne']
  linear_combination hquad

private lemma muQ_rLower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    muQ q (1 / (1 - Real.log q)) = 1 - Real.log q := by
  set η : ℝ := -Real.log q
  have hη : 0 < η := neg_pos.2 (Real.log_neg hq0 hq1)
  have h1η : 0 < 1 + η := by linarith
  have h1p : 1 - 1 / (1 - Real.log q) = η / (1 + η) := by
    rw [show 1 - Real.log q = 1 + η by dsimp [η]; ring]; field_simp [h1η.ne']; ring
  rw [muQ_def]; dsimp only
  rw [show -Real.log q = η from rfl, h1p]
  have hrad : (η * (η / (1 + η))) ^ 2 + 4 * η * (η / (1 + η)) =
      (η * (η + 2) / (1 + η)) ^ 2 := by
    field_simp [h1η.ne']; ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp [h1η.ne']; dsimp [η]; ring

private lemma muOneQ_le_of_rLower_le {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hpl : 1 / (1 - Real.log q) ≤ p) (hp1 : p ≤ 1) :
    muOneQ q p ≤ p ∧ 1 / (1 - Real.log q) ≤ muOneQ q p ∧ 0 < muOneQ q p := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have h1η : 0 < 1 - Real.log q := by linarith
  have hμ1 : 0 < muOneQ q p := by
    have hprod := muOneQ_mul_muQ hq0 hq1 hp1
    have hge1 := one_le_muQ hq0 hq1 hp1
    nlinarith
  have hμ_ge1 : muQ q p ≤ 1 - Real.log q := by
    rw [muQ_def]; dsimp only
    set t : ℝ := -Real.log q * (1 - p)
    have h1p : 1 - p ≤ -Real.log q / (1 - Real.log q) := by
      rw [show -Real.log q / (1 - Real.log q) = 1 - 1 / (1 - Real.log q) by
        field_simp [h1η.ne']; ring]
      linarith
    have ht_ub : t ≤ (-Real.log q) ^ 2 / (1 - Real.log q) := by
      dsimp [t]; rw [sq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1p hη.le
    have hrad_nn : 0 ≤ -Real.log q * (-Real.log q + 2) / (1 - Real.log q) :=
      div_nonneg (mul_nonneg hη.le (by linarith)) h1η.le
    have ht4 : (-Real.log q * (1 - p)) ^ 2 + 4 * -Real.log q * (1 - p) = t ^ 2 + 4 * t := by
      dsimp [t]; ring
    have hrad_ub : Real.sqrt ((-Real.log q * (1 - p)) ^ 2 + 4 * -Real.log q * (1 - p)) ≤
        -Real.log q * (-Real.log q + 2) / (1 - Real.log q) := by
      have hsq : (-Real.log q * (-Real.log q + 2) / (1 - Real.log q)) ^ 2 =
          ((-Real.log q) ^ 2 / (1 - Real.log q)) ^ 2 +
            4 * ((-Real.log q) ^ 2 / (1 - Real.log q)) := by
        field_simp [h1η.ne']; ring
      rw [← Real.sqrt_sq hrad_nn, hsq, ht4]
      exact Real.sqrt_le_sqrt (by
        have ht0 : 0 ≤ t := mul_nonneg hη.le (sub_nonneg.2 hp1)
        nlinarith)
    have hsum : 2 + (-Real.log q) ^ 2 / (1 - Real.log q) +
        -Real.log q * (-Real.log q + 2) / (1 - Real.log q) = 2 * (1 - Real.log q) := by
      field_simp [h1η.ne']; ring
    linarith
  have hrl_le_μ1 : 1 / (1 - Real.log q) ≤ muOneQ q p := by
    rw [div_le_iff₀ h1η]
    nlinarith [muOneQ_mul_muQ hq0 hq1 hp1]
  have hμ1_le_p : muOneQ q p ≤ p := by
    have hprod := muOneQ_mul_muQ hq0 hq1 hp1
    have hp_eq : p = muQInv q (muQ q p) := (muQInv_muQ hq0 hq1 hp1).symm
    have hμq_pos : 0 < muQ q p := zero_lt_one.trans_le (one_le_muQ hq0 hq1 hp1)
    have hdiff : p * muQ q p - 1 =
        (muQ q p - 1) * (1 - Real.log q - muQ q p) / (-Real.log q) := by
      conv_lhs => arg 1; arg 1; rw [hp_eq, muQInv_def]
      field_simp [hη.ne', (Real.log_neg hq0 hq1).ne, hμq_pos.ne']; ring
    have hge1 := one_le_muQ hq0 hq1 hp1
    have hnum : 0 ≤ (muQ q p - 1) * (1 - Real.log q - muQ q p) :=
      mul_nonneg (sub_nonneg.2 hge1) (by linarith)
    have hpm : 1 ≤ p * muQ q p := by linarith [div_nonneg hnum hη.le]
    nlinarith
  exact ⟨hμ1_le_p, hrl_le_μ1, hμ1⟩

/-- Exact specialization of `detRatioPb` for MHR distributions ($\alpha = 1$) on
$[\frac{1}{1 - \log q}, 1]$ (`thm:deterministic_perf_pb`, MHR branch). -/
theorem detRatioPb_one_eq {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hpl : 1 / (1 - Real.log q) ≤ p) (hp1 : p ≤ 1) :
    detRatioPb 1 q p = min (mhrRatio1 p q) (min (mhrRatio2 p q) p) := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have h1η : 0 < 1 - Real.log q := by linarith
  have hp0 : 0 < p := (div_pos zero_lt_one h1η).trans_le hpl
  rw [detRatioPb_def, mul_min_of_nonneg _ _ hp0.le, mul_min_of_nonneg _ _ hp0.le, mul_one]
  have hR2 : p * (detPbRightConst 1 q * condSurvivalH 1 p 0 1 1 q) = mhrRatio2 p q := by
    rw [detPbRightConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1),
      condSurvivalH_zero_one_eq hq0 hp0.le, div_one, gammaAlphaInv_one_eq, gammaAlpha_one,
      mhrRatio2_def, Real.rpow_def_of_pos hq0,
      show -(-Real.log q * p) = Real.log q * p by ring]
    ring
  have hR1 : p * (if p < 1 then condSurvivalH 1 p (muAlpha 1 q p) 1 1 q / muAlpha 1 q p else q) =
      mhrRatio1 p q := by
    rw [muAlpha_one_eq]
    rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1), mhrRatio1_def, muQ_one]
      field_simp [(Real.exp_pos 1).ne']
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_lt1 h]
      obtain ⟨hμ1_p, _, hμ1_pos⟩ := muOneQ_le_of_rLower_le hq0 hq1 hpl hp1
      have hprod := muOneQ_mul_muQ hq0 hq1 hp1
      have hμq_gt : 1 ≤ muQ q p := one_le_muQ hq0 hq1 hp1
      have hμq_pos : 0 < muQ q p := by linarith
      rcases eq_or_lt_of_le hμ1_p with hμ1_eq | hμ1_lt
      · have hpl_eq : p = 1 / (1 - Real.log q) := by
          have hp_prod : p * muQ q p = 1 := by
            have h := hprod; rw [hμ1_eq] at h; exact h
          have hμq_eq : muQ q p = p⁻¹ := eq_inv_of_mul_eq_one_right hp_prod
          have hquad := muQ_sq_eq hq0 hq1 hp1
          rw [hμq_eq] at hquad
          field_simp [hp0.ne'] at hquad
          exact eq_div_of_mul_eq h1η.ne' (by nlinarith [show 0 < 1 - p from sub_pos.2 hp_lt1])
        subst hpl_eq
        rw [hμ1_eq, condSurvivalH_self, mul_one_div_cancel hp0.ne', mhrRatio1_def,
          muQ_rLower hq0 hq1, Real.exp_sub, Real.exp_log hq0]
        field_simp [hq0.ne', h1η.ne', (Real.exp_pos 1).ne']
      · rw [condSurvivalH_of_gt hμ1_lt hq0, one_mul, div_one, gammaAlphaInv_one_eq,
          gammaAlpha_one, mhrRatio1_def]
        have h1μ1_pos : 0 < 1 - muOneQ q p := sub_pos.2 (hμ1_lt.trans hp_lt1)
        have hexp_eq : -(-Real.log q * ((p - muOneQ q p) / (1 - muOneQ q p))) =
            Real.log q + (muQ q p - 1) := by
          have hquad := muQ_sq_eq hq0 hq1 hp1
          have hμ1_eq : muOneQ q p = (muQ q p)⁻¹ := eq_inv_of_mul_eq_one_left hprod
          have hμq_ne : muQ q p - 1 ≠ 0 := by
            intro h0
            have h1 : muQ q p = 1 := sub_eq_zero.1 h0
            have h2 : muOneQ q p = 1 := by rw [hμ1_eq, h1, inv_one]
            linarith
          have hμq_sub : muQ q p - 1 = -Real.log q * (1 - p) / (1 - muOneQ q p) := by
            rw [hμ1_eq]
            field_simp [hμq_pos.ne', hμq_ne]
            linear_combination hquad
          field_simp [h1μ1_pos.ne'] at hμq_sub ⊢
          linarith
        rw [hexp_eq, Real.exp_add, Real.exp_log hq0, Real.exp_sub,
          show muOneQ q p = (muQ q p)⁻¹ from eq_inv_of_mul_eq_one_left hprod]
        field_simp [(Real.exp_pos 1).ne', hμq_pos.ne']
  rw [hR1, hR2]

/-- Closed-form worst-case ratio of a deterministic price $p \in [1/(1 - \log q), 1]$ against MHR
distributions ($\alpha = 1$) (`thm:deterministic_perf_pb`). -/
theorem worstCaseRatio_dirac_reducedDistSet_mhr_eq_min {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hpl : 1 / (1 - Real.log q) ≤ p) (hp1 : p ≤ 1) :
    worstCaseRatio (Measure.dirac p) (reducedDistSet 1 1 q) =
      min (mhrRatio1 p q) (min (mhrRatio2 p q) p) := by
  have h1η : 0 < 1 - Real.log q := by linarith [Real.log_neg hq0 hq1]
  rw [worstCaseRatio_dirac_reducedDistSet_eq_detRatioPb zero_le_one le_rfl hq0 hq1
    ((div_pos zero_lt_one h1η).le.trans hpl) hp1, detRatioPb_one_eq hq0 hq1 hpl hp1]

/-- Deterministic maximin ratio reduction for MHR distributions ($\alpha = 1$)
(`thm:deterministic_perf_pb`). -/
theorem maximinRatio_detMechSet_mhr_eq_sSup {w q : ℝ} (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    maximinRatio detMechSet (alphaRegularDistSet 1 w {q}) =
      sSup ((fun p ↦ min (mhrRatio1 p q) (min (mhrRatio2 p q) p)) ''
        Set.Icc (1 / (1 - Real.log q)) 1) := by
  rw [maximinRatio_detMechSet_eq_sSup_detRatioPb_Icc zero_le_one le_rfl hw hq0 hq1, rLower_one_one]
  congr 1; exact Set.image_congr fun p hp ↦ detRatioPb_one_eq hq0 hq1 hp.1 hp.2

/-! ### Normalized critical price $\beta_q$, $\rho(q)$, regime monotonicity, and crossings -/

/-- Normalized critical price formula $\beta_q(x) = 1 - (W(x) + 1/W(x) - 2) / (-\log q)$ from
`thm:deterministic_perf_close`. -/
def betaQ (q x : ℝ) : ℝ :=
  1 - (Real.lambertW x + (Real.lambertW x)⁻¹ - 2) / (-Real.log q)

theorem betaQ_def (q x : ℝ) :
    betaQ q x = 1 - (Real.lambertW x + (Real.lambertW x)⁻¹ - 2) / (-Real.log q) := by
  rfl

/-- Intermediate-regime MHR competitive ratio $\rho(q)$ from `thm:deterministic_perf_close`. -/
def rhoQ (q : ℝ) : ℝ :=
  betaQ q (1 / (-Real.log q)) * (q / Real.exp 1) *
    Real.exp (Real.lambertW (1 / (-Real.log q)))⁻¹ / Real.lambertW (1 / (-Real.log q))

theorem rhoQ_def (q : ℝ) :
    rhoQ q = betaQ q (1 / (-Real.log q)) * (q / Real.exp 1) *
      Real.exp (Real.lambertW (1 / (-Real.log q)))⁻¹ / Real.lambertW (1 / (-Real.log q)) := by
  rfl

private lemma betaQ_eq_muQInv (q x : ℝ) : betaQ q x = muQInv q (Real.lambertW x) := rfl

private lemma muQInv_inv (q x : ℝ) : muQInv q x⁻¹ = muQInv q x := by
  simp only [muQInv_def, inv_inv, add_comm]

private lemma muQ_muQInv {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    muQ q (muQInv q x) = x := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [muQ_def]; dsimp only; rw [muQInv_def]
  have ht : -Real.log q * (1 - (1 - (x + x⁻¹ - 2) / (-Real.log q))) = x + x⁻¹ - 2 := by
    field_simp [hη.ne', (Real.log_neg hq0 hq1).ne]; ring
  rw [mul_assoc 4 (-Real.log q), ht]
  have hrad : (x + x⁻¹ - 2) ^ 2 + 4 * (x + x⁻¹ - 2) = (x - x⁻¹) ^ 2 := by
    field_simp [hx0.ne']; ring
  have hdiff : 0 ≤ x - x⁻¹ := by rw [sub_nonneg]; exact (inv_le_one_of_one_le₀ hx).trans hx
  rw [hrad, Real.sqrt_sq hdiff]
  ring

private lemma muQInv_strictAntiOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (muQInv q) (Set.Ici 1) := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  intro x hx y hy hxy; dsimp only [muQInv]
  have hx1 : 1 ≤ x := Set.mem_Ici.1 hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hy0 : 0 < y := zero_lt_one.trans_le (Set.mem_Ici.1 hy)
  have hlt : x + x⁻¹ - 2 < y + y⁻¹ - 2 := by
    have hsub : (y + y⁻¹ - 2) - (x + x⁻¹ - 2) = (y - x) * (x * y - 1) / (x * y) := by
      field_simp [hx0.ne', hy0.ne']; ring
    have hxy1 : 0 < x * y - 1 := sub_pos.2 (by nlinarith [hx1, hxy])
    linarith [div_pos (mul_pos (sub_pos.2 hxy) hxy1) (mul_pos hx0 hy0)]
  exact sub_lt_sub_left (div_lt_div_of_pos_right hlt hη) 1

private lemma muQ_strictAntiOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (muQ q) (Set.Iic 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  by_contra! hle
  have h1 := one_le_muQ hq0 hq1 hp₁
  have h2 := one_le_muQ hq0 hq1 hp₂
  rcases eq_or_lt_of_le hle with heq | hgt
  · have := muQInv_muQ hq0 hq1 hp₁
    rw [heq, muQInv_muQ hq0 hq1 hp₂] at this
    exact hlt.ne this.symm
  · have := (muQInv_strictAntiOn hq0 hq1) h1 h2 hgt
    rw [muQInv_muQ hq0 hq1 hp₁, muQInv_muQ hq0 hq1 hp₂] at this
    exact hlt.not_ge this.le

private lemma muQ_mem_Icc {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : p ∈ Set.Icc (1 / (1 - Real.log q)) 1) :
    muQ q p ∈ Set.Icc 1 (1 - Real.log q) := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have h1 : 1 / (1 - Real.log q) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  refine ⟨one_le_muQ hq0 hq1 hp.2, ?_⟩
  calc
    muQ q p ≤ muQ q (1 / (1 - Real.log q)) :=
      (muQ_strictAntiOn hq0 hq1).antitoneOn h1 hp.2 hp.1
    _ = 1 - Real.log q := muQ_rLower hq0 hq1

private lemma muQInv_mem_Icc {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ Set.Icc 1 (1 - Real.log q)) :
    muQInv q x ∈ Set.Icc (1 / (1 - Real.log q)) 1 := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have h1 : 1 ≤ 1 - Real.log q := by linarith
  have h1p : 1 / (1 - Real.log q) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
  have ha := (muQInv_strictAntiOn hq0 hq1).antitoneOn
  have hlo : muQInv q (1 - Real.log q) = 1 / (1 - Real.log q) := by
    conv_lhs => rw [← muQ_rLower hq0 hq1]
    exact muQInv_muQ hq0 hq1 h1p
  have hhi : muQInv q 1 = 1 := by rw [muQInv_def]; norm_num
  exact ⟨hlo ▸ ha hx.1 h1 hx.2, hhi ▸ ha le_rfl hx.1 hx.1⟩

private def mhrRatio1Tilde (q x : ℝ) : ℝ :=
  -(q / (Real.exp 1 * (-Real.log q))) * (x ^ 2 - (2 - Real.log q) * x + 1) * Real.exp x

private lemma mhrRatio1_eq_tilde {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : p ≤ 1) :
    mhrRatio1 p q = mhrRatio1Tilde q (muQ q p) := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hx0 : 0 < muQ q p := zero_lt_one.trans_le (one_le_muQ hq0 hq1 hp1)
  have hp_eq : p = 1 - (muQ q p + (muQ q p)⁻¹ - 2) / (-Real.log q) := by
    rw [← muQInv_def, muQInv_muQ hq0 hq1 hp1]
  have hpx : p * muQ q p = -(muQ q p ^ 2 - (2 - Real.log q) * muQ q p + 1) / (-Real.log q) := by
    conv_lhs => arg 1; rw [hp_eq]
    field_simp [hη.ne', (Real.log_neg hq0 hq1).ne, hx0.ne']
    ring
  rw [mhrRatio1_def, mhrRatio1Tilde,
    show p * (q / Real.exp 1) * muQ q p * Real.exp (muQ q p) =
      (p * muQ q p) * (q / Real.exp 1) * Real.exp (muQ q p) by ring, hpx]
  ring

private lemma mhrRatio1Tilde_monoOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    MonotoneOn (mhrRatio1Tilde q) (Set.Icc 1 (1 - Real.log q)) := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  let c : ℝ := -(q / (Real.exp 1 * (-Real.log q)))
  have hc : c ≤ 0 := neg_nonpos.2 (div_nonneg hq0.le (mul_pos (Real.exp_pos 1) hη).le)
  have hderiv : ∀ x : ℝ, HasDerivAt (mhrRatio1Tilde q)
      (c * (x + 1) * (x - (1 - Real.log q)) * Real.exp x) x := by
    intro x
    have hpoly : HasDerivAt (fun t : ℝ ↦ c * (t ^ 2 - (2 - Real.log q) * t + 1))
        (c * (2 * x - (2 - Real.log q))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - (2 - Real.log q) * t + 1)
          (2 * x - (2 - Real.log q)) x := by
        simpa using ((hasDerivAt_pow 2 x).sub
          ((hasDerivAt_id x).const_mul (2 - Real.log q))).add_const 1
      simpa using h1.const_mul c
    refine (hpoly.mul (Real.hasDerivAt_exp x)).congr_deriv ?_
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hderiv x).deriv]
  have h1 : 0 ≤ c * (x - (1 - Real.log q)) :=
    mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.2 hx.2.le)
  have h2 : 0 ≤ (x + 1) * Real.exp x :=
    mul_nonneg (by linarith [hx.1]) (Real.exp_pos x).le
  linarith [mul_nonneg h1 h2]

/-- Antitonicity of $p \mapsto R_1(p, q)$ on $[1/(1 - \log q), 1]$
(`Main_MS_paper_R1.tex:3383--3387`). -/
theorem mhrRatio1_antitoneOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    AntitoneOn (fun p ↦ mhrRatio1 p q) (Set.Icc (1 / (1 - Real.log q)) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂; dsimp only
  rw [mhrRatio1_eq_tilde hq0 hq1 hp₁.2, mhrRatio1_eq_tilde hq0 hq1 hp₂.2]
  exact (mhrRatio1Tilde_monoOn hq0 hq1) (muQ_mem_Icc hq0 hq1 hp₂) (muQ_mem_Icc hq0 hq1 hp₁)
    ((muQ_strictAntiOn hq0 hq1).antitoneOn hp₁.2 hp₂.2 hp₁₂)

/-- Crossing of $R_1(p, q)$ with $p$: $R_1(p, q) \le p \iff \beta_q(e / q) \le p$
(`Main_MS_paper_R1.tex:3425--3431`). -/
theorem mhrRatio1_le_self_iff {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : p ∈ Set.Icc (1 / (1 - Real.log q)) 1) :
    mhrRatio1 p q ≤ p ↔ betaQ q (Real.exp 1 / q) ≤ p := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hp0 : 0 < p := (div_pos zero_lt_one (by linarith)).trans_le hp.1
  have hμq_ge : 1 ≤ muQ q p := one_le_muQ hq0 hq1 hp.2
  have heq_pos : 0 < Real.exp 1 / q := div_pos (Real.exp_pos 1) hq0
  have hW_ge : 1 ≤ Real.lambertW (Real.exp 1 / q) := by
    rw [Real.le_lambertW_iff (by linarith [Real.exp_pos (-1), heq_pos])
      (by norm_num : (-1 : ℝ) ≤ 1), one_mul, le_div_iff₀ hq0]
    exact mul_le_of_le_one_right (Real.exp_pos 1).le hq1.le
  rw [mhrRatio1_def, show p * (q / Real.exp 1) * muQ q p * Real.exp (muQ q p) ≤ p ↔
      muQ q p * Real.exp (muQ q p) ≤ Real.exp 1 / q by
    constructor <;> intro h
    · have h1 : (q / Real.exp 1) * (muQ q p * Real.exp (muQ q p)) ≤ 1 := by nlinarith [hp0]
      rwa [div_mul_eq_mul_div, div_le_one (Real.exp_pos 1), mul_comm, ← le_div_iff₀ hq0] at h1
    · have h1 : (q / Real.exp 1) * (muQ q p * Real.exp (muQ q p)) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (Real.exp_pos 1), mul_comm, ← le_div_iff₀ hq0]; exact h
      calc
        p * (q / Real.exp 1) * muQ q p * Real.exp (muQ q p)
          = p * ((q / Real.exp 1) * (muQ q p * Real.exp (muQ q p))) := by ring
        _ ≤ p * 1 := mul_le_mul_of_nonneg_left h1 hp0.le
        _ = p := mul_one p]
  rw [← Real.le_lambertW_iff (by linarith [Real.exp_pos (-1), heq_pos])
    (by linarith : (-1 : ℝ) ≤ muQ q p), betaQ_eq_muQInv]
  constructor
  · intro hW
    calc
      muQInv q (Real.lambertW (Real.exp 1 / q)) ≤ muQInv q (muQ q p) :=
        (muQInv_strictAntiOn hq0 hq1).antitoneOn hμq_ge hW_ge hW
      _ = p := muQInv_muQ hq0 hq1 hp.2
  · intro hbp
    by_contra! hlt
    have := (muQInv_strictAntiOn hq0 hq1) hW_ge hμq_ge hlt
    rw [muQInv_muQ hq0 hq1 hp.2] at this
    exact this.not_ge hbp

private lemma mhrRatio1_eq_mhrRatio2_mul {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : p ≤ 1) :
    mhrRatio1 p q =
      (p * Real.exp 1 * q ^ p) * (muQ q p * Real.exp (-(1 / muQ q p))) := by
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hμq_pos : 0 < muQ q p := zero_lt_one.trans_le (one_le_muQ hq0 hq1 hp1)
  have hinv_sum : muQ q p - 2 - (-Real.log q) * (1 - p) = -(1 / muQ q p) := by
    have h := muQInv_muQ hq0 hq1 hp1
    rw [muQInv_def] at h
    field_simp [hη.ne', (Real.log_neg hq0 hq1).ne, hμq_pos.ne'] at h ⊢
    linarith
  rw [mhrRatio1_def, Real.rpow_def_of_pos hq0]
  have hexp : Real.log q + (-1 : ℝ) + muQ q p =
      1 + Real.log q * p + (muQ q p - 2 - -Real.log q * (1 - p)) := by ring
  calc
    p * (q / Real.exp 1) * muQ q p * Real.exp (muQ q p)
      = p * muQ q p * (Real.exp (Real.log q) * Real.exp (-1) * Real.exp (muQ q p)) := by
        rw [Real.exp_log hq0, Real.exp_neg, div_eq_mul_inv]; ring
    _ = p * muQ q p * Real.exp (Real.log q + (-1 : ℝ) + muQ q p) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ = p * muQ q p * Real.exp (1 + Real.log q * p +
          (muQ q p - 2 - -Real.log q * (1 - p))) := by rw [hexp]
    _ = (p * Real.exp 1 * Real.exp (Real.log q * p)) * (muQ q p * Real.exp (-(1 / muQ q p))) := by
        rw [Real.exp_add, Real.exp_add, hinv_sum]; ring

private lemma lambertW_inv_neg_log_le_one {q : ℝ} (hq0 : 0 < q)
    (hqe : q ≤ Real.exp (-Real.exp (-1))) :
    Real.lambertW (1 / (-Real.log q)) ≤ 1 := by
  have hq1 : q < 1 := hqe.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos (-1))))
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hη_ge : Real.exp (-1) ≤ -Real.log q := by
    have := Real.log_le_log hq0 hqe; rw [Real.log_exp] at this; linarith
  have h1η_pos : 0 < 1 / (-Real.log q) := div_pos zero_lt_one hη
  rw [Real.lambertW_le_iff (by linarith [Real.exp_pos (-1), h1η_pos]) (by norm_num : (-1 : ℝ) ≤ 1),
    one_mul, div_le_iff₀ hη]
  calc
    (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by
      rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos 1).ne']
    _ ≤ Real.exp 1 * (-Real.log q) := mul_le_mul_of_nonneg_left hη_ge (Real.exp_pos 1).le

/-- Comparison $R_1(p, q) \le R_2(p, q)$ on $[1/(1 - \log q), 1]$ for $q \le e^{-e^{-1}}$
(`Main_MS_paper_R1.tex:3420--3424`). -/
theorem mhrRatio1_le_mhrRatio2_iff {p q : ℝ} (hq0 : 0 < q) (hqe : q ≤ Real.exp (-Real.exp (-1)))
    (hp : p ∈ Set.Icc (1 / (1 - Real.log q)) 1) :
    mhrRatio1 p q ≤ mhrRatio2 p q ↔ betaQ q (1 / (-Real.log q)) ≤ p := by
  have hq1 : q < 1 := hqe.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos (-1))))
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have h1η_pos : 0 < 1 / (-Real.log q) := div_pos zero_lt_one hη
  have hW_pos : 0 < Real.lambertW (1 / (-Real.log q)) := Real.lambertW_pos h1η_pos
  have hW_le : Real.lambertW (1 / (-Real.log q)) ≤ 1 := lambertW_inv_neg_log_le_one hq0 hqe
  have h1W_ge : 1 ≤ (Real.lambertW (1 / (-Real.log q)))⁻¹ := (one_le_inv₀ hW_pos).2 hW_le
  have hp0 : 0 < p := (div_pos zero_lt_one (by linarith)).trans_le hp.1
  have hμq_ge : 1 ≤ muQ q p := one_le_muQ hq0 hq1 hp.2
  have hμq_pos : 0 < muQ q p := zero_lt_one.trans_le hμq_ge
  have hfac_pos : 0 < p * Real.exp 1 * q ^ p :=
    mul_pos (mul_pos hp0 (Real.exp_pos 1)) (Real.rpow_pos_of_pos hq0 p)
  rw [mhrRatio1_eq_mhrRatio2_mul hq0 hq1 hp.2,
    show mhrRatio2 p q = (p * Real.exp 1 * q ^ p) * (-Real.log q) by rw [mhrRatio2_def]; ring,
    mul_le_mul_iff_right₀ hfac_pos]
  have hexp_pos : 0 < Real.exp (1 / muQ q p) := Real.exp_pos _
  have hstep : muQ q p * Real.exp (-(1 / muQ q p)) ≤ -Real.log q ↔
      1 / (-Real.log q) ≤ (muQ q p)⁻¹ * Real.exp (muQ q p)⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos, div_le_iff₀ hη,
      one_div, show ((muQ q p)⁻¹ * Real.exp (muQ q p)⁻¹) * (-Real.log q) =
        (-Real.log q * Real.exp (muQ q p)⁻¹) / muQ q p by ring, le_div_iff₀ hμq_pos, one_mul]
  rw [hstep, ← Real.lambertW_le_iff (by linarith [Real.exp_pos (-1), h1η_pos])
    (by linarith [inv_pos.2 hμq_pos] : (-1 : ℝ) ≤ (muQ q p)⁻¹),
    le_inv_comm₀ hW_pos hμq_pos, betaQ_eq_muQInv, ← muQInv_inv]
  constructor
  · intro hle
    calc
      muQInv q (Real.lambertW (1 / -Real.log q))⁻¹ ≤ muQInv q (muQ q p) :=
        (muQInv_strictAntiOn hq0 hq1).antitoneOn hμq_ge h1W_ge hle
      _ = p := muQInv_muQ hq0 hq1 hp.2
  · intro hbp
    by_contra! hlt
    have := (muQInv_strictAntiOn hq0 hq1) h1W_ge hμq_ge hlt
    rw [muQInv_muQ hq0 hq1 hp.2] at this
    exact this.not_ge hbp

/-- For $q \ge e^{-e^{-1}}$, $R_2(p, q) \le R_1(p, q)$ everywhere on $[1/(1 - \log q), 1]$
(`Main_MS_paper_R1.tex:3102--3109`). -/
theorem mhrRatio2_le_mhrRatio1_of_ge {p q : ℝ} (hqe : Real.exp (-Real.exp (-1)) ≤ q)
    (hq1 : q < 1) (hp : p ∈ Set.Icc (1 / (1 - Real.log q)) 1) :
    mhrRatio2 p q ≤ mhrRatio1 p q := by
  have hq0 : 0 < q := (Real.exp_pos _).trans_le hqe
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hη_le : -Real.log q ≤ Real.exp (-1) := by
    have := Real.log_le_log (Real.exp_pos _) hqe; rw [Real.log_exp] at this; linarith
  have hμq_ge : 1 ≤ muQ q p := one_le_muQ hq0 hq1 hp.2
  have hp0 : 0 < p := (div_pos zero_lt_one (by linarith)).trans_le hp.1
  have hfac_pos : 0 < p * Real.exp 1 * q ^ p :=
    mul_pos (mul_pos hp0 (Real.exp_pos 1)) (Real.rpow_pos_of_pos hq0 p)
  rw [mhrRatio1_eq_mhrRatio2_mul hq0 hq1 hp.2,
    show mhrRatio2 p q = (p * Real.exp 1 * q ^ p) * (-Real.log q) by rw [mhrRatio2_def]; ring,
    mul_le_mul_iff_right₀ hfac_pos]
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-(1 / muQ q p)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_one_of_le₀ hμq_ge (by linarith)
  calc
    -Real.log q ≤ Real.exp (-1) := hη_le
    _ = 1 * Real.exp (-1) := (one_mul _).symm
    _ ≤ muQ q p * Real.exp (-(1 / muQ q p)) :=
      mul_le_mul hμq_ge hexp_ge (Real.exp_pos _).le (by linarith)

/-- Monotonicity of $p \mapsto R_2(p, q)$ on $[0, 1]$ for $q \ge e^{-1}$
(`Main_MS_paper_R1.tex:3106--3109`). -/
theorem mhrRatio2_monotoneOn_of_ge {q : ℝ} (hqe : Real.exp (-1) ≤ q) (hq1 : q < 1) :
    MonotoneOn (fun p ↦ mhrRatio2 p q) (Set.Icc 0 1) := by
  have hq0 : 0 < q := (Real.exp_pos (-1)).trans_le hqe
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hη_le : -Real.log q ≤ 1 := by
    have := Real.log_le_log (Real.exp_pos (-1)) hqe; rw [Real.log_exp] at this; linarith
  let c : ℝ := Real.exp 1 * (-Real.log q)
  have hc : 0 ≤ c := mul_nonneg (Real.exp_pos 1).le hη.le
  have hmeq : (fun p ↦ mhrRatio2 p q) = fun p ↦ c * (p * Real.exp (Real.log q * p)) := by
    ext p; rw [mhrRatio2_def, Real.rpow_def_of_pos hq0]; dsimp [c]; ring
  rw [hmeq]
  have hd : ∀ p : ℝ, HasDerivAt (fun t : ℝ ↦ c * (t * Real.exp (Real.log q * t)))
      (c * (1 - (-Real.log q) * p) * Real.exp (Real.log q * p)) p := by
    intro p
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log q * t))
        (Real.log q * Real.exp (Real.log q * p)) p := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (Real.log q * p)).comp p ((hasDerivAt_id p).const_mul (Real.log q))
    refine (((hasDerivAt_id p).mul hexp).const_mul c).congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun p _ ↦ (hd p).continuousAt.continuousWithinAt)
    (fun p _ ↦ (hd p).differentiableAt.differentiableWithinAt) fun p hp ↦ ?_
  rw [interior_Icc] at hp; rw [(hd p).deriv]
  have h1 : 0 ≤ 1 - (-Real.log q) * p := by nlinarith [hp.1, hp.2]
  exact mul_nonneg (mul_nonneg hc h1) (Real.exp_pos _).le

/-! ### Existence, uniqueness, and bounds for $\hat{q}$ (`thm:deterministic_perf_close`) -/

private def lambertAuxF (u : ℝ) : ℝ :=
  u * Real.log u + u + Real.exp (-u) - 1

private lemma lambertAuxF_convexOn : ConvexOn ℝ (Set.Ici (0 : ℝ)) lambertAuxF := by
  have hexp : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u ↦ Real.exp (-u)) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
    simpa [smul_eq_mul, neg_add, mul_neg, add_comm] using this
  have h1 := ((Real.convexOn_mul_log.add (convexOn_id (convex_Ici 0))).add hexp).add
    (convexOn_const (-1 : ℝ) (convex_Ici 0))
  convert h1 using 1
  ext u; simp [lambertAuxF, sub_eq_add_neg, add_assoc]

private lemma hasDerivAt_lambertAuxF {u : ℝ} (hu : 0 < u) :
    HasDerivAt lambertAuxF (Real.log u + 2 - Real.exp (-u)) u := by
  have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log u + 1) u := by
    refine ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).congr_deriv ?_
    simp only [id_eq, one_mul, mul_inv_cancel₀ hu.ne']
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
  refine (((hmul.add (hasDerivAt_id u)).add hexp).sub_const 1).congr_deriv ?_
  ring

private lemma exp_neg_half_lt : Real.exp (-(1 / 2 : ℝ)) < 5 / 8 := by
  have h85 : (8 / 5 : ℝ) < Real.exp (1 / 2) := by
    have hsq : (8 / 5 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_gt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith : (5 / 8 : ℝ)⁻¹ < Real.exp (1 / 2))

private lemma lambertAuxF_half_neg : lambertAuxF (1 / 2) < 0 := by
  rw [lambertAuxF, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
  linarith [exp_neg_half_lt, Real.log_two_gt_d9]

private lemma lambertAuxF_neg_of_Ioc_half {u : ℝ} (hu0 : 0 < u) (hu12 : u ≤ 1 / 2) :
    lambertAuxF u < 0 := by
  have hconv := lambertAuxF_convexOn.2 (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 2 * u) (by ring)
  have h0 : lambertAuxF 0 = 0 := by simp [lambertAuxF]
  have harg : (1 - 2 * u) • (0 : ℝ) + (2 * u) • (1 / 2 : ℝ) = u := by
    simp only [smul_eq_mul]; ring
  rw [harg, h0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hconv
  exact hconv.trans_lt (mul_neg_of_pos_of_neg (by linarith) lambertAuxF_half_neg)

private lemma lambertAuxF_strictMonoOn_half : StrictMonoOn lambertAuxF (Set.Ici (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun u hu ↦
      (hasDerivAt_lambertAuxF (by linarith [Set.mem_Ici.1 hu])).continuousAt.continuousWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hu
  have hu0 : 0 < u := by linarith
  rw [(hasDerivAt_lambertAuxF hu0).deriv]
  have hlog : -Real.log 2 < Real.log u := by
    rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact Real.log_lt_log (by norm_num) hu
  have hexp : Real.exp (-u) < 5 / 8 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans exp_neg_half_lt
  linarith [Real.log_two_lt_d9]

private lemma existsUnique_lambertAuxF_zero :
    ∃! u : ℝ, 0 < u ∧ lambertAuxF u = 0 := by
  have hcont : ContinuousOn lambertAuxF (Set.Icc (1 / 2) 1) := fun u hu ↦
    (hasDerivAt_lambertAuxF (by linarith [hu.1])).continuousAt.continuousWithinAt
  have h1_pos : 0 < lambertAuxF 1 := by
    simp [lambertAuxF, Real.exp_pos (-1)]
  have hiv := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont
  obtain ⟨u₀, hu₀, hFu₀⟩ := hiv ⟨lambertAuxF_half_neg.le, h1_pos.le⟩
  refine ⟨u₀, ⟨by linarith [hu₀.1], hFu₀⟩, fun u ⟨hu_pos, hFu⟩ ↦ ?_⟩
  rcases le_or_gt u (1 / 2) with hu12 | h12u
  · exact absurd hFu (lambertAuxF_neg_of_Ioc_half hu_pos hu12).ne
  · exact lambertAuxF_strictMonoOn_half.injOn h12u.le hu₀.1 (hFu.trans hFu₀.symm)

private lemma lambertW_prod_iff_lambertAuxF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let u := Real.lambertW (1 / (-Real.log q))
    0 < u ∧
      (Real.lambertW (1 / (-Real.log q)) * Real.lambertW (Real.exp 1 / q) ≤ 1 ↔
        lambertAuxF u ≤ 0) ∧
      (1 ≤ Real.lambertW (1 / (-Real.log q)) * Real.lambertW (Real.exp 1 / q) ↔
        0 ≤ lambertAuxF u) := by
  intro u
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have h1η : 0 < 1 / (-Real.log q) := div_pos zero_lt_one hη
  have hu : 0 < u := Real.lambertW_pos h1η
  have hu_exp : u * Real.exp u = 1 / (-Real.log q) :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1), h1η])
  have hη_eq : -Real.log q = Real.exp (-u) / u := by
    have h1 : -Real.log q * (u * Real.exp u) = 1 := by rw [hu_exp, mul_one_div_cancel hη.ne']
    rw [Real.exp_neg]; field_simp [hu.ne', (Real.exp_pos u).ne']; linear_combination h1
  have hlog_eq : Real.log (Real.exp 1 / q) = 1 + Real.exp (-u) / u := by
    rw [Real.log_div (Real.exp_pos 1).ne' hq0.ne', Real.log_exp, ← hη_eq]; ring
  have heq_pos : 0 < Real.exp 1 / q := div_pos (Real.exp_pos 1) hq0
  have hmul_eq : u * (-Real.log u + u⁻¹) = -u * Real.log u + 1 := by
    field_simp [hu.ne']
  have hmul_eq2 : u * (1 + Real.exp (-u) / u) = u + Real.exp (-u) := by
    field_simp [hu.ne']
  have hle : Real.lambertW (1 / (-Real.log q)) * Real.lambertW (Real.exp 1 / q) ≤ 1 ↔
      lambertAuxF u ≤ 0 := by
    change u * Real.lambertW (Real.exp 1 / q) ≤ 1 ↔ lambertAuxF u ≤ 0
    rw [← le_div_iff₀' hu, Real.lambertW_le_iff (by linarith [Real.exp_pos (-1), heq_pos])
      (by linarith [div_pos zero_lt_one hu] : (-1 : ℝ) ≤ 1 / u),
      ← Real.log_le_log_iff heq_pos (mul_pos (div_pos zero_lt_one hu) (Real.exp_pos _)),
      hlog_eq, Real.log_mul (div_pos zero_lt_one hu).ne' (Real.exp_pos _).ne',
      one_div, Real.log_inv, Real.log_exp, lambertAuxF, ← mul_le_mul_iff_right₀ hu,
      hmul_eq, hmul_eq2]
    constructor <;> intro h <;> linarith
  have hge : 1 ≤ Real.lambertW (1 / (-Real.log q)) * Real.lambertW (Real.exp 1 / q) ↔
      0 ≤ lambertAuxF u := by
    change 1 ≤ u * Real.lambertW (Real.exp 1 / q) ↔ 0 ≤ lambertAuxF u
    rw [← div_le_iff₀' hu, Real.le_lambertW_iff (by linarith [Real.exp_pos (-1), heq_pos])
      (by linarith [div_pos zero_lt_one hu] : (-1 : ℝ) ≤ 1 / u),
      ← Real.log_le_log_iff (mul_pos (div_pos zero_lt_one hu) (Real.exp_pos _)) heq_pos,
      hlog_eq, Real.log_mul (div_pos zero_lt_one hu).ne' (Real.exp_pos _).ne',
      one_div, Real.log_inv, Real.log_exp, lambertAuxF, ← mul_le_mul_iff_right₀ hu,
      hmul_eq, hmul_eq2]
    constructor <;> intro h <;> linarith
  exact ⟨hu, hle, hge⟩

/-- Unique existence in `(0, 1)` of the MHR threshold conversion rate $\hat{q}$ solving
$W(1 / (-\log q)) W(e / q) = 1$ (`thm:deterministic_perf_close`; the endpoints `0, 1` are excluded
where `1 / (-log q)` and `e / q` are undefined). -/
theorem existsUnique_lambertW_prod_eq_one :
    ∃! q : ℝ, q ∈ Set.Ioo 0 1 ∧
      Real.lambertW (1 / (-Real.log q)) * Real.lambertW (Real.exp 1 / q) = 1 := by
  obtain ⟨uStar, ⟨huStar_pos, hFuStar⟩, huStar_uniq⟩ := existsUnique_lambertAuxF_zero
  let qStar : ℝ := Real.exp (-Real.exp (-uStar) / uStar)
  have hqStar_pos : 0 < qStar := Real.exp_pos _
  have hqStar_lt1 : qStar < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) huStar_pos)
  have hηStar : -Real.log qStar = Real.exp (-uStar) / uStar := by
    dsimp [qStar]; rw [Real.log_exp]; ring
  have hW_qStar : Real.lambertW (1 / (-Real.log qStar)) = uStar := by
    rw [hηStar, one_div, inv_div, Real.lambertW_eq_iff
      (by linarith [Real.exp_pos (-1), div_pos huStar_pos (Real.exp_pos (-uStar))])
      (by linarith : (-1 : ℝ) ≤ uStar), Real.exp_neg]
    field_simp [(Real.exp_pos uStar).ne']
  obtain ⟨_, hleStar, hgeStar⟩ := lambertW_prod_iff_lambertAuxF hqStar_pos hqStar_lt1
  have hprodStar :
      Real.lambertW (1 / (-Real.log qStar)) * Real.lambertW (Real.exp 1 / qStar) = 1 := by
    rw [hW_qStar] at hleStar hgeStar ⊢
    exact le_antisymm (hleStar.2 hFuStar.le) (hgeStar.2 hFuStar.ge)
  refine ⟨qStar, ⟨⟨hqStar_pos, hqStar_lt1⟩, hprodStar⟩, fun q ⟨hqIoo, hprod⟩ ↦ ?_⟩
  have hq0 : 0 < q := hqIoo.1
  have hq1 : q < 1 := hqIoo.2
  obtain ⟨hu_pos, hle, hge⟩ := lambertW_prod_iff_lambertAuxF hq0 hq1
  have hFu : lambertAuxF (Real.lambertW (1 / (-Real.log q))) = 0 :=
    le_antisymm (hle.1 hprod.le) (hge.1 hprod.ge)
  have hu_eq : Real.lambertW (1 / (-Real.log q)) = uStar := huStar_uniq _ ⟨hu_pos, hFu⟩
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hη_eq : -Real.log q = Real.exp (-uStar) / uStar := by
    have hmul := Real.lambertW_mul_exp (x := 1 / (-Real.log q))
      (by linarith [Real.exp_pos (-1), div_pos zero_lt_one hη])
    rw [hu_eq] at hmul
    have h1 : -Real.log q * (uStar * Real.exp uStar) = 1 := by
      rw [hmul, mul_one_div_cancel hη.ne']
    rw [Real.exp_neg]
    field_simp [huStar_pos.ne', (Real.exp_pos uStar).ne', hη.ne', (Real.log_neg hq0 hq1).ne]
    linear_combination h1
  have hlog_eq : Real.log q = -Real.exp (-uStar) / uStar := by
    rw [neg_div, ← hη_eq, neg_neg]
  simpa [qStar, hlog_eq] using (Real.exp_log hq0).symm

/-- Unique MHR threshold conversion rate $\hat{q} \in (0, 1)$ solving
$W(1 / (-\log \hat{q})) W(e / \hat{q}) = 1$ (`thm:deterministic_perf_close`). -/
def qHat : ℝ :=
  Classical.choose existsUnique_lambertW_prod_eq_one.exists

theorem qHat_def :
    qHat = Classical.choose existsUnique_lambertW_prod_eq_one.exists := by
  rfl

theorem lambertW_prod_qHat :
    Real.lambertW (1 / (-Real.log qHat)) * Real.lambertW (Real.exp 1 / qHat) = 1 :=
  (Classical.choose_spec existsUnique_lambertW_prod_eq_one.exists).2

theorem qHat_mem_Ioo : qHat ∈ Set.Ioo 0 1 :=
  (Classical.choose_spec existsUnique_lambertW_prod_eq_one.exists).1

private lemma lambertW_inv_neg_log_strictMonoOn :
    StrictMonoOn (fun q : ℝ ↦ Real.lambertW (1 / (-Real.log q))) (Set.Ioo 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hq12
  have hη1 : 0 < -Real.log q₁ := neg_pos.2 (Real.log_neg hq₁.1 hq₁.2)
  have hη2 : 0 < -Real.log q₂ := neg_pos.2 (Real.log_neg hq₂.1 hq₂.2)
  have hlog : Real.log q₁ < Real.log q₂ := Real.log_lt_log hq₁.1 hq12
  have hinv : 1 / (-Real.log q₁) < 1 / (-Real.log q₂) :=
    one_div_lt_one_div_of_lt hη2 (by linarith)
  exact Real.lambertW_strictMonoOn
    (Set.mem_Ici.2 (by linarith [Real.exp_pos (-1), div_pos zero_lt_one hη1]))
    (Set.mem_Ici.2 (by linarith [Real.exp_pos (-1), div_pos zero_lt_one hη2])) hinv

theorem lambertW_prod_le_one_iff {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    Real.lambertW (1 / (-Real.log q)) * Real.lambertW (Real.exp 1 / q) ≤ 1 ↔ q ≤ qHat := by
  obtain ⟨hu, hle, _⟩ := lambertW_prod_iff_lambertAuxF hq.1 hq.2
  obtain ⟨huHat, hleHat, hgeHat⟩ :=
    lambertW_prod_iff_lambertAuxF qHat_mem_Ioo.1 qHat_mem_Ioo.2
  have hFuHat : lambertAuxF (Real.lambertW (1 / (-Real.log qHat))) = 0 :=
    le_antisymm (hleHat.1 lambertW_prod_qHat.le) (hgeHat.1 lambertW_prod_qHat.ge)
  have hF12 : 1 / 2 < Real.lambertW (1 / (-Real.log qHat)) := by
    by_contra! hle12
    exact (lambertAuxF_neg_of_Ioc_half huHat hle12).ne hFuHat
  rw [hle]
  constructor
  · intro hFu
    by_contra! hgt
    have hu_gt : Real.lambertW (1 / (-Real.log qHat)) < Real.lambertW (1 / (-Real.log q)) :=
      lambertW_inv_neg_log_strictMonoOn qHat_mem_Ioo hq hgt
    have hF_gt := lambertAuxF_strictMonoOn_half
      (Set.mem_Ici.2 hF12.le) (Set.mem_Ici.2 (by linarith)) hu_gt
    linarith
  · intro hqle
    rcases eq_or_lt_of_le hqle with rfl | hqlt
    · exact hFuHat.le
    · have hu_lt : Real.lambertW (1 / (-Real.log q)) < Real.lambertW (1 / (-Real.log qHat)) :=
        lambertW_inv_neg_log_strictMonoOn hq qHat_mem_Ioo hqlt
      rcases le_or_gt (Real.lambertW (1 / (-Real.log q))) (1 / 2) with h12 | h12
      · exact (lambertAuxF_neg_of_Ioc_half hu h12).le
      · exact ((lambertAuxF_strictMonoOn_half h12.le hF12.le hu_lt).trans_eq hFuHat).le

theorem one_le_lambertW_prod_iff {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    1 ≤ Real.lambertW (1 / (-Real.log q)) * Real.lambertW (Real.exp 1 / q) ↔ qHat ≤ q := by
  obtain ⟨hu, _, hge⟩ := lambertW_prod_iff_lambertAuxF hq.1 hq.2
  obtain ⟨huHat, hleHat, hgeHat⟩ :=
    lambertW_prod_iff_lambertAuxF qHat_mem_Ioo.1 qHat_mem_Ioo.2
  have hFuHat : lambertAuxF (Real.lambertW (1 / (-Real.log qHat))) = 0 :=
    le_antisymm (hleHat.1 lambertW_prod_qHat.le) (hgeHat.1 lambertW_prod_qHat.ge)
  have hF12 : 1 / 2 < Real.lambertW (1 / (-Real.log qHat)) := by
    by_contra! hle12
    exact (lambertAuxF_neg_of_Ioc_half huHat hle12).ne hFuHat
  rw [hge]
  constructor
  · intro hFu
    by_contra! hlt
    have hu_lt : Real.lambertW (1 / (-Real.log q)) < Real.lambertW (1 / (-Real.log qHat)) :=
      lambertW_inv_neg_log_strictMonoOn hq qHat_mem_Ioo hlt
    rcases le_or_gt (Real.lambertW (1 / (-Real.log q))) (1 / 2) with h12 | h12
    · exact absurd (lambertAuxF_neg_of_Ioc_half hu h12) hFu.not_gt
    · exact absurd ((lambertAuxF_strictMonoOn_half h12.le hF12.le hu_lt).trans_eq hFuHat) hFu.not_gt
  · intro hqge
    rcases eq_or_lt_of_le hqge with rfl | hqlt
    · exact hFuHat.ge
    · have hu_gt : Real.lambertW (1 / (-Real.log qHat)) < Real.lambertW (1 / (-Real.log q)) :=
        lambertW_inv_neg_log_strictMonoOn qHat_mem_Ioo hq hqlt
      exact hFuHat.symm.trans_le
        (lambertAuxF_strictMonoOn_half
          (Set.mem_Ici.2 hF12.le) (Set.mem_Ici.2 (by linarith)) hu_gt).le

/-- Numerical bounds $0.52 < \hat{q} < 0.53$ (`thm:deterministic_perf_close`). -/
theorem qHat_bounds : 52 / 100 < qHat ∧ qHat < 53 / 100 := by
  have hlog26 : -(1 / 26 : ℝ) - 1 / 650 ≤ Real.log (1 - 1 / 26) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 26 : ℝ)) (by norm_num) 1
    simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one] at h
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 26)] at h
    linarith [(abs_le.1 h).1]
  have hη52_lb : 6931471803 / 10 ^ 10 - 1 / 26 - 1 / 650 < -Real.log (52 / 100) := by
    have h52 : (52 / 100 : ℝ) = (2 : ℝ)⁻¹ * (1 - 1 / 26)⁻¹ := by norm_num
    rw [h52, Real.log_mul (by norm_num) (by norm_num), Real.log_inv, Real.log_inv]
    linarith [Real.log_two_gt_d9]
  have hη52_pos : 0 < -Real.log (52 / 100) := neg_pos.2 (Real.log_neg (by norm_num) (by norm_num))
  let u1 : ℝ := 92 / 125
  have hexp_u1_lb : ∑ i ∈ Finset.range 6, u1 ^ i / Nat.factorial i ≤ Real.exp u1 :=
    Real.sum_le_exp_of_nonneg (by norm_num [u1]) 6
  have hsum_u1 : (∑ i ∈ Finset.range 6, u1 ^ i / Nat.factorial i) =
      955500281279 / 457763671875 := by
    dsimp [u1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  rw [hsum_u1] at hexp_u1_lb
  have hu52_lt : Real.lambertW (1 / (-Real.log (52 / 100))) < u1 := by
    rw [← not_le, Real.le_lambertW_iff
      (by linarith [Real.exp_pos (-1), div_pos zero_lt_one hη52_pos]) (by norm_num [u1])]
    push Not
    have hinv_ub : 1 / (-Real.log (52 / 100)) < u1 * (955500281279 / 457763671875) := by
      rw [div_lt_iff₀ hη52_pos]
      have h1 : (1 : ℝ) < (6931471803 / 10 ^ 10 - 1 / 26 - 1 / 650) *
          (u1 * (955500281279 / 457763671875)) := by norm_num [u1]
      nlinarith [show 0 < u1 * (955500281279 / 457763671875) by norm_num [u1]]
    exact hinv_ub.trans_le (mul_le_mul_of_nonneg_left hexp_u1_lb (by norm_num [u1]))
  have hlog_u1_ub : Real.log u1 ≤
      -(∑ i ∈ Finset.range 4, (33 / 125 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) +
        (33 / 125 : ℝ) ^ 5 / (1 - 33 / 125) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := (33 / 125 : ℝ)) (by norm_num) 4
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 33 / 125),
      show (1 - 33 / 125 : ℝ) = u1 by norm_num [u1]] at h
    linarith [(abs_le.1 h).2]
  have hsum_log_u1 : (∑ i ∈ Finset.range 4, (33 / 125 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) =
      299019171 / 976562500 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero]
    norm_num
  rw [hsum_log_u1] at hlog_u1_ub
  have hFu1_neg : lambertAuxF u1 < 0 := by
    have hexp_neg_ub : Real.exp (-u1) ≤ 457763671875 / 955500281279 := by
      rw [Real.exp_neg, ← one_div]
      exact (one_div_le_one_div_of_le (by norm_num) hexp_u1_lb).trans_eq (by norm_num)
    rw [lambertAuxF]
    have hmul : u1 * Real.log u1 ≤ u1 * (-(299019171 / 976562500) +
        (33 / 125 : ℝ) ^ 5 / (1 - 33 / 125)) :=
      mul_le_mul_of_nonneg_left hlog_u1_ub (by norm_num [u1])
    have hnum_lt : (92 / 125 : ℝ) * (-(299019171 / 976562500) +
        (33 / 125 : ℝ) ^ 5 / (1 - 33 / 125)) +
        92 / 125 + 457763671875 / 955500281279 - 1 < 0 := by norm_num
    have h1 : u1 * Real.log u1 + u1 + Real.exp (-u1) - 1 ≤
        (92 / 125 : ℝ) * (-(299019171 / 976562500) + (33 / 125 : ℝ) ^ 5 / (1 - 33 / 125)) +
          92 / 125 + 457763671875 / 955500281279 - 1 := by
      dsimp [u1] at hmul hexp_neg_ub ⊢; gcongr
    exact h1.trans_lt hnum_lt
  have h52_lt : 52 / 100 < qHat := by
    have hu52_pos := Real.lambertW_pos (div_pos zero_lt_one hη52_pos)
    have hF52 : lambertAuxF (Real.lambertW (1 / (-Real.log (52 / 100)))) < 0 := by
      rcases le_or_gt (Real.lambertW (1 / (-Real.log (52 / 100)))) (1 / 2) with h12 | h12
      · exact lambertAuxF_neg_of_Ioc_half hu52_pos h12
      · exact (lambertAuxF_strictMonoOn_half h12.le (by norm_num [u1]) hu52_lt).trans hFu1_neg
    have hle1 : Real.lambertW (1 / (-Real.log (52 / 100))) *
        Real.lambertW (Real.exp 1 / (52 / 100)) ≤ 1 :=
      (lambertW_prod_iff_lambertAuxF (by norm_num) (by norm_num)).2.1.2 hF52.le
    have hqle := (lambertW_prod_le_one_iff (by norm_num : (52 / 100 : ℝ) ∈ Set.Ioo 0 1)).1 hle1
    refine lt_of_le_of_ne hqle ?_
    rintro hq_eq
    have hge := (lambertW_prod_iff_lambertAuxF (by norm_num : (0 : ℝ) < 52 / 100)
      (by norm_num)).2.2.1 (hq_eq ▸ lambertW_prod_qHat.ge)
    exact hF52.not_ge hge
  have hlog53_ub : Real.log (1 - 3 / 53) ≤
      -(∑ i ∈ Finset.range 2, (3 / 53 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) +
        (3 / 53 : ℝ) ^ 3 / (1 - 3 / 53) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := (3 / 53 : ℝ)) (by norm_num) 2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 53)] at h
    linarith [(abs_le.1 h).2]
  have hsum53 : (∑ i ∈ Finset.range 2, (3 / 53 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) =
      327 / 5618 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero]
    norm_num
  rw [hsum53] at hlog53_ub
  have hη53_ub : -Real.log (53 / 100) <
      6931471808 / 10 ^ 10 - 327 / 5618 + (3 / 53 : ℝ) ^ 3 / (1 - 3 / 53) := by
    have h53 : (53 / 100 : ℝ) = (2 : ℝ)⁻¹ * (1 - 3 / 53)⁻¹ := by norm_num
    rw [h53, Real.log_mul (by norm_num) (by norm_num), Real.log_inv, Real.log_inv]
    linarith [Real.log_two_lt_d9]
  have hη53_pos : 0 < -Real.log (53 / 100) := neg_pos.2 (Real.log_neg (by norm_num) (by norm_num))
  let l2 : ℝ := 373 / 500
  have hexp_l2_ub : Real.exp l2 ≤
      (∑ m ∈ Finset.range 8, l2 ^ m / Nat.factorial m) +
        l2 ^ 8 * ((8 : ℕ) + 1 : ℝ) / (Nat.factorial 8 * (8 : ℕ)) :=
    Real.exp_bound' (by norm_num [l2]) (by norm_num [l2]) (n := 8) (by norm_num)
  have hsum_exp_l2 : (∑ m ∈ Finset.range 8, l2 ^ m / Nat.factorial m) +
        l2 ^ 8 * ((8 : ℕ) + 1 : ℝ) / (Nat.factorial 8 * (8 : ℕ)) =
      42170980287901587089808983 / 20000000000000000000000000 := by
    dsimp [l2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  rw [hsum_exp_l2] at hexp_l2_ub
  have hl2_lt : l2 < Real.lambertW (1 / (-Real.log (53 / 100))) := by
    rw [← not_le, Real.lambertW_le_iff
      (by linarith [Real.exp_pos (-1), div_pos zero_lt_one hη53_pos]) (by norm_num [l2])]
    push Not
    have h1 : l2 * (42170980287901587089808983 / 20000000000000000000000000) <
        1 / (-Real.log (53 / 100)) := by
      rw [lt_div_iff₀ hη53_pos]
      have hnum : (l2 * (42170980287901587089808983 / 20000000000000000000000000)) *
          (6931471808 / 10 ^ 10 - 327 / 5618 + (3 / 53 : ℝ) ^ 3 / (1 - 3 / 53)) < 1 := by
        norm_num [l2]
      nlinarith [show 0 < l2 * (42170980287901587089808983 / 20000000000000000000000000) by
        norm_num [l2]]
    exact (mul_le_mul_of_nonneg_left hexp_l2_ub (by norm_num [l2])).trans_lt h1
  have hlog_l2_lb : -(∑ i ∈ Finset.range 7, (127 / 500 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) -
      (127 / 500 : ℝ) ^ 8 / (1 - 127 / 500) ≤ Real.log l2 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := (127 / 500 : ℝ)) (by norm_num) 7
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 127 / 500),
      show (1 - 127 / 500 : ℝ) = l2 by norm_num [l2]] at h
    linarith [(abs_le.1 h).1]
  have hsum_log_l2 : (∑ i ∈ Finset.range 7, (127 / 500 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) =
      48074722301214802259 / 164062500000000000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero]
    norm_num
  rw [hsum_log_l2] at hlog_l2_lb
  have hFl2_pos : 0 < lambertAuxF l2 := by
    have hexp_neg_lb :
        20000000000000000000000000 / 42170980287901587089808983 ≤ Real.exp (-l2) := by
      rw [Real.exp_neg, ← one_div]
      exact (by norm_num :
        (20000000000000000000000000 / 42170980287901587089808983 : ℝ) ≤
          1 / (42170980287901587089808983 / 20000000000000000000000000)).trans
        (one_div_le_one_div_of_le (Real.exp_pos _) hexp_l2_ub)
    rw [lambertAuxF]
    have hmul : l2 * (-(48074722301214802259 / 164062500000000000000) -
        (127 / 500 : ℝ) ^ 8 / (1 - 127 / 500)) ≤ l2 * Real.log l2 :=
      mul_le_mul_of_nonneg_left hlog_l2_lb (by norm_num [l2])
    have hnum_pos : (0 : ℝ) < (373 / 500 : ℝ) *
        (-(48074722301214802259 / 164062500000000000000) -
          (127 / 500 : ℝ) ^ 8 / (1 - 127 / 500)) +
        373 / 500 + 20000000000000000000000000 / 42170980287901587089808983 - 1 := by
      norm_num
    have h1 : (373 / 500 : ℝ) *
        (-(48074722301214802259 / 164062500000000000000) -
          (127 / 500 : ℝ) ^ 8 / (1 - 127 / 500)) +
        373 / 500 + 20000000000000000000000000 / 42170980287901587089808983 - 1 ≤
        l2 * Real.log l2 + l2 + Real.exp (-l2) - 1 := by
      dsimp [l2] at hmul hexp_neg_lb ⊢; gcongr
    exact hnum_pos.trans_le h1
  have hlt_53 : qHat < 53 / 100 := by
    have hF53 : 0 < lambertAuxF (Real.lambertW (1 / (-Real.log (53 / 100)))) :=
      hFl2_pos.trans (lambertAuxF_strictMonoOn_half
        (Set.mem_Ici.2 (by norm_num [l2])) (Set.mem_Ici.2 (by linarith)) hl2_lt)
    have hge1 : 1 ≤ Real.lambertW (1 / (-Real.log (53 / 100))) *
        Real.lambertW (Real.exp 1 / (53 / 100)) :=
      (lambertW_prod_iff_lambertAuxF (by norm_num) (by norm_num)).2.2.2 hF53.le
    have hqge := (one_le_lambertW_prod_iff (by norm_num : (53 / 100 : ℝ) ∈ Set.Ioo 0 1)).1 hge1
    refine lt_of_le_of_ne hqge ?_
    rintro hq_eq
    have hle := (lambertW_prod_iff_lambertAuxF (by norm_num : (0 : ℝ) < 53 / 100)
      (by norm_num)).2.1.1 (hq_eq.symm ▸ lambertW_prod_qHat.le)
    exact hF53.not_ge hle
  exact ⟨h52_lt, hlt_53⟩

/-- Threshold ordering $e^{-1} < \hat{q}$ (`thm:deterministic_perf_close`). -/
theorem exp_neg_one_lt_qHat : Real.exp (-1) < qHat := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h1
  exact h2.trans (by linarith [qHat_bounds.1])

/-- Threshold ordering $\hat{q} < e^{-e^{-1}}$ (`thm:deterministic_perf_close`). -/
theorem qHat_lt_exp_neg_exp_neg_one : qHat < Real.exp (-Real.exp (-1)) := by
  have he1 : Real.exp (-1) < 2 / 5 := by
    rw [Real.exp_neg, ← one_div]
    exact (one_div_lt_one_div_of_lt (by norm_num)
      (by linarith [Real.exp_one_gt_d9] : (5 / 2 : ℝ) < Real.exp 1)).trans_eq (by norm_num)
  have he2 : Real.exp (Real.exp (-1)) < 5 / 3 := by
    calc
      Real.exp (Real.exp (-1)) < Real.exp (2 / 5) := Real.exp_lt_exp.mpr he1
      _ ≤ 1 / (1 - 2 / 5) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = 5 / 3 := by norm_num
  have he3 : (53 / 100 : ℝ) < Real.exp (-Real.exp (-1)) := by
    rw [Real.exp_neg, ← one_div]
    exact lt_of_lt_of_le (by norm_num) (one_div_le_one_div_of_le (Real.exp_pos _) he2.le)
  exact qHat_bounds.2.trans he3

/-! ### Closed-form MHR deterministic pricing solution (`thm:deterministic_perf_close`) -/

/-- Optimal deterministic posted price $p^*_d(w, q)$ for MHR distributions ($\alpha = 1$) from
`thm:deterministic_perf_close`. -/
def optDetPriceMhr (w q : ℝ) : ℝ :=
  w * if q ≤ qHat then betaQ q (Real.exp 1 / q)
    else if q ≤ Real.exp (-Real.exp (-1)) then betaQ q (1 / (-Real.log q))
    else 1

theorem optDetPriceMhr_def (w q : ℝ) :
    optDetPriceMhr w q =
      w * if q ≤ qHat then betaQ q (Real.exp 1 / q)
        else if q ≤ Real.exp (-Real.exp (-1)) then betaQ q (1 / (-Real.log q))
        else 1 := by
  rfl

/-- Optimal deterministic maximin competitive ratio for MHR distributions ($\alpha = 1$) from
`thm:deterministic_perf_close`. -/
def optDetRatioMhr (q : ℝ) : ℝ :=
  if q ≤ qHat then betaQ q (Real.exp 1 / q)
  else if q ≤ Real.exp (-Real.exp (-1)) then rhoQ q
  else Real.exp 1 * q * (-Real.log q)

theorem optDetRatioMhr_def (q : ℝ) :
    optDetRatioMhr q =
      if q ≤ qHat then betaQ q (Real.exp 1 / q)
      else if q ≤ Real.exp (-Real.exp (-1)) then rhoQ q
      else Real.exp 1 * q * (-Real.log q) := by
  rfl

private lemma betaQ_eq_mem_Icc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let p₁ := betaQ q (Real.exp 1 / q)
    p₁ ∈ Set.Icc (1 / (1 - Real.log q)) 1 ∧ mhrRatio1 p₁ q = p₁ := by
  intro p₁
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hW_ge : 1 ≤ Real.lambertW (Real.exp 1 / q) := by
    rw [Real.le_lambertW_iff (by linarith [Real.exp_pos (-1), div_pos (Real.exp_pos 1) hq0])
      (by norm_num : (-1 : ℝ) ≤ 1), one_mul, le_div_iff₀ hq0]
    exact mul_le_of_le_one_right (Real.exp_pos 1).le hq1.le
  have hW_le : Real.lambertW (Real.exp 1 / q) ≤ 1 - Real.log q := by
    rw [Real.lambertW_le_iff (by linarith [Real.exp_pos (-1), div_pos (Real.exp_pos 1) hq0])
      (by linarith : (-1 : ℝ) ≤ 1 - Real.log q), Real.exp_sub, Real.exp_log hq0]
    have hmul : Real.exp 1 / q ≤ (1 - Real.log q) * (Real.exp 1 / q) :=
      le_mul_of_one_le_left (div_pos (Real.exp_pos 1) hq0).le (by linarith)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hp₁_mem : p₁ ∈ Set.Icc (1 / (1 - Real.log q)) 1 :=
    muQInv_mem_Icc hq0 hq1 ⟨hW_ge, hW_le⟩
  have hμq_eq : muQ q p₁ = Real.lambertW (Real.exp 1 / q) :=
    muQ_muQInv hq0 hq1 hW_ge
  have hWmul : Real.lambertW (Real.exp 1 / q) * Real.exp (Real.lambertW (Real.exp 1 / q)) =
      Real.exp 1 / q :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1), div_pos (Real.exp_pos 1) hq0])
  have hR1 : mhrRatio1 p₁ q = p₁ := by
    rw [mhrRatio1_def, hμq_eq,
      show p₁ * (q / Real.exp 1) * Real.lambertW (Real.exp 1 / q) *
          Real.exp (Real.lambertW (Real.exp 1 / q)) =
        p₁ * (q / Real.exp 1) *
          (Real.lambertW (Real.exp 1 / q) * Real.exp (Real.lambertW (Real.exp 1 / q))) by ring,
      hWmul]
    field_simp [hq0.ne', (Real.exp_pos 1).ne']
  exact ⟨hp₁_mem, hR1⟩

private lemma betaQ_inv_mem_Icc {q : ℝ} (hq0 : 0 < q) (hqe : q ≤ Real.exp (-Real.exp (-1))) :
    let p₁₂ := betaQ q (1 / (-Real.log q))
    p₁₂ ∈ Set.Icc (1 / (1 - Real.log q)) 1 ∧ mhrRatio1 p₁₂ q = rhoQ q ∧
      mhrRatio2 p₁₂ q = rhoQ q := by
  intro p₁₂
  have hq1 : q < 1 := hqe.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos (-1))))
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have h1η_pos : 0 < 1 / (-Real.log q) := div_pos zero_lt_one hη
  have hW_pos : 0 < Real.lambertW (1 / (-Real.log q)) := Real.lambertW_pos h1η_pos
  have hW_le1 : Real.lambertW (1 / (-Real.log q)) ≤ 1 := lambertW_inv_neg_log_le_one hq0 hqe
  have hW_ge_inv : 1 / (1 - Real.log q) ≤ Real.lambertW (1 / (-Real.log q)) := by
    have h1η1_lt1 : 1 / (1 - Real.log q) < 1 := div_lt_one (by linarith) |>.2 (by linarith)
    have h1η1_nn : 0 ≤ 1 / (1 - Real.log q) := (div_pos zero_lt_one (by linarith)).le
    rw [Real.le_lambertW_iff (by linarith [Real.exp_pos (-1), h1η_pos])
      (by linarith : (-1 : ℝ) ≤ 1 / (1 - Real.log q))]
    calc
      1 / (1 - Real.log q) * Real.exp (1 / (1 - Real.log q))
        ≤ 1 / (1 - Real.log q) * (1 / (1 - 1 / (1 - Real.log q))) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_bound_div_one_sub_of_interval h1η1_nn h1η1_lt1) h1η1_nn
      _ = 1 / (-Real.log q) := by
          field_simp [(by linarith : 1 - Real.log q ≠ 0), hη.ne', (Real.log_neg hq0 hq1).ne]
          ring
  have h1W_ge1 : 1 ≤ (Real.lambertW (1 / (-Real.log q)))⁻¹ := (one_le_inv₀ hW_pos).2 hW_le1
  have h1W_le : (Real.lambertW (1 / (-Real.log q)))⁻¹ ≤ 1 - Real.log q := by
    rw [inv_le_comm₀ hW_pos (by linarith)]; simpa [one_div] using hW_ge_inv
  have hp₁₂_mem : p₁₂ ∈ Set.Icc (1 / (1 - Real.log q)) 1 := by
    rw [show p₁₂ = muQInv q (Real.lambertW (1 / -Real.log q))⁻¹ from
      (muQInv_inv q (Real.lambertW (1 / -Real.log q))).symm]
    exact muQInv_mem_Icc hq0 hq1 ⟨h1W_ge1, h1W_le⟩
  have hμq_eq : muQ q p₁₂ = (Real.lambertW (1 / (-Real.log q)))⁻¹ := by
    rw [show p₁₂ = muQInv q (Real.lambertW (1 / -Real.log q))⁻¹ from
      (muQInv_inv q (Real.lambertW (1 / -Real.log q))).symm]
    exact muQ_muQInv hq0 hq1 h1W_ge1
  have hR1_rho : mhrRatio1 p₁₂ q = rhoQ q := by
    rw [mhrRatio1_def, rhoQ_def, hμq_eq, inv_eq_one_div,
      show p₁₂ = betaQ q (1 / -Real.log q) from rfl]
    field_simp [hW_pos.ne']
  have hWmul : Real.lambertW (1 / (-Real.log q)) * Real.exp (Real.lambertW (1 / (-Real.log q))) =
      1 / (-Real.log q) :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1), h1η_pos])
  have hR1_R2 : mhrRatio1 p₁₂ q = mhrRatio2 p₁₂ q := by
    rw [mhrRatio1_eq_mhrRatio2_mul hq0 hq1 hp₁₂_mem.2, mhrRatio2_def, hμq_eq,
      show 1 / (Real.lambertW (1 / -Real.log q))⁻¹ = Real.lambertW (1 / -Real.log q) by simp]
    have hinv_exp : (Real.lambertW (1 / -Real.log q))⁻¹ *
        Real.exp (-Real.lambertW (1 / -Real.log q)) = -Real.log q := by
      rw [Real.exp_neg, ← mul_inv_rev, mul_comm (Real.exp _), hWmul,
        show (1 / (-Real.log q))⁻¹ = -Real.log q by simp]
    rw [hinv_exp]; ring
  exact ⟨hp₁₂_mem, hR1_rho, hR1_R2.symm.trans hR1_rho⟩

private lemma mhr_opt_eval {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let pStar := optDetPriceMhr 1 q
    pStar ∈ Set.Icc (1 / (1 - Real.log q)) 1 ∧
      min (mhrRatio1 pStar q) (min (mhrRatio2 pStar q) pStar) = optDetRatioMhr q ∧
      ∀ p ∈ Set.Icc (1 / (1 - Real.log q)) 1,
        min (mhrRatio1 p q) (min (mhrRatio2 p q) p) ≤ optDetRatioMhr q := by
  intro pStar
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have h1η : 0 < 1 - Real.log q := by linarith
  have hp₀1 : 1 / (1 - Real.log q) ≤ 1 := div_le_one_of_le₀ (by linarith) h1η.le
  have hR1_anti := mhrRatio1_antitoneOn hq0 hq1
  by_cases hqHat : q ≤ qHat
  · have hp_eq : pStar = betaQ q (Real.exp 1 / q) := by
      rw [show pStar = optDetPriceMhr 1 q from rfl, optDetPriceMhr_def, one_mul,
        ite_eq_left_iff.mpr fun h ↦ absurd hqHat h]
    have hopt_eq : optDetRatioMhr q = pStar := by
      rw [optDetRatioMhr_def, ite_eq_left_iff.mpr fun h ↦ absurd hqHat h, hp_eq]
    obtain ⟨hp_mem, hR1_eq⟩ := betaQ_eq_mem_Icc hq0 hq1
    rw [← hp_eq] at hp_mem hR1_eq
    have hqe : q ≤ Real.exp (-Real.exp (-1)) := hqHat.trans qHat_lt_exp_neg_exp_neg_one.le
    have hWprod : Real.lambertW (1 / (-Real.log q)) * Real.lambertW (Real.exp 1 / q) ≤ 1 :=
      (lambertW_prod_le_one_iff ⟨hq0, hq1⟩).2 hqHat
    have hW_pos : 0 < Real.lambertW (1 / (-Real.log q)) :=
      Real.lambertW_pos (div_pos zero_lt_one hη)
    have heq_pos : 0 < Real.exp 1 / q := div_pos (Real.exp_pos 1) hq0
    have hW_ge : 1 ≤ Real.lambertW (Real.exp 1 / q) := by
      rw [Real.le_lambertW_iff (by linarith [Real.exp_pos (-1), heq_pos])
        (by norm_num : (-1 : ℝ) ≤ 1), one_mul, le_div_iff₀ hq0]
      exact mul_le_of_le_one_right (Real.exp_pos 1).le hq1.le
    have hle_inv : Real.lambertW (Real.exp 1 / q) ≤ (Real.lambertW (1 / (-Real.log q)))⁻¹ := by
      rw [← one_div, le_div_iff₀' hW_pos]; exact hWprod
    have h1W_ge1 : 1 ≤ (Real.lambertW (1 / (-Real.log q)))⁻¹ := hW_ge.trans hle_inv
    have hp12_le : betaQ q (1 / (-Real.log q)) ≤ pStar := by
      rw [hp_eq, betaQ_eq_muQInv, betaQ_eq_muQInv,
        ← muQInv_inv q (Real.lambertW (1 / -Real.log q))]
      exact (muQInv_strictAntiOn hq0 hq1).antitoneOn hW_ge h1W_ge1 hle_inv
    have hR1_le_R2 : mhrRatio1 pStar q ≤ mhrRatio2 pStar q :=
      (mhrRatio1_le_mhrRatio2_iff hq0 hqe hp_mem).2 hp12_le
    have hmin_eq :
        min (mhrRatio1 pStar q) (min (mhrRatio2 pStar q) pStar) = optDetRatioMhr q := by
      rw [hopt_eq, hR1_eq, min_eq_right (hR1_eq.symm.trans_le hR1_le_R2), min_self]
    refine ⟨hp_mem, hmin_eq, fun p hp ↦ ?_⟩
    rw [hopt_eq]
    rcases le_total p pStar with hle | hge
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans hle)
    · exact (min_le_left _ _).trans ((hR1_anti hp_mem hp hge).trans_eq hR1_eq)
  · by_cases hqe : q ≤ Real.exp (-Real.exp (-1))
    · have hp_eq : pStar = betaQ q (1 / (-Real.log q)) := by
        rw [show pStar = optDetPriceMhr 1 q from rfl, optDetPriceMhr_def, one_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h hqHat, ite_eq_left_iff.mpr fun h ↦ absurd hqe h]
      have hopt_eq : optDetRatioMhr q = rhoQ q := by
        rw [optDetRatioMhr_def, ite_eq_right_iff.mpr fun h ↦ absurd h hqHat,
          ite_eq_left_iff.mpr fun h ↦ absurd hqe h]
      obtain ⟨hp_mem, hR1_eq, hR2_eq⟩ := betaQ_inv_mem_Icc hq0 hqe
      rw [← hp_eq] at hp_mem hR1_eq hR2_eq
      have hWprod : 1 ≤ Real.lambertW (1 / (-Real.log q)) * Real.lambertW (Real.exp 1 / q) :=
        (one_le_lambertW_prod_iff ⟨hq0, hq1⟩).2 (le_of_not_ge hqHat)
      have hW_pos : 0 < Real.lambertW (1 / (-Real.log q)) :=
        Real.lambertW_pos (div_pos zero_lt_one hη)
      have heq_pos : 0 < Real.exp 1 / q := div_pos (Real.exp_pos 1) hq0
      have hW_ge : 1 ≤ Real.lambertW (Real.exp 1 / q) := by
        rw [Real.le_lambertW_iff (by linarith [Real.exp_pos (-1), heq_pos])
          (by norm_num : (-1 : ℝ) ≤ 1), one_mul, le_div_iff₀ hq0]
        exact mul_le_of_le_one_right (Real.exp_pos 1).le hq1.le
      have h1W_le : (Real.lambertW (1 / (-Real.log q)))⁻¹ ≤ Real.lambertW (Real.exp 1 / q) := by
        rw [← one_div, div_le_iff₀' hW_pos]; exact hWprod
      have hp1_le : betaQ q (Real.exp 1 / q) ≤ pStar := by
        rw [hp_eq, betaQ_eq_muQInv, betaQ_eq_muQInv,
          ← muQInv_inv q (Real.lambertW (1 / -Real.log q))]
        have h1W_ge1 : 1 ≤ (Real.lambertW (1 / (-Real.log q)))⁻¹ :=
          (one_le_inv₀ hW_pos).2 (lambertW_inv_neg_log_le_one hq0 hqe)
        exact (muQInv_strictAntiOn hq0 hq1).antitoneOn h1W_ge1 hW_ge h1W_le
      have hR1_le_p : mhrRatio1 pStar q ≤ pStar :=
        (mhrRatio1_le_self_iff hq0 hq1 hp_mem).2 hp1_le
      have hmin_eq :
          min (mhrRatio1 pStar q) (min (mhrRatio2 pStar q) pStar) = optDetRatioMhr q := by
        rw [hopt_eq, hR1_eq, hR2_eq, min_eq_left (hR1_eq.symm.trans_le hR1_le_p), min_self]
      have hR2_mono := mhrRatio2_monotoneOn_of_ge
        (exp_neg_one_lt_qHat.le.trans (le_of_not_ge hqHat)) hq1
      refine ⟨hp_mem, hmin_eq, fun p hp ↦ ?_⟩
      rw [hopt_eq]
      rcases le_total p pStar with hle | hge
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans
          ((hR2_mono ⟨(div_pos zero_lt_one h1η).le.trans hp.1, hp.2⟩
            ⟨(div_pos zero_lt_one h1η).le.trans hp_mem.1, hp_mem.2⟩ hle).trans_eq hR2_eq))
      · exact (min_le_left _ _).trans ((hR1_anti hp_mem hp hge).trans_eq hR1_eq)
    · have hqe_ge : Real.exp (-Real.exp (-1)) ≤ q := le_of_not_ge hqe
      have hp_eq : pStar = 1 := by
        rw [show pStar = optDetPriceMhr 1 q from rfl, optDetPriceMhr_def, one_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h hqHat, ite_eq_right_iff.mpr fun h ↦ absurd h hqe]
      have hopt_eq : optDetRatioMhr q = Real.exp 1 * q * (-Real.log q) := by
        rw [optDetRatioMhr_def, ite_eq_right_iff.mpr fun h ↦ absurd h hqHat,
          ite_eq_right_iff.mpr fun h ↦ absurd h hqe]
      have hp_mem : pStar ∈ Set.Icc (1 / (1 - Real.log q)) 1 := by
        rw [hp_eq]; exact ⟨hp₀1, le_rfl⟩
      have hR2_val : mhrRatio2 1 q = Real.exp 1 * q * (-Real.log q) := by
        simp [mhrRatio2_def]; ring
      have hη_le : -Real.log q ≤ Real.exp (-1) := by
        have := Real.log_le_log (Real.exp_pos _) hqe_ge; rw [Real.log_exp] at this; linarith
      have hR2_le1 : mhrRatio2 1 q ≤ 1 := by
        rw [hR2_val]
        calc
          Real.exp 1 * q * (-Real.log q) ≤ Real.exp 1 * 1 * Real.exp (-1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq1.le (Real.exp_pos 1).le)
              hη_le hη.le (by positivity)
          _ = 1 := by rw [mul_one, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos 1).ne']
      have hR2_le_R1 : mhrRatio2 1 q ≤ mhrRatio1 1 q :=
        mhrRatio2_le_mhrRatio1_of_ge hqe_ge hq1 ⟨hp₀1, le_rfl⟩
      have hmin_eq :
          min (mhrRatio1 pStar q) (min (mhrRatio2 pStar q) pStar) = optDetRatioMhr q := by
        rw [hp_eq, hopt_eq, min_eq_left hR2_le1, min_eq_right hR2_le_R1, hR2_val]
      have hR2_mono := mhrRatio2_monotoneOn_of_ge
        ((exp_neg_one_lt_qHat.trans qHat_lt_exp_neg_exp_neg_one).le.trans hqe_ge) hq1
      refine ⟨hp_mem, hmin_eq, fun p hp ↦ ?_⟩
      rw [hopt_eq, ← hR2_val]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (hR2_mono ⟨(div_pos zero_lt_one h1η).le.trans hp.1, hp.2⟩ ⟨zero_le_one, le_rfl⟩ hp.2))

/-- Closed-form deterministic maximin competitive ratio for MHR distributions ($\alpha = 1$)
(`thm:deterministic_perf_close`). -/
theorem maximinRatio_detMechSet_mhr {w q : ℝ} (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    maximinRatio detMechSet (alphaRegularDistSet 1 w {q}) = optDetRatioMhr q := by
  obtain ⟨hp_mem, hmin_eq, hle⟩ := mhr_opt_eval hq0 hq1
  rw [maximinRatio_detMechSet_mhr_eq_sSup hw hq0 hq1]
  refine le_antisymm (csSup_le ⟨_, optDetPriceMhr 1 q, hp_mem, rfl⟩ ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩; exact hle p hp
  · rw [← hmin_eq]
    exact le_csSup ⟨optDetRatioMhr q, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp⟩
      ⟨optDetPriceMhr 1 q, hp_mem, rfl⟩

/-- Attainment of `maximinRatio_detMechSet_mhr` by `Measure.dirac (optDetPriceMhr w q)`
(`thm:deterministic_perf_close`, $\alpha = 1$). -/
theorem worstCaseRatio_optDetPriceMhr {w q : ℝ} (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    worstCaseRatio (Measure.dirac (optDetPriceMhr w q)) (alphaRegularDistSet 1 w {q}) =
      maximinRatio detMechSet (alphaRegularDistSet 1 w {q}) := by
  obtain ⟨hp_mem, hmin_eq, _⟩ := mhr_opt_eval hq0 hq1
  have hη : 0 < 1 - Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hu0 : 0 ≤ optDetPriceMhr 1 q := (div_pos zero_lt_one hη).le.trans hp_mem.1
  have hres : optDetPriceMhr w q = w * optDetPriceMhr 1 q := by
    simp [optDetPriceMhr_def]
  rw [hres, worstCaseRatio_dirac_alphaRegular_rescale zero_le_one le_rfl hw hq0 hq1 hu0,
    worstCaseRatio_dirac_reducedDistSet_mhr_eq_min hq0 hq1 hp_mem.1 hp_mem.2, hmin_eq,
    maximinRatio_detMechSet_mhr hw hq0 hq1]

end Papers.arxiv_2103_05611
