module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2101_04611.Model
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.BetaNegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.BetaNegativeBinomial.Moments
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.GeneratingFunction

/-!
# Stationary Degree Distributions and Exponential-Mixed Negative Binomial Law

This module formalizes the exponential-mixed negative binomial distribution and the stationary
in-degree and out-degree proportions $\tilde{\psi}_m^{\mathrm{in}}$ and
$\tilde{\psi}_m^{\mathrm{out}}$ appearing in Theorem 3 of Wang and Zhang,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».expMixedNBMeasure`: the law of $\mathrm{NB}(r, e^{-T})$ where
  $T \sim \mathrm{Exp}(\lambda)$, proved equal to
  `TauCeti.Probability.betaNegativeBinomialMeasure r lam 1` via `expMeasure_map_neg_exp`.
* `Papers.«arxiv-2101.04611».expMixedNBMeasure_real_singleton`,
  `Papers.«arxiv-2101.04611».expMixedNBMeasure_real_zero`,
  `Papers.«arxiv-2101.04611».expMixedNBMeasure_recurrence`,
  `Papers.«arxiv-2101.04611».tsum_expMixedNBMeasure_natCast_mul`: exact point masses, initial
  value $\lambda / (\lambda + r)$, two-term recurrence, and first moment $r / (\lambda - 1)$.
* `Papers.«arxiv-2101.04611».negativeBinomialMeasure_pgf`: probability-generating function
  $(s + (1 - s)/q)^{-r}$ of $\mathrm{NB}(r, q)$ for $s \in [0, 1]$.
* `Papers.«arxiv-2101.04611».expRateIn`, `Papers.«arxiv-2101.04611».expRateOut`: exponential mixing
  rates $\lambda_{\mathrm{in}}$ and $\lambda_{\mathrm{out}}$ in Theorem 3.
* `Papers.«arxiv-2101.04611».limitDegreeProbIn`, `Papers.«arxiv-2101.04611».limitDegreeProbOut`,
  `Papers.«arxiv-2101.04611».limitDegreeProbOutPrinted`: stationary in-degree and out-degree
  proportions, exact $\alpha \leftrightarrow \gamma$ duality (`limitDegreeProbOut_eq_swapInOut`),
  total mass $1 - \beta$, unit mean degree, and master-equation recurrences.
* `Papers.«arxiv-2101.04611».table1Config2`,
  `Papers.«arxiv-2101.04611».limitDegreeProbOutPrinted_zero_ne_limitDegreeProbOut_zero`,
  `Papers.«arxiv-2101.04611».tsum_natCast_mul_limitDegreeProbOutPrinted_ne_one`,
  `Papers.«arxiv-2101.04611».limitDegreeProbOutPrinted_table1Config2_ne`: Table 1 configuration and
  counterexample witnesses showing Equation (9) disagrees at $m = 0$ and fails unit mean.
* `Papers.«arxiv-2101.04611».purePAParams`,
  `Papers.«arxiv-2101.04611».limitDegreeProbIn_purePAParams`,
  `Papers.«arxiv-2101.04611».limitDegreeProbOut_purePAParams`,
  `Papers.«arxiv-2101.04611».hrnPathLaw_eq_purePAParams_of_beta_zero`: pure preferential-attachment
  correspondence for stationary distributions and exact path-law identity when $\beta = 0$.

## Source correspondence

* Section 3.3 (Theorem 3), Equations (8) and (9), the negative binomial generating function, the
  pure-PA correspondence remark (lines 513–526), and Table 1 (line 917) in `HRN-arxiv.tex`
  (`arXiv:2101.04611v2`).

## Source discrepancies

* In `HRN-arxiv.tex` (`arXiv:2101.04611v2`), Section 3.3, Equation (9) (lines 502–509) writes the
  Scenario 1 probability $\alpha$ on the
  $\mathrm{NB}(\tilde{\delta}_{\mathrm{out}}, e^{-T_{\mathrm{out}}})$ term and the Scenario 3
  probability $\gamma$ on the $1 + \mathrm{NB}(1 + \tilde{\delta}_{\mathrm{out}},
  e^{-T_{\mathrm{out}}})$ term. By Section 2 (lines 223–226 and 287–330), a newcomer added under
  Scenario 1 ($\alpha$) starts with out-degree $1$ (an edge from newcomer to existing node), whereas
  a newcomer added under Scenario 3 ($\gamma$) starts with out-degree $0$ (an edge from existing
  node to newcomer); correspondingly, edge reversal swaps $\alpha$ and $\gamma$.
  `limitDegreeProbOut` uses the corrected weights ($\gamma$ and $\alpha$), while
  `limitDegreeProbOutPrinted` records the verbatim printed formula.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Exponential-Mixed Negative Binomial Distribution -/

/-- Exponential-mixed negative binomial distribution on `ℕ` with shape `r` and exponential rate
`lam`, defined as the law of $\mathrm{NB}(r, e^{-T})$ where $T \sim \mathrm{Exp}(\lambda)$. -/
def expMixedNBMeasure (r lam : ℝ) : Measure ℕ :=
  (ProbabilityTheory.expMeasure lam).bind
    (fun t => TauCeti.Probability.negativeBinomialMeasure r (Real.exp (-t)))

/-- Pushing forward an exponential distribution of positive rate $\lambda$ by $t \mapsto e^{-t}$
yields the $\mathrm{Beta}(\lambda, 1)$ distribution on $(0, 1)$. -/
theorem expMeasure_map_neg_exp (lam : ℝ) (hlam : 0 < lam) :
    (ProbabilityTheory.expMeasure lam).map (fun t => Real.exp (-t)) =
      ProbabilityTheory.betaMeasure lam 1 := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure
      ((ProbabilityTheory.expMeasure lam).map (fun t => Real.exp (-t))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure lam 1) :=
    ProbabilityTheory.isProbabilityMeasureBeta hlam zero_lt_one
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
  by_cases hx0 : x ≤ 0
  · rw [TauCeti.Probability.cdf_betaMeasure_eq hlam zero_lt_one,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hlam.ne' 1 hx0,
      Measure.cdf_map _ _ (by fun_prop)]
    have hpre : (fun t : ℝ => Real.exp (-t)) ⁻¹' Set.Iic x = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht =>
        not_lt_of_ge (ht.trans hx0) (Real.exp_pos (-t))
    rw [hpre, measureReal_empty]
  · have hx : 0 < x := lt_of_not_ge hx0
    by_cases hx1 : x ≤ 1
    · rw [TauCeti.Probability.cdf_betaMeasure_one_right hlam ⟨hx.le, hx1⟩,
        Measure.cdf_map _ _ (by fun_prop)]
      have hpre : (fun t : ℝ => Real.exp (-t)) ⁻¹' Set.Iic x = Set.Ici (-Real.log x) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
        constructor
        · intro ht
          have hlog := Real.log_le_log (Real.exp_pos (-t)) ht
          rw [Real.log_exp] at hlog
          linarith
        · intro ht
          have hlog : -t ≤ Real.log x := by linarith
          calc
            Real.exp (-t) ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hlog
            _ = x := Real.exp_log hx
      have hae : Set.Ici (-Real.log x) =ᵐ[ProbabilityTheory.expMeasure lam]
          Set.Ioi (-Real.log x) := Ioi_ae_eq_Ici.symm
      rw [hpre, measureReal_congr hae,
        TauCeti.Probability.measureReal_Ioi_expMeasure hlam (-Real.log x),
        ite_eq_left (neg_nonneg.mpr (Real.log_nonpos hx.le hx1)), Real.rpow_def_of_pos hx]
      congr 1
      ring
    · have hxgt : 1 < x := lt_of_not_ge hx1
      rw [TauCeti.Probability.cdf_betaMeasure_eq hlam zero_lt_one,
        TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hlam.le zero_lt_one hxgt.le,
        Measure.cdf_map _ _ (by fun_prop)]
      have hae : (fun t : ℝ => Real.exp (-t)) ⁻¹' Set.Iic x =ᵐ[ProbabilityTheory.expMeasure lam]
          Set.univ := by
        refine Filter.eventuallyEqSet_univ.2 ?_
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam] with t ht
        simp only [Set.mem_preimage, Set.mem_Iic]
        exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).le.trans hxgt.le
      rw [measureReal_congr hae, probReal_univ]

/-- Mixing $\mathrm{NB}(r, e^{-T})$ against $T \sim \mathrm{Exp}(\lambda)$ coincides with
`TauCeti.Probability.betaNegativeBinomialMeasure r lam 1`. -/
theorem expMixedNBMeasure_eq_betaNegativeBinomialMeasure (r lam : ℝ) (hlam : 0 < lam) :
    expMixedNBMeasure r lam = TauCeti.Probability.betaNegativeBinomialMeasure r lam 1 := by
  rw [TauCeti.Probability.betaNegativeBinomialMeasure_eq_bind hlam zero_lt_one,
    ← expMeasure_map_neg_exp lam hlam,
    Measure.bind_map (by fun_prop) (by fun_prop : Measurable fun p : ℝ =>
      TauCeti.Probability.negativeBinomialMeasure r p).aemeasurable]
  rfl

/-- For `0 ≤ r` and `0 < lam`, `expMixedNBMeasure r lam` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_expMixedNBMeasure {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 < lam) :
    IsProbabilityMeasure (expMixedNBMeasure r lam) := by
  rw [expMixedNBMeasure_eq_betaNegativeBinomialMeasure r lam hlam]
  exact TauCeti.Probability.isProbabilityMeasure_betaNegativeBinomialMeasure hr hlam zero_lt_one

/-- Exact point mass of `expMixedNBMeasure r lam` at `m : ℕ`. -/
theorem expMixedNBMeasure_real_singleton {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 < lam) (m : ℕ) :
    (expMixedNBMeasure r lam).real {m} =
      TauCeti.Probability.betaNegativeBinomialWeightReal r lam 1 m := by
  rw [expMixedNBMeasure_eq_betaNegativeBinomialMeasure r lam hlam,
    TauCeti.Probability.betaNegativeBinomialMeasure_real_singleton hr hlam zero_lt_one m]

/-- Nonnegativity of the singleton masses of `expMixedNBMeasure r lam`. -/
theorem expMixedNBMeasure_real_singleton_nonneg {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 < lam)
    (m : ℕ) : 0 ≤ (expMixedNBMeasure r lam).real {m} := by
  rw [expMixedNBMeasure_real_singleton hr hlam m]
  exact TauCeti.Probability.betaNegativeBinomialWeightReal_nonneg hr hlam zero_lt_one m

/-- Strict positivity of every singleton mass of `expMixedNBMeasure r lam` when `0 < r`. -/
theorem expMixedNBMeasure_real_singleton_pos {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (m : ℕ) : 0 < (expMixedNBMeasure r lam).real {m} := by
  rw [expMixedNBMeasure_real_singleton hr.le hlam m]
  exact TauCeti.Probability.betaNegativeBinomialWeightReal_pos_of_pos hr hlam zero_lt_one m

/-- The real singleton masses of `expMixedNBMeasure r lam` sum to `1`. -/
theorem hasSum_expMixedNBMeasure_real_singleton {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 < lam) :
    HasSum (fun m : ℕ => (expMixedNBMeasure r lam).real {m}) 1 := by
  simpa only [expMixedNBMeasure_real_singleton hr hlam] using
    TauCeti.Probability.hasSum_betaNegativeBinomialWeightReal hr hlam zero_lt_one

/-- The series of real singleton masses of `expMixedNBMeasure r lam` equals `1`. -/
theorem tsum_expMixedNBMeasure_real_singleton {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 < lam) :
    ∑' m : ℕ, (expMixedNBMeasure r lam).real {m} = 1 :=
  (hasSum_expMixedNBMeasure_real_singleton hr hlam).tsum_eq

/-- Mass of `expMixedNBMeasure r lam` at `0` for `0 ≤ r` and `0 < lam`. -/
theorem expMixedNBMeasure_real_zero_of_nonneg {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 < lam) :
    (expMixedNBMeasure r lam).real {0} = lam / (lam + r) := by
  rw [expMixedNBMeasure_real_singleton hr hlam 0]
  rcases hr.eq_or_lt with rfl | hr
  · simp [hlam.ne']
  · rw [TauCeti.Probability.betaNegativeBinomialWeightReal_of_ne_zero hr.ne']
    simp only [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      ProbabilityTheory.beta_one_right (add_pos hlam hr),
      ProbabilityTheory.beta_one_right hlam]
    rw [div_self (Real.Gamma_pos_of_pos hr).ne', one_mul]
    field_simp [hlam.ne', (add_pos hlam hr).ne']

/-- Mass of `expMixedNBMeasure r lam` at `0` for `0 < r` and `0 < lam`. -/
theorem expMixedNBMeasure_real_zero {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    (expMixedNBMeasure r lam).real {0} = lam / (lam + r) :=
  expMixedNBMeasure_real_zero_of_nonneg hr.le hlam

/-- Exact two-term recurrence for the point masses of `expMixedNBMeasure r lam`:
$$(m + 1 + r + \lambda)\,\Prob(X = m + 1) = (m + r)\,\Prob(X = m).$$ -/
theorem expMixedNBMeasure_recurrence {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) (m : ℕ) :
    ((m : ℝ) + 1 + r + lam) * (expMixedNBMeasure r lam).real {m + 1} =
      ((m : ℝ) + r) * (expMixedNBMeasure r lam).real {m} := by
  rw [expMixedNBMeasure_real_singleton hr.le hlam (m + 1),
    expMixedNBMeasure_real_singleton hr.le hlam m,
    TauCeti.Probability.betaNegativeBinomialWeightReal_of_ne_zero hr.ne',
    TauCeti.Probability.betaNegativeBinomialWeightReal_of_ne_zero hr.ne']
  have hrm : 0 < r + (m : ℝ) := add_pos_of_pos_of_nonneg hr (Nat.cast_nonneg m)
  have hgamma : Real.Gamma (r + ((m + 1 : ℕ) : ℝ)) = ((m : ℝ) + r) * Real.Gamma (r + m) := by
    have harg : r + ((m + 1 : ℕ) : ℝ) = (r + (m : ℝ)) + 1 := by
      push_cast
      ring
    rw [harg, Real.Gamma_add_one hrm.ne']
    ring
  have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hbeta : ProbabilityTheory.beta (lam + r) (1 + ((m + 1 : ℕ) : ℝ)) =
      ((m : ℝ) + 1) / ((m : ℝ) + 1 + r + lam) * ProbabilityTheory.beta (lam + r) (1 + m) := by
    have harg : 1 + ((m + 1 : ℕ) : ℝ) = (1 + (m : ℝ)) + 1 := by
      push_cast
      ring
    have h1m : (1 : ℝ) + (m : ℝ) ≠ 0 := by positivity
    have hsum : (1 : ℝ) + (m : ℝ) + (lam + r) ≠ 0 := by positivity
    rw [harg, ProbabilityTheory.beta_comm (lam + r) ((1 + (m : ℝ)) + 1),
      ProbabilityTheory.beta_add_one_left h1m hsum,
      ProbabilityTheory.beta_comm (1 + (m : ℝ)) (lam + r)]
    congr 1
    ring
  have hΓr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hmfac : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hden : (m : ℝ) + 1 + r + lam ≠ 0 := by positivity
  have hbeta0 : ProbabilityTheory.beta lam 1 ≠ 0 :=
    (ProbabilityTheory.beta_pos hlam zero_lt_one).ne'
  rw [hgamma, hfac, hbeta]
  field_simp [hΓr, hmfac, hm1, hden, hbeta0]

/-- First-moment series for `expMixedNBMeasure r lam` when `0 ≤ r` and `1 < lam`. -/
theorem hasSum_expMixedNBMeasure_natCast_mul {r lam : ℝ} (hr : 0 ≤ r) (hlam : 1 < lam) :
    HasSum (fun m : ℕ => (m : ℝ) * (expMixedNBMeasure r lam).real {m}) (r / (lam - 1)) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hint_map : Integrable id
      ((TauCeti.Probability.betaNegativeBinomialMeasure r lam 1).map (Nat.cast : ℕ → ℝ)) :=
    (TauCeti.Probability.integrable_id_map_cast_betaNegativeBinomialMeasure_iff
      hr hlam0 zero_lt_one).mpr (Or.inr hlam)
  have hint : Integrable (Nat.cast : ℕ → ℝ)
      (TauCeti.Probability.betaNegativeBinomialMeasure r lam 1) := by
    simpa only [Function.comp_def, id_eq] using
      MeasurableEmbedding.natCast.integrable_map_iff.mp hint_map
  rw [TauCeti.Probability.betaNegativeBinomialMeasure_eq_sum_dirac hr hlam0 zero_lt_one,
    integrable_sum_dirac_iff (TauCeti.Probability.betaNegativeBinomialWeight_ne_top r lam 1)]
    at hint
  have hsum := hasSum_integral_sum_dirac (x := id) (f := (Nat.cast : ℕ → ℝ))
    (TauCeti.Probability.betaNegativeBinomialWeight_ne_top r lam 1) hint
  simp only [id_eq] at hsum
  rw [← TauCeti.Probability.betaNegativeBinomialMeasure_eq_sum_dirac hr hlam0 zero_lt_one]
    at hsum
  have hint_eq : ∫ x : ℕ, (x : ℝ) ∂TauCeti.Probability.betaNegativeBinomialMeasure r lam 1 =
      r / (lam - 1) := by
    have hmean := TauCeti.Probability.integral_id_map_cast_betaNegativeBinomialMeasure
      hr hlam0 zero_lt_one (Or.inr hlam)
    rw [MeasurableEmbedding.natCast.integral_map] at hmean
    simpa using hmean
  rw [hint_eq] at hsum
  refine hsum.congr_fun fun m => ?_
  simp only [smul_eq_mul,
    TauCeti.Probability.betaNegativeBinomialWeight_toReal hr hlam0 zero_lt_one,
    expMixedNBMeasure_real_singleton hr hlam0]
  ring

/-- Mean of `expMixedNBMeasure r lam` when `0 ≤ r` and `1 < lam`. -/
theorem tsum_expMixedNBMeasure_natCast_mul {r lam : ℝ} (hr : 0 ≤ r) (hlam : 1 < lam) :
    ∑' m : ℕ, (m : ℝ) * (expMixedNBMeasure r lam).real {m} = r / (lam - 1) :=
  (hasSum_expMixedNBMeasure_natCast_mul hr hlam).tsum_eq

/-- Convergent power-series expansion of the probability-generating function of $\mathrm{NB}(r, q)$
on $s \in [0, 1]$:
$$\sum_{k=0}^{\infty} \Prob(\mathrm{NB}(r, q) = k) s^k = \left(s + \frac{1 - s}{q}\right)^{-r}.$$ -/
theorem hasSum_negativeBinomialMeasure_pgf {r q s : ℝ} (hr : 0 ≤ r) (hq : 0 < q) (hq1 : q ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => (TauCeti.Probability.negativeBinomialMeasure r q).real {k} * s ^ k)
      ((s + (1 - s) / q) ^ (-r)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r q) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hq hq1
  have habs_le : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hpgf := TauCeti.Probability.hasSum_pgf
    (TauCeti.Probability.negativeBinomialMeasure r q) habs_le
  rcases hr.eq_or_lt with rfl | hr
  · rw [TauCeti.Probability.pgf_negativeBinomialMeasure_zero q s,
      ite_eq_left ⟨hq, hq1⟩] at hpgf
    simpa using hpgf
  · have hq_sub : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have ht : |(1 - q) * s| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hq_sub hs.1)]
      calc
        (1 - q) * s ≤ (1 - q) * 1 := mul_le_mul_of_nonneg_left hs.2 hq_sub
        _ < 1 := by linarith
    rw [TauCeti.Probability.pgf_negativeBinomialMeasure hr hq hq1 ht] at hpgf
    have hbase_pos : 0 < s + (1 - s) / q := by
      have : 0 ≤ (1 - s) / q := div_nonneg (sub_nonneg.mpr hs.2) hq.le
      rcases hs.1.eq_or_lt with rfl | hs0
      · simp [hq]
      · linarith
    have hden_pos : 0 < 1 - (1 - q) * s := by
      have hnonneg : 0 ≤ (1 - q) * s := mul_nonneg hq_sub hs.1
      rw [abs_of_nonneg hnonneg] at ht
      linarith
    have hinv : q / (1 - (1 - q) * s) = (s + (1 - s) / q)⁻¹ := by
      have h1 : s + (1 - s) / q = (1 - (1 - q) * s) / q := by
        field_simp [hq.ne']
        ring
      rw [h1, inv_div]
    have hrpow : Real.rpow (q / (1 - (1 - q) * s)) r = (s + (1 - s) / q) ^ (-r) := by
      rw [hinv]
      change ((s + (1 - s) / q)⁻¹) ^ r = (s + (1 - s) / q) ^ (-r)
      rw [Real.inv_rpow hbase_pos.le, ← Real.rpow_neg hbase_pos.le]
    rwa [hrpow] at hpgf

/-- Probability-generating function of $\mathrm{NB}(r, q)$ on $s \in [0, 1]$ (Equation `(459)` in
`HRN-arxiv.tex`):
$$\sum_{k=0}^{\infty} \Prob(\mathrm{NB}(r, q) = k) s^k = \left(s + \frac{1 - s}{q}\right)^{-r}.$$ -/
theorem negativeBinomialMeasure_pgf {r q s : ℝ} (hr : 0 ≤ r) (hq : 0 < q) (hq1 : q ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∑' k : ℕ, (TauCeti.Probability.negativeBinomialMeasure r q).real {k} * s ^ k =
      (s + (1 - s) / q) ^ (-r) :=
  (hasSum_negativeBinomialMeasure_pgf hr hq hq1 hs).tsum_eq

/-! ### Exponential Mixing Rates and Limiting Degree Proportions -/

/-- Exponential mixing rate $\lambda_{\mathrm{in}} = \frac{1 + \delta_{\mathrm{in}}(1 - \beta)}
{p(\alpha + \beta)}$ for the stationary in-degree distribution in Theorem 3. -/
def expRateIn (θ : HRNParams) : ℝ :=
  (1 + θ.deltaIn * (1 - θ.beta)) / (θ.p * (θ.alpha + θ.beta))

/-- Exponential mixing rate $\lambda_{\mathrm{out}} = \frac{1 + \delta_{\mathrm{out}}(1 - \beta)}
{p(\beta + \gamma)}$ for the stationary out-degree distribution in Theorem 3. -/
def expRateOut (θ : HRNParams) : ℝ :=
  (1 + θ.deltaOut * (1 - θ.beta)) / (θ.p * (θ.beta + θ.gamma))

/-- `expRateOut` equals `expRateIn` under in/out parameter duality `HRNParams.swapInOut`. -/
theorem expRateOut_eq_swapInOut (θ : HRNParams) :
    expRateOut θ = expRateIn θ.swapInOut := by
  simp [expRateOut, expRateIn, add_comm]

/-- `expRateIn` on `θ.swapInOut` equals `expRateOut θ`. -/
theorem expRateIn_swapInOut (θ : HRNParams) :
    expRateIn θ.swapInOut = expRateOut θ :=
  (expRateOut_eq_swapInOut θ).symm

/-- Nonnegativity of `expRateIn θ`. -/
theorem expRateIn_nonneg (θ : HRNParams) : 0 ≤ expRateIn θ := by
  unfold expRateIn
  have hnum : 0 < 1 + θ.deltaIn * (1 - θ.beta) := by
    have := mul_nonneg θ.deltaIn_pos.le θ.one_sub_beta_nonneg
    linarith
  exact div_nonneg hnum.le (mul_nonneg θ.p_nonneg θ.alpha_add_beta_nonneg)

/-- Nonnegativity of `expRateOut θ`. -/
theorem expRateOut_nonneg (θ : HRNParams) : 0 ≤ expRateOut θ := by
  rw [expRateOut_eq_swapInOut]
  exact expRateIn_nonneg θ.swapInOut

/-- Strict positivity of `expRateIn θ` whenever $p > 0$ and $\alpha + \beta > 0$. -/
theorem expRateIn_pos (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta) :
    0 < expRateIn θ := by
  unfold expRateIn
  have hnum : 0 < 1 + θ.deltaIn * (1 - θ.beta) := by
    have := mul_nonneg θ.deltaIn_pos.le θ.one_sub_beta_nonneg
    linarith
  exact div_pos hnum (mul_pos hp hab)

/-- Strict positivity of `expRateOut θ` whenever $p > 0$ and $\beta + \gamma > 0$. -/
theorem expRateOut_pos (θ : HRNParams) (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma) :
    0 < expRateOut θ := by
  rw [expRateOut_eq_swapInOut]
  exact expRateIn_pos θ.swapInOut (by simpa using hp) (by simpa [add_comm] using hbg)

/-- Whenever $p > 0$, $\alpha + \beta > 0$, and $\beta < 1$, the in-degree exponential rate
satisfies $\lambda_{\mathrm{in}} > 1$. -/
theorem one_lt_expRateIn (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta)
    (hβ : θ.beta < 1) : 1 < expRateIn θ := by
  unfold expRateIn
  have hden_pos : 0 < θ.p * (θ.alpha + θ.beta) := mul_pos hp hab
  have hden_le : θ.p * (θ.alpha + θ.beta) ≤ 1 := by
    simpa using mul_le_mul θ.p_le_one θ.alpha_add_beta_le_one θ.alpha_add_beta_nonneg zero_le_one
  have hnum_gt : 1 < 1 + θ.deltaIn * (1 - θ.beta) := by
    linarith [mul_pos θ.deltaIn_pos (θ.one_sub_beta_pos hβ)]
  exact (one_lt_div hden_pos).mpr (hden_le.trans_lt hnum_gt)

/-- Whenever $p > 0$, $\beta + \gamma > 0$, and $\beta < 1$, the out-degree exponential rate
satisfies $\lambda_{\mathrm{out}} > 1$. -/
theorem one_lt_expRateOut (θ : HRNParams) (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma)
    (hβ : θ.beta < 1) : 1 < expRateOut θ := by
  rw [expRateOut_eq_swapInOut]
  exact one_lt_expRateIn θ.swapInOut (by simpa using hp) (by simpa [add_comm] using hbg)
    (by simpa using hβ)

/-- Pure-preferential-attachment form of `expRateIn`:
$$\lambda_{\mathrm{in}} = \frac{1 + (1 - \beta)\tilde{\delta}_{\mathrm{in}}}{\alpha + \beta}.$$ -/
theorem expRateIn_eq_one_add_mul_tildeDeltaIn (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    expRateIn θ = (1 + (1 - θ.beta) * θ.tildeDeltaIn) / (θ.alpha + θ.beta) := by
  have hp_ne : θ.p ≠ 0 := hp.ne'
  have hβ_ne : 1 - θ.beta ≠ 0 := (θ.one_sub_beta_pos hβ).ne'
  have hrel := θ.p_mul_tildeDeltaIn_sub_deltaIn hp hβ
  have hnum : (1 + (1 - θ.beta) * θ.tildeDeltaIn) * θ.p = 1 + θ.deltaIn * (1 - θ.beta) := by
    have hmul : (1 - θ.beta) * (θ.p * (θ.tildeDeltaIn - θ.deltaIn)) =
        (1 - θ.p) * (1 + θ.deltaIn * (1 - θ.beta)) := by
      rw [hrel]
      field_simp [hβ_ne]
    linear_combination hmul
  unfold expRateIn
  rw [← hnum]
  by_cases hab : θ.alpha + θ.beta = 0
  · simp [hab]
  · field_simp [hp_ne, hab]

/-- Excess rate identity
$\lambda_{\mathrm{in}} - 1 = \frac{(1 - \beta)\tilde{\delta}_{\mathrm{in}} + \gamma}
{\alpha + \beta}$. -/
theorem expRateIn_sub_one (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta)
    (hβ : θ.beta < 1) :
    expRateIn θ - 1 = ((1 - θ.beta) * θ.tildeDeltaIn + θ.gamma) / (θ.alpha + θ.beta) := by
  rw [expRateIn_eq_one_add_mul_tildeDeltaIn θ hp hβ]
  have hab_ne : θ.alpha + θ.beta ≠ 0 := hab.ne'
  have hsum : θ.alpha + θ.beta + θ.gamma = 1 := θ.sum_scenarios
  field_simp [hab_ne]
  linarith

/-- Strict positivity of $\tilde{\delta}_{\mathrm{out}}$ for $p > 0$ and $\beta < 1$. -/
theorem tildeDeltaOut_pos (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    0 < θ.tildeDeltaOut := by
  rw [θ.tildeDeltaOut_eq_swapInOut]
  exact θ.swapInOut.tildeDeltaIn_pos (by simpa using hp) (by simpa using hβ)

/-- Stationary in-degree probability $\tilde{\psi}_m^{\mathrm{in}}$ from Equation (8) of
Theorem 3:
$$\tilde{\psi}_m^{\mathrm{in}} = \alpha\,\Prob\bigl(\mathrm{NB}(\tilde{\delta}_{\mathrm{in}},
e^{-T_{\mathrm{in}}}) = m\bigr) + \gamma\,\Prob\bigl(1 + \mathrm{NB}(1 +
\tilde{\delta}_{\mathrm{in}}, e^{-T_{\mathrm{in}}}) = m\bigr).$$ -/
def limitDegreeProbIn (θ : HRNParams) (m : ℕ) : ℝ :=
  θ.alpha * (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {m} +
    θ.gamma * ((expMixedNBMeasure (1 + θ.tildeDeltaIn) (expRateIn θ)).map (· + 1)).real {m}

/-- Stationary out-degree probability $\tilde{\psi}_m^{\mathrm{out}}$ in Theorem 3 (with Scenario 3
birth weight $\gamma$ on the zero-initial-out-degree term and Scenario 1 birth weight $\alpha$ on
the unit-initial-out-degree term, matching edge-reversal duality):
$$\tilde{\psi}_m^{\mathrm{out}} = \gamma\,\Prob\bigl(\mathrm{NB}(\tilde{\delta}_{\mathrm{out}},
e^{-T_{\mathrm{out}}}) = m\bigr) + \alpha\,\Prob\bigl(1 + \mathrm{NB}(1 +
\tilde{\delta}_{\mathrm{out}}, e^{-T_{\mathrm{out}}}) = m\bigr).$$ -/
def limitDegreeProbOut (θ : HRNParams) (m : ℕ) : ℝ :=
  θ.gamma * (expMixedNBMeasure θ.tildeDeltaOut (expRateOut θ)).real {m} +
    θ.alpha * ((expMixedNBMeasure (1 + θ.tildeDeltaOut) (expRateOut θ)).map (· + 1)).real {m}

/-- Verbatim printed right-hand side of Equation (9) (`HRN-arxiv.tex`, lines 502–509), which
places $\alpha$ on the unshifted term and $\gamma$ on the shifted term. -/
def limitDegreeProbOutPrinted (θ : HRNParams) (m : ℕ) : ℝ :=
  θ.alpha * (expMixedNBMeasure θ.tildeDeltaOut (expRateOut θ)).real {m} +
    θ.gamma * ((expMixedNBMeasure (1 + θ.tildeDeltaOut) (expRateOut θ)).map (· + 1)).real {m}

/-- In/out parameter duality `HRNParams.swapInOut` transforms `limitDegreeProbIn` into
`limitDegreeProbOut`. -/
theorem limitDegreeProbOut_eq_swapInOut (θ : HRNParams) (m : ℕ) :
    limitDegreeProbOut θ m = limitDegreeProbIn θ.swapInOut m := by
  simp [limitDegreeProbOut, limitDegreeProbIn, θ.tildeDeltaOut_eq_swapInOut,
    expRateOut_eq_swapInOut]

/-- Evaluating `limitDegreeProbIn` on `θ.swapInOut` gives `limitDegreeProbOut θ`. -/
theorem limitDegreeProbIn_swapInOut (θ : HRNParams) (m : ℕ) :
    limitDegreeProbIn θ.swapInOut m = limitDegreeProbOut θ m :=
  (limitDegreeProbOut_eq_swapInOut θ m).symm

private lemma map_add_one_measureReal_singleton_zero (μ : Measure ℕ) :
    (μ.map (· + 1)).real {0} = 0 := by
  rw [map_measureReal_apply (measurable_add_const 1) (measurableSet_singleton 0)]
  have hpre : (fun k : ℕ => k + 1) ⁻¹' {0} = ∅ := by
    ext k
    simp
  rw [hpre, measureReal_empty]

private lemma map_add_one_measureReal_singleton_succ (μ : Measure ℕ) (m : ℕ) :
    (μ.map (· + 1)).real {m + 1} = μ.real {m} := by
  rw [map_measureReal_apply (measurable_add_const 1) (measurableSet_singleton (m + 1))]
  have hpre : (fun k : ℕ => k + 1) ⁻¹' {m + 1} = {m} := by
    ext k
    simp
  rw [hpre]

@[simp]
theorem limitDegreeProbIn_zero (θ : HRNParams) :
    limitDegreeProbIn θ 0 =
      θ.alpha * (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {0} := by
  simp [limitDegreeProbIn, map_add_one_measureReal_singleton_zero]

@[simp]
theorem limitDegreeProbIn_succ (θ : HRNParams) (m : ℕ) :
    limitDegreeProbIn θ (m + 1) =
      θ.alpha * (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {m + 1} +
        θ.gamma * (expMixedNBMeasure (1 + θ.tildeDeltaIn) (expRateIn θ)).real {m} := by
  simp [limitDegreeProbIn, map_add_one_measureReal_singleton_succ]

@[simp]
theorem limitDegreeProbOut_zero (θ : HRNParams) :
    limitDegreeProbOut θ 0 =
      θ.gamma * (expMixedNBMeasure θ.tildeDeltaOut (expRateOut θ)).real {0} := by
  simp [limitDegreeProbOut, map_add_one_measureReal_singleton_zero]

@[simp]
theorem limitDegreeProbOut_succ (θ : HRNParams) (m : ℕ) :
    limitDegreeProbOut θ (m + 1) =
      θ.gamma * (expMixedNBMeasure θ.tildeDeltaOut (expRateOut θ)).real {m + 1} +
        θ.alpha * (expMixedNBMeasure (1 + θ.tildeDeltaOut) (expRateOut θ)).real {m} := by
  simp [limitDegreeProbOut, map_add_one_measureReal_singleton_succ]

@[simp]
theorem limitDegreeProbOutPrinted_zero (θ : HRNParams) :
    limitDegreeProbOutPrinted θ 0 =
      θ.alpha * (expMixedNBMeasure θ.tildeDeltaOut (expRateOut θ)).real {0} := by
  simp [limitDegreeProbOutPrinted, map_add_one_measureReal_singleton_zero]

@[simp]
theorem limitDegreeProbOutPrinted_succ (θ : HRNParams) (m : ℕ) :
    limitDegreeProbOutPrinted θ (m + 1) =
      θ.alpha * (expMixedNBMeasure θ.tildeDeltaOut (expRateOut θ)).real {m + 1} +
        θ.gamma * (expMixedNBMeasure (1 + θ.tildeDeltaOut) (expRateOut θ)).real {m} := by
  simp [limitDegreeProbOutPrinted, map_add_one_measureReal_singleton_succ]

/-- Closed-form initial stationary in-degree proportion $\tilde{\psi}_0^{\mathrm{in}}$. -/
theorem limitDegreeProbIn_zero_eq (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta)
    (hβ : θ.beta < 1) :
    limitDegreeProbIn θ 0 = θ.alpha * expRateIn θ / (expRateIn θ + θ.tildeDeltaIn) := by
  rw [limitDegreeProbIn_zero,
    expMixedNBMeasure_real_zero (θ.tildeDeltaIn_pos hp hβ) (expRateIn_pos θ hp hab)]
  ring

/-- Closed-form initial stationary out-degree proportion $\tilde{\psi}_0^{\mathrm{out}}$. -/
theorem limitDegreeProbOut_zero_eq (θ : HRNParams) (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma)
    (hβ : θ.beta < 1) :
    limitDegreeProbOut θ 0 = θ.gamma * expRateOut θ / (expRateOut θ + θ.tildeDeltaOut) := by
  rw [limitDegreeProbOut_eq_swapInOut,
    limitDegreeProbIn_zero_eq θ.swapInOut (by simpa using hp) (by simpa [add_comm] using hbg)
      (by simpa using hβ),
    θ.swapInOut_alpha, ← expRateOut_eq_swapInOut, ← θ.tildeDeltaOut_eq_swapInOut]

/-- Closed-form initial value at $m = 0$ of the verbatim printed out-degree formula
`\eqref{eq:psi_out}`. -/
theorem limitDegreeProbOutPrinted_zero_eq (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    limitDegreeProbOutPrinted θ 0 =
      θ.alpha * expRateOut θ / (expRateOut θ + θ.tildeDeltaOut) := by
  rw [limitDegreeProbOutPrinted_zero,
    expMixedNBMeasure_real_zero (tildeDeltaOut_pos θ hp hβ) (expRateOut_pos θ hp hbg)]
  ring

/-- Exact discrepancy at $m = 0$ between the printed out-degree formula (Equation (9)) and
`limitDegreeProbOut`. -/
theorem limitDegreeProbOutPrinted_zero_sub_limitDegreeProbOut_zero (θ : HRNParams)
    (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    limitDegreeProbOutPrinted θ 0 - limitDegreeProbOut θ 0 =
      (θ.alpha - θ.gamma) * expRateOut θ / (expRateOut θ + θ.tildeDeltaOut) := by
  rw [limitDegreeProbOutPrinted_zero_eq θ hp hbg hβ, limitDegreeProbOut_zero_eq θ hp hbg hβ]
  ring

/-- Nonnegativity of `limitDegreeProbIn θ m`. -/
theorem limitDegreeProbIn_nonneg (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta)
    (hβ : θ.beta < 1) (m : ℕ) : 0 ≤ limitDegreeProbIn θ m := by
  have hr := (θ.tildeDeltaIn_pos hp hβ).le
  have hlam := expRateIn_pos θ hp hab
  cases m with
  | zero =>
    rw [limitDegreeProbIn_zero]
    exact mul_nonneg θ.alpha_nonneg (expMixedNBMeasure_real_singleton_nonneg hr hlam 0)
  | succ m =>
    rw [limitDegreeProbIn_succ]
    exact add_nonneg
      (mul_nonneg θ.alpha_nonneg (expMixedNBMeasure_real_singleton_nonneg hr hlam (m + 1)))
      (mul_nonneg θ.gamma_nonneg (expMixedNBMeasure_real_singleton_nonneg (by linarith) hlam m))

/-- Nonnegativity of `limitDegreeProbOut θ m`. -/
theorem limitDegreeProbOut_nonneg (θ : HRNParams) (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma)
    (hβ : θ.beta < 1) (m : ℕ) : 0 ≤ limitDegreeProbOut θ m := by
  rw [limitDegreeProbOut_eq_swapInOut]
  exact limitDegreeProbIn_nonneg θ.swapInOut (by simpa using hp) (by simpa [add_comm] using hbg)
    (by simpa using hβ) m

/-- Nonnegativity of `limitDegreeProbOutPrinted θ m`. -/
theorem limitDegreeProbOutPrinted_nonneg (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) (m : ℕ) :
    0 ≤ limitDegreeProbOutPrinted θ m := by
  have hr := (tildeDeltaOut_pos θ hp hβ).le
  have hlam := expRateOut_pos θ hp hbg
  cases m with
  | zero =>
    rw [limitDegreeProbOutPrinted_zero]
    exact mul_nonneg θ.alpha_nonneg (expMixedNBMeasure_real_singleton_nonneg hr hlam 0)
  | succ m =>
    rw [limitDegreeProbOutPrinted_succ]
    exact add_nonneg
      (mul_nonneg θ.alpha_nonneg (expMixedNBMeasure_real_singleton_nonneg hr hlam (m + 1)))
      (mul_nonneg θ.gamma_nonneg (expMixedNBMeasure_real_singleton_nonneg (by linarith) hlam m))

private lemma hasSum_shift_measureReal_singleton (μ : Measure ℕ)
    (hμ : HasSum (fun m : ℕ => μ.real {m}) 1) :
    HasSum (fun m : ℕ => (μ.map (· + 1)).real {m}) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, map_add_one_measureReal_singleton_zero, sub_zero,
    map_add_one_measureReal_singleton_succ]
  exact hμ

/-- The stationary in-degree proportions sum to $1 - \beta = \alpha + \gamma$. -/
theorem hasSum_limitDegreeProbIn (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta)
    (hβ : θ.beta < 1) :
    HasSum (limitDegreeProbIn θ) (1 - θ.beta) := by
  have hr := (θ.tildeDeltaIn_pos hp hβ).le
  have hlam := expRateIn_pos θ hp hab
  have h0 := (hasSum_expMixedNBMeasure_real_singleton hr hlam).mul_left θ.alpha
  have h1_base := hasSum_expMixedNBMeasure_real_singleton (r := 1 + θ.tildeDeltaIn)
    (by linarith) hlam
  have h1 := (hasSum_shift_measureReal_singleton _ h1_base).mul_left θ.gamma
  have hsum : θ.alpha * 1 + θ.gamma * 1 = 1 - θ.beta := by
    linarith [θ.one_sub_beta_eq]
  have h := h0.add h1
  rw [hsum] at h
  exact h

/-- Total stationary in-degree mass
$\sum_{m=0}^{\infty} \tilde{\psi}_m^{\mathrm{in}} = 1 - \beta$. -/
theorem tsum_limitDegreeProbIn (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta)
    (hβ : θ.beta < 1) :
    ∑' m : ℕ, limitDegreeProbIn θ m = 1 - θ.beta :=
  (hasSum_limitDegreeProbIn θ hp hab hβ).tsum_eq

/-- The stationary out-degree proportions sum to $1 - \beta = \alpha + \gamma$. -/
theorem hasSum_limitDegreeProbOut (θ : HRNParams) (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma)
    (hβ : θ.beta < 1) :
    HasSum (limitDegreeProbOut θ) (1 - θ.beta) := by
  have h := hasSum_limitDegreeProbIn θ.swapInOut (by simpa using hp)
    (by simpa [add_comm] using hbg) (by simpa using hβ)
  rw [θ.swapInOut_beta] at h
  exact h.congr_fun fun m => limitDegreeProbOut_eq_swapInOut θ m

/-- Total stationary out-degree mass
$\sum_{m=0}^{\infty} \tilde{\psi}_m^{\mathrm{out}} = 1 - \beta$. -/
theorem tsum_limitDegreeProbOut (θ : HRNParams) (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma)
    (hβ : θ.beta < 1) :
    ∑' m : ℕ, limitDegreeProbOut θ m = 1 - θ.beta :=
  (hasSum_limitDegreeProbOut θ hp hbg hβ).tsum_eq

/-- The printed out-degree proportions also sum to $1 - \beta = \alpha + \gamma$. -/
theorem hasSum_limitDegreeProbOutPrinted (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    HasSum (limitDegreeProbOutPrinted θ) (1 - θ.beta) := by
  have hr := (tildeDeltaOut_pos θ hp hβ).le
  have hlam := expRateOut_pos θ hp hbg
  have h0 := (hasSum_expMixedNBMeasure_real_singleton hr hlam).mul_left θ.alpha
  have h1_base := hasSum_expMixedNBMeasure_real_singleton (r := 1 + θ.tildeDeltaOut)
    (by linarith) hlam
  have h1 := (hasSum_shift_measureReal_singleton _ h1_base).mul_left θ.gamma
  have hsum : θ.alpha * 1 + θ.gamma * 1 = 1 - θ.beta := by
    linarith [θ.one_sub_beta_eq]
  have h := h0.add h1
  rw [hsum] at h
  exact h

/-- Master-equation recurrence for $\tilde{\psi}_m^{\mathrm{in}}$ across all $m \ge 0$:
$$(m + 1 + \tilde{\delta}_{\mathrm{in}} + \lambda_{\mathrm{in}})\,\tilde{\psi}_{m+1}^{\mathrm{in}}
= (m + \tilde{\delta}_{\mathrm{in}})\,\tilde{\psi}_m^{\mathrm{in}}
+ \gamma\lambda_{\mathrm{in}}\mathbf{1}_{\{m = 0\}}.$$ -/
theorem limitDegreeProbIn_recurrence (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta)
    (hβ : θ.beta < 1) (m : ℕ) :
    ((m : ℝ) + 1 + θ.tildeDeltaIn + expRateIn θ) * limitDegreeProbIn θ (m + 1) =
      ((m : ℝ) + θ.tildeDeltaIn) * limitDegreeProbIn θ m +
        if m = 0 then θ.gamma * expRateIn θ else 0 := by
  have hr : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  have hlam : 0 < expRateIn θ := expRateIn_pos θ hp hab
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, limitDegreeProbIn_succ, limitDegreeProbIn_zero, ↓reduceIte]
    have hrec := expMixedNBMeasure_recurrence hr hlam 0
    simp only [Nat.cast_zero, zero_add] at hrec
    have hzero := expMixedNBMeasure_real_zero (by linarith : 0 < 1 + θ.tildeDeltaIn) hlam
    have h1 : (1 + θ.tildeDeltaIn + expRateIn θ) *
        (expMixedNBMeasure (1 + θ.tildeDeltaIn) (expRateIn θ)).real {0} = expRateIn θ := by
      rw [hzero]
      have hden : expRateIn θ + (1 + θ.tildeDeltaIn) ≠ 0 := by positivity
      field_simp [hden]
      ring
    calc
      (1 + θ.tildeDeltaIn + expRateIn θ) *
          (θ.alpha * (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {1} +
            θ.gamma * (expMixedNBMeasure (1 + θ.tildeDeltaIn) (expRateIn θ)).real {0}) =
          θ.alpha * ((1 + θ.tildeDeltaIn + expRateIn θ) *
            (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {1}) +
          θ.gamma * ((1 + θ.tildeDeltaIn + expRateIn θ) *
            (expMixedNBMeasure (1 + θ.tildeDeltaIn) (expRateIn θ)).real {0}) := by ring
      _ = θ.alpha * (θ.tildeDeltaIn *
            (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {0}) +
          θ.gamma * expRateIn θ := by rw [hrec, h1]
      _ = θ.tildeDeltaIn *
            (θ.alpha * (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {0}) +
          θ.gamma * expRateIn θ := by ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, limitDegreeProbIn_succ]
    have hrec0 := expMixedNBMeasure_recurrence hr hlam (m + 1)
    have hrec1 := expMixedNBMeasure_recurrence (by linarith : 0 < 1 + θ.tildeDeltaIn) hlam m
    have hc1 : (m : ℝ) + 1 + (1 + θ.tildeDeltaIn) + expRateIn θ =
        ((m + 1 : ℕ) : ℝ) + 1 + θ.tildeDeltaIn + expRateIn θ := by
      push_cast
      ring
    have hc2 : (m : ℝ) + (1 + θ.tildeDeltaIn) = ((m + 1 : ℕ) : ℝ) + θ.tildeDeltaIn := by
      push_cast
      ring
    rw [hc1, hc2] at hrec1
    calc
      (((m + 1 : ℕ) : ℝ) + 1 + θ.tildeDeltaIn + expRateIn θ) *
          (θ.alpha * (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {m + 1 + 1} +
            θ.gamma * (expMixedNBMeasure (1 + θ.tildeDeltaIn) (expRateIn θ)).real {m + 1}) =
          θ.alpha * ((((m + 1 : ℕ) : ℝ) + 1 + θ.tildeDeltaIn + expRateIn θ) *
            (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {m + 1 + 1}) +
          θ.gamma * ((((m + 1 : ℕ) : ℝ) + 1 + θ.tildeDeltaIn + expRateIn θ) *
            (expMixedNBMeasure (1 + θ.tildeDeltaIn) (expRateIn θ)).real {m + 1}) := by ring
      _ = θ.alpha * ((((m + 1 : ℕ) : ℝ) + θ.tildeDeltaIn) *
            (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {m + 1}) +
          θ.gamma * ((((m + 1 : ℕ) : ℝ) + θ.tildeDeltaIn) *
            (expMixedNBMeasure (1 + θ.tildeDeltaIn) (expRateIn θ)).real {m}) := by
          rw [hrec0, hrec1]
      _ = (((m + 1 : ℕ) : ℝ) + θ.tildeDeltaIn) *
          (θ.alpha * (expMixedNBMeasure θ.tildeDeltaIn (expRateIn θ)).real {m + 1} +
            θ.gamma * (expMixedNBMeasure (1 + θ.tildeDeltaIn) (expRateIn θ)).real {m}) + 0 := by
          ring

/-- Homogeneous recurrence for $\tilde{\psi}_m^{\mathrm{in}}$ when $1 \le m$. -/
theorem limitDegreeProbIn_recurrence_of_one_le (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1 + θ.tildeDeltaIn + expRateIn θ) * limitDegreeProbIn θ (m + 1) =
      ((m : ℝ) + θ.tildeDeltaIn) * limitDegreeProbIn θ m := by
  rw [limitDegreeProbIn_recurrence θ hp hab hβ m, ite_eq_right (Nat.one_le_iff_ne_zero.mp hm),
    add_zero]

/-- Master-equation recurrence for $\tilde{\psi}_m^{\mathrm{out}}$ across all $m \ge 0$:
$$(m + 1 + \tilde{\delta}_{\mathrm{out}} + \lambda_{\mathrm{out}})
\,\tilde{\psi}_{m+1}^{\mathrm{out}}
= (m + \tilde{\delta}_{\mathrm{out}})\,\tilde{\psi}_m^{\mathrm{out}}
+ \alpha\lambda_{\mathrm{out}}\mathbf{1}_{\{m = 0\}}.$$ -/
theorem limitDegreeProbOut_recurrence (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) (m : ℕ) :
    ((m : ℝ) + 1 + θ.tildeDeltaOut + expRateOut θ) * limitDegreeProbOut θ (m + 1) =
      ((m : ℝ) + θ.tildeDeltaOut) * limitDegreeProbOut θ m +
        if m = 0 then θ.alpha * expRateOut θ else 0 := by
  have h := limitDegreeProbIn_recurrence θ.swapInOut (by simpa using hp)
    (by simpa [add_comm] using hbg) (by simpa using hβ) m
  simpa only [← limitDegreeProbOut_eq_swapInOut, ← θ.tildeDeltaOut_eq_swapInOut,
    ← expRateOut_eq_swapInOut, θ.swapInOut_gamma] using h

/-- Homogeneous recurrence for $\tilde{\psi}_m^{\mathrm{out}}$ when $1 \le m$. -/
theorem limitDegreeProbOut_recurrence_of_one_le (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1 + θ.tildeDeltaOut + expRateOut θ) * limitDegreeProbOut θ (m + 1) =
      ((m : ℝ) + θ.tildeDeltaOut) * limitDegreeProbOut θ m := by
  rw [limitDegreeProbOut_recurrence θ hp hbg hβ m, ite_eq_right (Nat.one_le_iff_ne_zero.mp hm),
    add_zero]

private lemma hasSum_shift_natCast_mul_measureReal_singleton (μ : Measure ℕ) {M : ℝ}
    (h0 : HasSum (fun m : ℕ => μ.real {m}) 1)
    (h1 : HasSum (fun m : ℕ => (m : ℝ) * μ.real {m}) M) :
    HasSum (fun m : ℕ => (m : ℝ) * (μ.map (· + 1)).real {m}) (1 + M) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero,
    map_add_one_measureReal_singleton_succ]
  refine (h0.add h1).congr_fun fun m => ?_
  push_cast
  ring

/-- Mean-degree series $\sum_{m=0}^{\infty} m\,\tilde{\psi}_m^{\mathrm{in}} = 1$. -/
theorem hasSum_natCast_mul_limitDegreeProbIn (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) :
    HasSum (fun m : ℕ => (m : ℝ) * limitDegreeProbIn θ m) 1 := by
  have hr : 0 ≤ θ.tildeDeltaIn := (θ.tildeDeltaIn_pos hp hβ).le
  have hlam : 1 < expRateIn θ := one_lt_expRateIn θ hp hab hβ
  have hlam0 : 0 < expRateIn θ := zero_lt_one.trans hlam
  have hs0 := (hasSum_expMixedNBMeasure_natCast_mul hr hlam).mul_left θ.alpha
  have hs1_base := hasSum_expMixedNBMeasure_natCast_mul (r := 1 + θ.tildeDeltaIn)
    (by linarith) hlam
  have hs1 := (hasSum_shift_natCast_mul_measureReal_singleton _
    (hasSum_expMixedNBMeasure_real_singleton (r := 1 + θ.tildeDeltaIn) (by linarith) hlam0)
    hs1_base).mul_left θ.gamma
  have hval : θ.alpha * (θ.tildeDeltaIn / (expRateIn θ - 1)) +
      θ.gamma * (1 + (1 + θ.tildeDeltaIn) / (expRateIn θ - 1)) = 1 := by
    have hsub := expRateIn_sub_one θ hp hab hβ
    have hden_pos : 0 < (1 - θ.beta) * θ.tildeDeltaIn + θ.gamma := by
      have : 0 < (1 - θ.beta) * θ.tildeDeltaIn :=
        mul_pos (θ.one_sub_beta_pos hβ) (θ.tildeDeltaIn_pos hp hβ)
      linarith [θ.gamma_nonneg]
    set D : ℝ := (1 - θ.beta) * θ.tildeDeltaIn + θ.gamma
    have hD : D ≠ 0 := hden_pos.ne'
    rw [hsub]
    change θ.alpha * (θ.tildeDeltaIn / (D / (θ.alpha + θ.beta))) +
      θ.gamma * (1 + (1 + θ.tildeDeltaIn) / (D / (θ.alpha + θ.beta))) = 1
    rw [div_div_eq_mul_div, div_div_eq_mul_div]
    apply mul_right_cancel₀ hD
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hD, mul_assoc, add_mul, one_mul,
      div_mul_cancel₀ _ hD]
    dsimp only [D]
    linear_combination (θ.tildeDeltaIn * (θ.alpha + 1) + θ.gamma) * θ.sum_scenarios
  have h := hs0.add hs1
  rw [hval] at h
  refine h.congr_fun fun m => ?_
  simp only [limitDegreeProbIn]
  ring

/-- Stationary mean in-degree $\sum_{m=0}^{\infty} m\,\tilde{\psi}_m^{\mathrm{in}} = 1$. -/
theorem tsum_natCast_mul_limitDegreeProbIn (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) :
    ∑' m : ℕ, (m : ℝ) * limitDegreeProbIn θ m = 1 :=
  (hasSum_natCast_mul_limitDegreeProbIn θ hp hab hβ).tsum_eq

/-- Mean-degree series $\sum_{m=0}^{\infty} m\,\tilde{\psi}_m^{\mathrm{out}} = 1$. -/
theorem hasSum_natCast_mul_limitDegreeProbOut (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    HasSum (fun m : ℕ => (m : ℝ) * limitDegreeProbOut θ m) 1 := by
  have h := hasSum_natCast_mul_limitDegreeProbIn θ.swapInOut (by simpa using hp)
    (by simpa [add_comm] using hbg) (by simpa using hβ)
  exact h.congr_fun fun m => by rw [limitDegreeProbOut_eq_swapInOut]

/-- Stationary mean out-degree $\sum_{m=0}^{\infty} m\,\tilde{\psi}_m^{\mathrm{out}} = 1$. -/
theorem tsum_natCast_mul_limitDegreeProbOut (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    ∑' m : ℕ, (m : ℝ) * limitDegreeProbOut θ m = 1 :=
  (hasSum_natCast_mul_limitDegreeProbOut θ hp hbg hβ).tsum_eq

/-- First moment of the verbatim printed formula `limitDegreeProbOutPrinted`, showing that it
deviates from the unit handshaking mean $1$ by $(\gamma - \alpha)\lambda_{\mathrm{out}} /
(\lambda_{\mathrm{out}} - 1)$ whenever $\alpha \ne \gamma$. -/
theorem tsum_natCast_mul_limitDegreeProbOutPrinted (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    ∑' m : ℕ, (m : ℝ) * limitDegreeProbOutPrinted θ m =
      1 + (θ.gamma - θ.alpha) * expRateOut θ / (expRateOut θ - 1) := by
  have hr : 0 ≤ θ.tildeDeltaOut := (tildeDeltaOut_pos θ hp hβ).le
  have hlam : 1 < expRateOut θ := one_lt_expRateOut θ hp hbg hβ
  have hlam0 : 0 < expRateOut θ := zero_lt_one.trans hlam
  have hs0 := (hasSum_expMixedNBMeasure_natCast_mul hr hlam).mul_left θ.alpha
  have hs1_base := hasSum_expMixedNBMeasure_natCast_mul (r := 1 + θ.tildeDeltaOut)
    (by linarith) hlam
  have hs1 := (hasSum_shift_natCast_mul_measureReal_singleton _
    (hasSum_expMixedNBMeasure_real_singleton (r := 1 + θ.tildeDeltaOut) (by linarith) hlam0)
    hs1_base).mul_left θ.gamma
  have hsum : HasSum (fun m : ℕ => (m : ℝ) * limitDegreeProbOutPrinted θ m)
      (θ.alpha * (θ.tildeDeltaOut / (expRateOut θ - 1)) +
        θ.gamma * (1 + (1 + θ.tildeDeltaOut) / (expRateOut θ - 1))) := by
    refine (hs0.add hs1).congr_fun fun m => ?_
    simp only [limitDegreeProbOutPrinted]
    ring
  rw [hsum.tsum_eq]
  have hsub_swap := expRateIn_sub_one θ.swapInOut (by simpa using hp)
    (by simpa [add_comm] using hbg) (by simpa using hβ)
  simp only [← expRateOut_eq_swapInOut, ← θ.tildeDeltaOut_eq_swapInOut,
    θ.swapInOut_beta, θ.swapInOut_gamma, θ.swapInOut_alpha] at hsub_swap
  have hlam_eq : expRateOut θ =
      ((1 - θ.beta) * θ.tildeDeltaOut + θ.alpha) / (θ.gamma + θ.beta) + 1 := by
    linarith [hsub_swap]
  have hlam_ne : expRateOut θ - 1 ≠ 0 := (sub_pos.mpr hlam).ne'
  have hden_pos : 0 < (1 - θ.beta) * θ.tildeDeltaOut + θ.alpha := by
    have : 0 < (1 - θ.beta) * θ.tildeDeltaOut :=
      mul_pos (θ.one_sub_beta_pos hβ) (tildeDeltaOut_pos θ hp hβ)
    linarith [θ.alpha_nonneg]
  have hden_ne : (1 - θ.beta) * θ.tildeDeltaOut + θ.alpha ≠ 0 := hden_pos.ne'
  have hgb_ne : θ.gamma + θ.beta ≠ 0 := by linarith
  have hid : θ.gamma * (expRateOut θ - 1) + (θ.alpha + θ.gamma) * θ.tildeDeltaOut + θ.gamma =
      (expRateOut θ - 1) + (θ.gamma - θ.alpha) * expRateOut θ := by
    rw [hsub_swap, hlam_eq]
    field_simp [hden_ne, hgb_ne]
    linear_combination (θ.tildeDeltaOut * (θ.gamma + 1) + θ.alpha) * θ.sum_scenarios
  calc
    θ.alpha * (θ.tildeDeltaOut / (expRateOut θ - 1)) +
        θ.gamma * (1 + (1 + θ.tildeDeltaOut) / (expRateOut θ - 1)) =
      (θ.gamma * (expRateOut θ - 1) + (θ.alpha + θ.gamma) * θ.tildeDeltaOut + θ.gamma) /
        (expRateOut θ - 1) := by
      field_simp [hlam_ne]
      ring
    _ = ((expRateOut θ - 1) + (θ.gamma - θ.alpha) * expRateOut θ) / (expRateOut θ - 1) := by
      rw [hid]
    _ = 1 + (θ.gamma - θ.alpha) * expRateOut θ / (expRateOut θ - 1) := by
      field_simp [hlam_ne]

/-- Table 1 simulation configuration $(\alpha, \beta, \gamma, p, \delta_{\mathrm{in}},
\delta_{\mathrm{out}}) = (0.8, 0.1, 0.1, 0.8, 1.3, 0.7)$ (`HRN-arxiv.tex`,
lines 874–877 and 917). -/
def table1Config2 : HRNParams where
  alpha := 4 / 5; beta := 1 / 10; gamma := 1 / 10
  p := 4 / 5; deltaIn := 13 / 10; deltaOut := 7 / 10
  alpha_nonneg := by norm_num
  beta_nonneg := by norm_num
  gamma_nonneg := by norm_num
  sum_scenarios := by norm_num
  p_nonneg := by norm_num
  p_le_one := by norm_num
  deltaIn_pos := by norm_num
  deltaOut_pos := by norm_num

@[simp] theorem table1Config2_alpha : table1Config2.alpha = 4 / 5 := by rfl
@[simp] theorem table1Config2_beta : table1Config2.beta = 1 / 10 := by rfl
@[simp] theorem table1Config2_gamma : table1Config2.gamma = 1 / 10 := by rfl
@[simp] theorem table1Config2_p : table1Config2.p = 4 / 5 := by rfl
@[simp] theorem table1Config2_deltaIn : table1Config2.deltaIn = 13 / 10 := by rfl
@[simp] theorem table1Config2_deltaOut : table1Config2.deltaOut = 7 / 10 := by rfl

/-- Whenever $\alpha \ne \gamma$, $p > 0$, $\beta + \gamma > 0$, and $\beta < 1$, the printed
out-degree proportion $\tilde{\psi}_{0,\mathrm{printed}}^{\mathrm{out}}$ strictly differs from
the true stationary probability $\tilde{\psi}_0^{\mathrm{out}}$. -/
theorem limitDegreeProbOutPrinted_zero_ne_limitDegreeProbOut_zero (θ : HRNParams)
    (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) (hne : θ.alpha ≠ θ.gamma) :
    limitDegreeProbOutPrinted θ 0 ≠ limitDegreeProbOut θ 0 := by
  intro heq
  have hdiff := limitDegreeProbOutPrinted_zero_sub_limitDegreeProbOut_zero θ hp hbg hβ
  rw [heq, sub_self] at hdiff
  have hnum_ne : (θ.alpha - θ.gamma) * expRateOut θ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hne) (expRateOut_pos θ hp hbg).ne'
  have hden_ne : expRateOut θ + θ.tildeDeltaOut ≠ 0 :=
    (add_pos (expRateOut_pos θ hp hbg) (tildeDeltaOut_pos θ hp hβ)).ne'
  exact div_ne_zero hnum_ne hden_ne hdiff.symm

/-- Whenever $\alpha \ne \gamma$, $p > 0$, $\beta + \gamma > 0$, and $\beta < 1$, the printed
out-degree formula (Equation (9)) fails the unit-mean handshaking constraint
$\sum_{m=0}^{\infty} m\,\tilde{\psi}_{m,\mathrm{printed}}^{\mathrm{out}} = 1$. -/
theorem tsum_natCast_mul_limitDegreeProbOutPrinted_ne_one (θ : HRNParams)
    (hp : 0 < θ.p) (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) (hne : θ.alpha ≠ θ.gamma) :
    ∑' m : ℕ, (m : ℝ) * limitDegreeProbOutPrinted θ m ≠ 1 := by
  rw [tsum_natCast_mul_limitDegreeProbOutPrinted θ hp hbg hβ]
  have hlam : 1 < expRateOut θ := one_lt_expRateOut θ hp hbg hβ
  have hnum_ne : (θ.gamma - θ.alpha) * expRateOut θ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hne.symm) (zero_lt_one.trans hlam).ne'
  have hden_ne : expRateOut θ - 1 ≠ 0 := (sub_pos.mpr hlam).ne'
  intro heq
  exact div_ne_zero hnum_ne hden_ne (by linarith)

/-- Concrete discrepancy witness on the Table 1 configuration `table1Config2` ($\alpha = 0.8$,
$\beta = 0.1$, $\gamma = 0.1$, $p = 0.8$, $\delta_{\mathrm{in}} = 1.3$,
$\delta_{\mathrm{out}} = 0.7$): the verbatim printed out-degree formula disagrees at $m = 0$
and violates the unit-mean identity. -/
theorem limitDegreeProbOutPrinted_table1Config2_ne :
    limitDegreeProbOutPrinted table1Config2 0 ≠ limitDegreeProbOut table1Config2 0 ∧
      ∑' m : ℕ, (m : ℝ) * limitDegreeProbOutPrinted table1Config2 m ≠ 1 := by
  have hp : 0 < table1Config2.p := by rw [table1Config2_p]; norm_num
  have hbg : 0 < table1Config2.beta + table1Config2.gamma := by
    rw [table1Config2_beta, table1Config2_gamma]; norm_num
  have hβ : table1Config2.beta < 1 := by rw [table1Config2_beta]; norm_num
  have hne : table1Config2.alpha ≠ table1Config2.gamma := by
    rw [table1Config2_alpha, table1Config2_gamma]; norm_num
  exact ⟨limitDegreeProbOutPrinted_zero_ne_limitDegreeProbOut_zero table1Config2 hp hbg hβ hne,
    tsum_natCast_mul_limitDegreeProbOutPrinted_ne_one table1Config2 hp hbg hβ hne⟩

/-! ### Pure Preferential-Attachment Correspondence (`HRN-arxiv.tex`, lines 513–526) -/

/-- Effective pure preferential-attachment parameter tuple $(\alpha, \beta, \gamma, 1,
\tilde{\delta}_{\mathrm{in}}, \tilde{\delta}_{\mathrm{out}})$ associated with `θ` when
$p > 0$ and $\beta < 1$. -/
def purePAParams (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) : HRNParams where
  alpha := θ.alpha
  beta := θ.beta
  gamma := θ.gamma
  p := 1
  deltaIn := θ.tildeDeltaIn
  deltaOut := θ.tildeDeltaOut
  alpha_nonneg := θ.alpha_nonneg
  beta_nonneg := θ.beta_nonneg
  gamma_nonneg := θ.gamma_nonneg
  sum_scenarios := θ.sum_scenarios
  p_nonneg := zero_le_one
  p_le_one := le_rfl
  deltaIn_pos := θ.tildeDeltaIn_pos hp hβ
  deltaOut_pos := tildeDeltaOut_pos θ hp hβ

@[simp]
theorem purePAParams_alpha (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    (purePAParams θ hp hβ).alpha = θ.alpha := (rfl)

@[simp]
theorem purePAParams_beta (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    (purePAParams θ hp hβ).beta = θ.beta := (rfl)

@[simp]
theorem purePAParams_gamma (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    (purePAParams θ hp hβ).gamma = θ.gamma := (rfl)

@[simp]
theorem purePAParams_p (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    (purePAParams θ hp hβ).p = 1 := (rfl)

@[simp]
theorem purePAParams_deltaIn (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    (purePAParams θ hp hβ).deltaIn = θ.tildeDeltaIn := (rfl)

@[simp]
theorem purePAParams_deltaOut (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    (purePAParams θ hp hβ).deltaOut = θ.tildeDeltaOut := (rfl)

@[simp]
theorem purePAParams_tildeDeltaIn (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    (purePAParams θ hp hβ).tildeDeltaIn = θ.tildeDeltaIn := by
  rw [HRNParams.tildeDeltaIn_def]; simp

@[simp]
theorem purePAParams_tildeDeltaOut (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    (purePAParams θ hp hβ).tildeDeltaOut = θ.tildeDeltaOut := by
  rw [HRNParams.tildeDeltaOut_def]; simp

theorem purePAParams_swapInOut (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    (purePAParams θ hp hβ).swapInOut =
      purePAParams θ.swapInOut (by simpa using hp) (by simpa using hβ) := by
  ext <;> simp [θ.tildeDeltaOut_eq_swapInOut, θ.swapInOut.tildeDeltaOut_eq_swapInOut]

theorem purePAParams_expRateIn (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    expRateIn (purePAParams θ hp hβ) = expRateIn θ := by
  rw [expRateIn, purePAParams_deltaIn, purePAParams_beta, purePAParams_p,
    purePAParams_alpha, one_mul, mul_comm θ.tildeDeltaIn (1 - θ.beta),
    expRateIn_eq_one_add_mul_tildeDeltaIn θ hp hβ]

theorem purePAParams_expRateOut (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    expRateOut (purePAParams θ hp hβ) = expRateOut θ := by
  rw [expRateOut_eq_swapInOut, purePAParams_swapInOut, purePAParams_expRateIn,
    ← expRateOut_eq_swapInOut]

/-- The limiting in-degree proportions of `θ` coincide with those of the pure PA parameter
tuple `purePAParams θ hp hβ` (`HRN-arxiv.tex`, lines 513–521). -/
theorem limitDegreeProbIn_purePAParams (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (m : ℕ) :
    limitDegreeProbIn (purePAParams θ hp hβ) m = limitDegreeProbIn θ m := by
  simp [limitDegreeProbIn, purePAParams_tildeDeltaIn, purePAParams_expRateIn]

/-- The limiting out-degree proportions of `θ` coincide with those of the pure PA parameter
tuple `purePAParams θ hp hβ` (`HRN-arxiv.tex`, lines 513–521). -/
theorem limitDegreeProbOut_purePAParams (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (m : ℕ) :
    limitDegreeProbOut (purePAParams θ hp hβ) m = limitDegreeProbOut θ m := by
  simp [limitDegreeProbOut, purePAParams_tildeDeltaOut, purePAParams_expRateOut]

private theorem inAttachProb_eq_purePA_of_beta_zero {θ : HRNParams} (hp : 0 < θ.p)
    (hβ : θ.beta = 0) {s : HRNState} (hVE : s.vertexCount = s.edges.length) (i : ℕ) :
    inAttachProb θ s i = inAttachProb (purePAParams θ hp (by rw [hβ]; norm_num)) s i := by
  have hv_ne : (s.vertexCount : ℝ) ≠ 0 := (Nat.cast_pos.mpr s.vertexCount_pos).ne'
  have hp_ne : θ.p ≠ 0 := hp.ne'
  have h1d : 1 + θ.deltaIn ≠ 0 := by linarith [θ.deltaIn_pos]
  have hVE_r : (s.edges.length : ℝ) = (s.vertexCount : ℝ) := by exact_mod_cast hVE.symm
  rw [inAttachProb_eq, inAttachProb_eq, hVE_r]
  simp only [purePAParams_p, purePAParams_deltaIn, one_mul, sub_self, zero_mul, add_zero]
  rw [θ.tildeDeltaIn_def, hβ, sub_zero, mul_one]
  have hden1 : (s.vertexCount : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) =
      (1 + θ.deltaIn) * (s.vertexCount : ℝ) := by ring
  have hden2 : (s.vertexCount : ℝ) +
      (θ.deltaIn / θ.p + (1 - θ.p) / θ.p) * (s.vertexCount : ℝ) =
      ((1 + θ.deltaIn) * (s.vertexCount : ℝ)) / θ.p := by
    field_simp [hp_ne]; ring
  rw [hden1, hden2]
  field_simp [hv_ne, hp_ne, h1d]
  ring

private theorem outAttachProb_eq_purePA_of_beta_zero {θ : HRNParams} (hp : 0 < θ.p)
    (hβ : θ.beta = 0) {s : HRNState} (hVE : s.vertexCount = s.edges.length) (j : ℕ) :
    outAttachProb θ s j = outAttachProb (purePAParams θ hp (by rw [hβ]; norm_num)) s j := by
  have h1 := inAttachProb_reverse θ.swapInOut s j
  rw [θ.swapInOut_swapInOut] at h1
  have h2 := inAttachProb_reverse (purePAParams θ hp (by rw [hβ]; norm_num)).swapInOut s j
  rw [(purePAParams θ hp (by rw [hβ]; norm_num)).swapInOut_swapInOut] at h2
  rw [← h1, ← h2, purePAParams_swapInOut]
  exact inAttachProb_eq_purePA_of_beta_zero (θ := θ.swapInOut) (by simpa using hp)
    (by simpa using hβ) (by simpa [HRNState.edges_length_reverse] using hVE) j

private theorem hrnKernel_singleton_eq_purePA_of_beta_zero {θ : HRNParams} (hp : 0 < θ.p)
    (hβ : θ.beta = 0) {s s' : HRNState} (hVE : s.vertexCount = s.edges.length) :
    hrnKernel θ s {s'} =
        hrnKernel (purePAParams θ hp (by rw [hβ]; norm_num)) s {s'} ∧
      (hrnKernel θ s {s'} ≠ 0 → s'.vertexCount = s'.edges.length) := by
  let θ' := purePAParams θ hp (by rw [hβ]; norm_num)
  by_cases hex : ∃ c : StepChoice s, s' = applyStep s c
  · obtain ⟨c, rfl⟩ := hex
    have hk1 : hrnKernel θ s {applyStep s c} = (stepWeight θ s c : ℝ≥0∞) := by
      rw [hrnKernel_apply, ← Kernel.ofPMF_apply, Kernel.ofPMF_apply_singleton,
        hrnStepPMF_applyStep]
    have hk2 : hrnKernel θ' s {applyStep s c} = (stepWeight θ' s c : ℝ≥0∞) := by
      rw [hrnKernel_apply, ← Kernel.ofPMF_apply, Kernel.ofPMF_apply_singleton,
        hrnStepPMF_applyStep]
    rw [hk1, hk2]
    cases c with
    | sc1 i =>
      refine ⟨?_, fun _ => by simp [hVE]⟩
      congr 1; apply NNReal.coe_injective
      simp [θ', inAttachProb_eq_purePA_of_beta_zero hp hβ hVE i.1]
    | sc2 j i =>
      have h0 : (stepWeight θ s (.sc2 j i) : ℝ≥0∞) = 0 := by
        have : (stepWeight θ s (.sc2 j i) : ℝ) = 0 := by simp [hβ]
        exact_mod_cast this
      have h0' : (stepWeight θ' s (.sc2 j i) : ℝ≥0∞) = 0 := by
        have : (stepWeight θ' s (.sc2 j i) : ℝ) = 0 := by simp [θ', hβ]
        exact_mod_cast this
      exact ⟨h0.trans h0'.symm, fun h => False.elim (h h0)⟩
    | sc3 j =>
      refine ⟨?_, fun _ => by simp [hVE]⟩
      congr 1; apply NNReal.coe_injective
      simp [θ', outAttachProb_eq_purePA_of_beta_zero hp hβ hVE j.1]
  · push Not at hex
    have hzero : ∀ ϑ : HRNParams, hrnKernel ϑ s {s'} = 0 := by
      intro ϑ
      rw [hrnKernel_apply, ← Kernel.ofPMF_apply, Kernel.ofPMF_apply_singleton, hrnStepPMF_def,
        PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun c _ => by simp [hex c]
    exact ⟨(hzero θ).trans (hzero θ').symm, fun h => False.elim (h (hzero θ))⟩

private theorem prefixWeight_eq_purePA_of_beta_zero {θ : HRNParams} (hp : 0 < θ.p)
    (hβ : θ.beta = 0) (n : ℕ) (w : Fin (n + 1) → HRNState) :
    (Measure.dirac hrnInitialState {w 0} *
        ∏ i : Fin n, hrnKernel θ (w i.castSucc) {w i.succ} =
      Measure.dirac hrnInitialState {w 0} *
        ∏ i : Fin n,
          hrnKernel (purePAParams θ hp (by rw [hβ]; norm_num)) (w i.castSucc) {w i.succ}) ∧
    (Measure.dirac hrnInitialState {w 0} *
        ∏ i : Fin n, hrnKernel θ (w i.castSucc) {w i.succ} ≠ 0 →
      (w ⟨n, Nat.lt_succ_self n⟩).vertexCount = (w ⟨n, Nat.lt_succ_self n⟩).edges.length) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun h => ?_⟩
    simp only [Fin.prod_univ_zero, mul_one] at h
    have hw0 : w 0 = hrnInitialState := by
      by_contra hne
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [Ne.symm hne])] at h
      exact h rfl
    change (w 0).vertexCount = (w 0).edges.length
    rw [hw0]; simp
  | succ n ih =>
    let w' : Fin (n + 1) → HRNState := fun i => w i.castSucc
    obtain ⟨heq', hve'⟩ := ih w'
    have hprod : ∀ ϑ : HRNParams,
        Measure.dirac hrnInitialState {w 0} *
          ∏ i : Fin (n + 1), hrnKernel ϑ (w i.castSucc) {w i.succ} =
        (Measure.dirac hrnInitialState {w' 0} *
          ∏ i : Fin n, hrnKernel ϑ (w' i.castSucc) {w' i.succ}) *
          hrnKernel ϑ (w (Fin.last n).castSucc) {w (Fin.last n).succ} := by
      intro ϑ
      rw [Fin.prod_univ_castSucc, mul_assoc]
      rfl
    rw [hprod θ, hprod (purePAParams θ hp (by rw [hβ]; norm_num))]
    by_cases h0 : Measure.dirac hrnInitialState {w' 0} *
        ∏ i : Fin n, hrnKernel θ (w' i.castSucc) {w' i.succ} = 0
    · have h0' : Measure.dirac hrnInitialState {w' 0} *
          ∏ i : Fin n,
            hrnKernel (purePAParams θ hp (by rw [hβ]; norm_num))
              (w' i.castSucc) {w' i.succ} = 0 := heq'.symm.trans h0
      rw [h0, h0', zero_mul, zero_mul]
      exact ⟨rfl, fun h => False.elim (h rfl)⟩
    · have hVE_last : (w (Fin.last n).castSucc).vertexCount =
          (w (Fin.last n).castSucc).edges.length := hve' h0
      obtain ⟨hk_eq, hk_ve⟩ :=
        hrnKernel_singleton_eq_purePA_of_beta_zero hp hβ hVE_last (s' := w (Fin.last n).succ)
      rw [heq', hk_eq]
      refine ⟨rfl, fun h => ?_⟩
      have hne_step : hrnKernel θ (w (Fin.last n).castSucc) {w (Fin.last n).succ} ≠ 0 := by
        intro hz
        rw [← hk_eq, hz, mul_zero] at h
        exact h rfl
      exact hk_ve hne_step

/-- When $\beta = 0$ and $p > 0$, the HRN Markov chain path law `hrnPathLaw θ` coincides
identically with the pure preferential-attachment HRN path law
`hrnPathLaw (purePAParams θ hp (by rw [hβ]; norm_num))` (`HRN-arxiv.tex`, lines 522–526). -/
theorem hrnPathLaw_eq_purePAParams_of_beta_zero (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta = 0) :
    hrnPathLaw θ = hrnPathLaw (purePAParams θ hp (by rw [hβ]; norm_num)) := by
  let θ' := purePAParams θ hp (by rw [hβ]; norm_num)
  have hlaw : HasLaw (fun (ω : ℕ → HRNState) (n : ℕ) => ω n)
      (hrnPathLaw θ') (hrnPathLaw θ) := by
    rw [hrnPathLaw_def θ',
      TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
        (Measure.dirac hrnInitialState) (hrnKernel θ')
        (X := fun n (ω : ℕ → HRNState) => ω n) (μ := hrnPathLaw θ)
        (fun n => (measurable_pi_apply n).aemeasurable)]
    intro n w
    rw [hrnPathLaw_def θ, Measure.markovChainLaw_prefixLaw_singleton]
    exact (prefixWeight_eq_purePA_of_beta_zero hp hβ n w).1
  have hmap : (hrnPathLaw θ).map (fun (ω : ℕ → HRNState) (n : ℕ) => ω n) = hrnPathLaw θ :=
    Measure.map_id
  rw [← hmap]
  exact hlaw.map_eq

end

end Papers.arxiv_2101_04611
