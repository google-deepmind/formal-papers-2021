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

public import Papers.arxiv_2106_08810.Model
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Nakagami.Basic

import PaperLib.Combinatorics.Enumerative.LahBell
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Channel SNR Distributions, Measure Bridges, and Multinomial Preliminaries

This module proves single-hop and dual-hop $\kappa$-$\mu$ shadowed fading SNR distribution
identities, classical special-case reductions and canonical measure bridges, and the Erlang-tail
and multinomial-partition expansions supporting order-statistic density series.

## Main declarations

* `kappaMuAlpha1_pos`, `kappaMuRate_pos`, `kappaMuAlpha3_nonneg`, `kappaMuSeriesCoeff_nonneg`:
  positivity and nonnegativity of the $\kappa$-$\mu$ shadowed fading series parameters.
* `kappaMuShadowedPDFHypergeom_eq_kappaMuShadowedPDF`, `kappaMuShadowedPDF_nonneg`,
  `summable_kappaMuNormalizedWeight`, `tsum_kappaMuNormalizedWeight_eq_one`,
  `integral_Ioi_kappaMuShadowedPDF_eq_one`: equivalence between the confluent hypergeometric and
  Gamma-exponential series representations of the single-hop SNR PDF, nonnegativity, and unit
  normalization on $(0, \infty)$.
* `kappaMuShadowedPDFHypergeom_zero_kappa`, `kappaMuShadowedPDFHypergeom_rayleigh`,
  `kappaMuShadowedPDFHypergeom_oneSidedGaussian`, `kappaMuShadowedPDFHypergeom_shadowedRician`,
  `ricianSnrPDF_zero_kappa`, `nakagamiSnrPDF_eq_gammaPDFReal`,
  `rayleighSnrPDF_eq_exponentialPDFReal`, `oneSidedGaussianSnrPDF_eq_gammaPDFReal`,
  `integral_Iic_nakagamiSnrPDF_eq_cdf_nakagamiMeasure_sq`,
  `integral_Iic_rayleighSnrPDF_eq_cdf_expMeasure`,
  `integral_Iic_oneSidedGaussianSnrPDF_eq_cdf_gammaMeasure`,
  `tendsto_kappaMuShadowedPDFHypergeom_atTop_nakagamiSnrPDF`,
  `tendsto_kappaMuShadowedPDFHypergeom_atTop_rayleighSnrPDF`,
  `tendsto_kappaMuShadowedPDFHypergeom_atTop_oneSidedGaussianSnrPDF`: classical Nakagami-$m$,
  Rayleigh, one-sided Gaussian, shadowed Rician, and Rician-$K$ reductions, canonical
  Mathlib/TauCeti measure bridges, and Table 1 $m \to \infty$ limits.
* `integral_Ioi_kappaMuShadowedPDF_eq_ccdf`, `hasDerivAt_kappaMuCCDFSeries`,
  `continuous_kappaMuCCDFSeries`, `tendsto_kappaMuCCDFSeries_atTop_zero`, `dualHopCDF_zero`,
  `tendsto_dualHopCDF_atTop_one`, `bestRelayCDF_zero`, `tendsto_bestRelayCDF_atTop_one`,
  `dualHopCDF_eq_tsum`, `dualHopPDF_eq_tsum`, `hasDerivAt_dualHopCDF`, `hasDerivAt_bestRelayCDF`:
  tail integration to the upper incomplete Gamma CCDF series, asymptotics, double-series
  expansions (Eqs. (15)–(18)), and differentiation of the single-hop CCDF, dual-hop
  CDF, and best-relay CDF.
* `kappaMuCCDFTerm_eq_erlang`, `summable_kappaMuPDFTerm`, `hasSum_multinomialPartition`: finite
  Erlang expansion of upper incomplete Gamma terms, summability of single-hop PDF series terms, and
  Finsupp multinomial partition summation for order-statistic powers.
* `dualHopPDFRaw`, `dualHopPDFRaw_ne_dualHopPDF`: concrete counterexample demonstrating the
  uncancelled rate-power factors in Eqs. (16) and (18).

## Source correspondence

* `main.tex` (`arXiv:2106.08810v2`, Section II):
  - Table 1 and Eqs. (4)–(7): single-hop PDF
    equivalence, normalization, canonical distribution bridges, and classical special cases.
  - Eqs. (8)–(18): single-hop CCDF tail integrals and dual-hop CDF/PDF
    series expansions and differentiation.
  - Eqs. (19)–(27): best-relay selection CDF/PDF differentiation.
  - Eqs. (31)–(33) and (38)–(40): supporting Erlang-tail
    (`kappaMuCCDFTerm_eq_erlang`) and multinomial-power (`hasSum_multinomialPartition`) lemmas.

## Formalization notes

* In `main.tex` (`arXiv:2106.08810v2`), Eq. (16)
  (lines 238–246) and Eq. (18) (lines 259–267) keep $\mathcal{A}_2^{-\mu_a - s_2}$ in
  $\lambda_{e_4}$ (resp. $\lambda_{e_6}$) and $\mathcal{B}_2^{-G_Q\mu_b - e_5}$ in $\lambda_{e_5}$
  (resp. $\mathcal{C}_2^{-G_W\mu_c - e_7}$ in $\lambda_{e_7}$), omitting the cancellation of the
  rate powers produced by differentiating the upper incomplete Gamma factors;
  `dualHopPDFRaw_ne_dualHopPDF` exhibits a concrete unit-parameter counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_08810

/-! ### Single-Hop $\kappa$-$\mu$ Shadowed Fading PDF and Classical Special Cases -/

/-- Strict positivity of the leading normalization constant `kappaMuAlpha1` for positive shape
parameters and nonnegative `κ`. -/
theorem kappaMuAlpha1_pos {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m) (hsnr : 0 < avgSnr)
    (hκ : 0 ≤ κ) : 0 < kappaMuAlpha1 κ μ m avgSnr := by
  rw [kappaMuAlpha1_apply]
  have h1 : 0 < 1 + κ := by linarith
  have h2 : 0 < μ * κ + m := by positivity
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hμ μ) (Real.rpow_pos_of_pos hm m))
      (Real.rpow_pos_of_pos h1 μ))
    (mul_pos (mul_pos (Real.Gamma_pos_of_pos hμ) (Real.rpow_pos_of_pos hsnr μ))
      (Real.rpow_pos_of_pos h2 m))

/-- Strict positivity of the exponential decay rate `kappaMuRate` for positive `μ`, `avgSnr`, and
nonnegative `κ`. -/
theorem kappaMuRate_pos {κ μ avgSnr : ℝ} (hμ : 0 < μ) (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) :
    0 < kappaMuRate κ μ avgSnr := by
  rw [kappaMuRate_apply]
  have h1 : 0 < 1 + κ := by linarith
  positivity

/-- Nonnegativity of the hypergeometric scale `kappaMuAlpha3` for positive `μ`, `m`, `avgSnr` and
nonnegative `κ`. -/
theorem kappaMuAlpha3_nonneg {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m) (hsnr : 0 < avgSnr)
    (hκ : 0 ≤ κ) : 0 ≤ kappaMuAlpha3 κ μ m avgSnr := by
  rw [kappaMuAlpha3_apply]
  have h1 : 0 < 1 + κ := by linarith
  have h2 : 0 < μ * κ + m := by positivity
  positivity

/-- Nonnegativity of every series weight `kappaMuSeriesCoeff κ μ m avgSnr n`. -/
theorem kappaMuSeriesCoeff_nonneg {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m) (hsnr : 0 < avgSnr)
    (hκ : 0 ≤ κ) (n : ℕ) : 0 ≤ kappaMuSeriesCoeff κ μ m avgSnr n := by
  rw [kappaMuSeriesCoeff_apply]
  refine mul_nonneg (kappaMuAlpha1_pos hμ hm hsnr hκ).le ?_
  have hGμ : 0 ≤ Real.Gamma μ := (Real.Gamma_pos_of_pos hμ).le
  have hGm : 0 ≤ Real.Gamma m := (Real.Gamma_pos_of_pos hm).le
  have hGmn : 0 ≤ Real.Gamma (m + (n : ℝ)) := (Real.Gamma_pos_of_pos (by positivity)).le
  have hGμn : 0 ≤ Real.Gamma (μ + (n : ℝ)) := (Real.Gamma_pos_of_pos (by positivity)).le
  have ha3 : 0 ≤ kappaMuAlpha3 κ μ m avgSnr ^ n :=
    pow_nonneg (kappaMuAlpha3_nonneg hμ hm hsnr hκ) n
  positivity

private lemma gamma_add_nat_eq_mul_ascPochhammer {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + (n : ℝ)) = Real.Gamma x * (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    ring

private lemma confluentHypergeometricCoefficient_real_eq (a b : ℝ) (n : ℕ) :
    SpecialFunctions.confluentHypergeometricCoefficient a b n =
      (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * ((ascPochhammer ℝ n).eval b)⁻¹ := rfl

private lemma confluentHypergeometric_eq_gamma_tsum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    SpecialFunctions.confluentHypergeometric a b x =
      (Real.Gamma b / Real.Gamma a) *
        ∑' n : ℕ, Real.Gamma (a + (n : ℝ)) * x ^ n /
          (Real.Gamma (b + (n : ℝ)) * (n.factorial : ℝ)) := by
  rw [SpecialFunctions.confluentHypergeometric_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [confluentHypergeometricCoefficient_real_eq, smul_eq_mul,
    gamma_add_nat_eq_mul_ascPochhammer ha n, gamma_add_nat_eq_mul_ascPochhammer hb n]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hPb : (ascPochhammer ℝ n).eval b ≠ 0 := (ascPochhammer_pos n b hb).ne'
  have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp [hGa, hGb, hPb, hfact]

/-- Equivalence between the confluent hypergeometric PDF `kappaMuShadowedPDFHypergeom` and the
infinite Gamma-exponential series PDF `kappaMuShadowedPDF` for all `0 < μ`, `0 < m`, `0 < avgSnr`,
and `0 ≤ κ`. -/
theorem kappaMuShadowedPDFHypergeom_eq_kappaMuShadowedPDF {κ μ m avgSnr : ℝ} (hμ : 0 < μ)
    (hm : 0 < m) (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (lam : ℝ) :
    kappaMuShadowedPDFHypergeom κ μ m avgSnr lam = kappaMuShadowedPDF κ μ m avgSnr lam := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [kappaMuShadowedPDFHypergeom_of_nonpos hlam, kappaMuShadowedPDF_of_nonpos hlam]
  · rw [kappaMuShadowedPDFHypergeom_of_pos hlam, kappaMuShadowedPDF_of_pos hlam,
      confluentHypergeometric_eq_gamma_tsum hm hμ]
    let S : ℝ := ∑' n : ℕ, Real.Gamma (m + (n : ℝ)) * (kappaMuAlpha3 κ μ m avgSnr * lam) ^ n /
      (Real.Gamma (μ + (n : ℝ)) * (n.factorial : ℝ))
    have hmul :
        kappaMuAlpha1 κ μ m avgSnr * Real.exp (-(kappaMuRate κ μ avgSnr * lam)) *
            lam ^ (μ - 1) * ((Real.Gamma μ / Real.Gamma m) * S) =
          (kappaMuAlpha1 κ μ m avgSnr * Real.exp (-(kappaMuRate κ μ avgSnr * lam)) *
            lam ^ (μ - 1) * (Real.Gamma μ / Real.Gamma m)) * S := by
      ring
    change
      kappaMuAlpha1 κ μ m avgSnr * Real.exp (-(kappaMuRate κ μ avgSnr * lam)) *
          lam ^ (μ - 1) * ((Real.Gamma μ / Real.Gamma m) * S) =
        ∑' n : ℕ, kappaMuSeriesCoeff κ μ m avgSnr n *
          Real.exp (-(kappaMuRate κ μ avgSnr * lam)) * lam ^ (μ - 1 + (n : ℝ))
    rw [hmul, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [kappaMuSeriesCoeff_apply, mul_pow, Real.rpow_add hlam, Real.rpow_natCast]
    have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
    have hGμn : Real.Gamma (μ + (n : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : 0 < μ + (n : ℝ))).ne'
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hGm, hGμn, hfact]

/-- Pointwise nonnegativity of the $\kappa$-$\mu$ shadowed fading SNR PDF `kappaMuShadowedPDF`. -/
theorem kappaMuShadowedPDF_nonneg {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m) (hsnr : 0 < avgSnr)
    (hκ : 0 ≤ κ) (lam : ℝ) : 0 ≤ kappaMuShadowedPDF κ μ m avgSnr lam := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [kappaMuShadowedPDF_of_nonpos hlam]
  · rw [kappaMuShadowedPDF_of_pos hlam]
    refine tsum_nonneg fun n ↦ ?_
    exact mul_nonneg
      (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.exp_nonneg _))
      (Real.rpow_nonneg hlam.le _)

private lemma kappaMuNormalizedWeight_eq {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (n : ℕ) :
    kappaMuSeriesCoeff κ μ m avgSnr n *
        kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) * Real.Gamma (μ + (n : ℝ)) =
      (m ^ m / (μ * κ + m) ^ m) *
        ((ascPochhammer ℝ n).eval m * ((μ * κ) / (μ * κ + m)) ^ n / (n.factorial : ℝ)) := by
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  have h1 : 0 < 1 + κ := by linarith
  have h2 : 0 < μ * κ + m := by positivity
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hGμn : Real.Gamma (μ + (n : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : 0 < μ + (n : ℝ))).ne'
  have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrate_pow :
      kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) =
        (avgSnr ^ μ / (μ ^ μ * (1 + κ) ^ μ)) * (avgSnr / (μ * (1 + κ))) ^ n := by
    rw [show -(μ + (n : ℝ)) = -μ + -(n : ℝ) by ring, Real.rpow_add hr,
      Real.rpow_neg hr.le, Real.rpow_neg hr.le, Real.rpow_natCast, ← inv_pow, kappaMuRate_apply,
      Real.div_rpow (mul_nonneg hμ.le h1.le) hsnr.le,
      Real.mul_rpow hμ.le h1.le]
    field_simp [hμ.ne', h1.ne', hsnr.ne']
  rw [kappaMuSeriesCoeff_apply, kappaMuAlpha1_apply, kappaMuAlpha3_apply,
    gamma_add_nat_eq_mul_ascPochhammer hm n, hrate_pow]
  have ha3_pow :
      (μ ^ 2 * κ * (1 + κ) / ((μ * κ + m) * avgSnr)) ^ n * (avgSnr / (μ * (1 + κ))) ^ n =
        ((μ * κ) / (μ * κ + m)) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp [hμ.ne', h1.ne', h2.ne', hsnr.ne']
  calc
    (μ ^ μ * m ^ m * (1 + κ) ^ μ / (Real.Gamma μ * avgSnr ^ μ * (μ * κ + m) ^ m) *
        (Real.Gamma μ * (Real.Gamma m * (ascPochhammer ℝ n).eval m) *
            (μ ^ 2 * κ * (1 + κ) / ((μ * κ + m) * avgSnr)) ^ n /
          (Real.Gamma m * Real.Gamma (μ + (n : ℝ)) * (n.factorial : ℝ)))) *
      ((avgSnr ^ μ / (μ ^ μ * (1 + κ) ^ μ)) * (avgSnr / (μ * (1 + κ))) ^ n) *
      Real.Gamma (μ + (n : ℝ))
      = (m ^ m / (μ * κ + m) ^ m) *
          ((ascPochhammer ℝ n).eval m *
            ((μ ^ 2 * κ * (1 + κ) / ((μ * κ + m) * avgSnr)) ^ n *
              (avgSnr / (μ * (1 + κ))) ^ n) / (n.factorial : ℝ)) := by
        have hμp : μ ^ μ ≠ 0 := (Real.rpow_pos_of_pos hμ μ).ne'
        have h1p : (1 + κ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos h1 μ).ne'
        have hsnrp : avgSnr ^ μ ≠ 0 := (Real.rpow_pos_of_pos hsnr μ).ne'
        have h2p : (μ * κ + m) ^ m ≠ 0 := (Real.rpow_pos_of_pos h2 m).ne'
        field_simp [hGμ, hGm, hGμn, hfact, hμp, h1p, hsnrp, h2p]
    _ = (m ^ m / (μ * κ + m) ^ m) *
          ((ascPochhammer ℝ n).eval m * ((μ * κ) / (μ * κ + m)) ^ n / (n.factorial : ℝ)) := by
        rw [ha3_pow]

/-- `HasSum` identity showing that the normalized series weights of the $\kappa$-$\mu$ shadowed
fading distribution sum to `1` via the negative binomial series. -/
theorem hasSum_kappaMuNormalizedWeight {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) :
    HasSum
      (fun n : ℕ ↦ kappaMuSeriesCoeff κ μ m avgSnr n *
        kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) * Real.Gamma (μ + (n : ℝ))) 1 := by
  have h2 : 0 < μ * κ + m := by positivity
  set t : ℝ := (μ * κ) / (μ * κ + m)
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_lt_one : t < 1 := by
    rw [div_lt_one h2]
    linarith
  have ht_abs : |t| < 1 := by
    rw [abs_of_nonneg ht_nonneg]
    exact ht_lt_one
  have hnb := (Real.hasSum_ascPochhammer_div_factorial ht_abs m).mul_left
    (m ^ m / (μ * κ + m) ^ m)
  have h1sub : ((1 - t)⁻¹ : ℝ) ^ m = (μ * κ + m) ^ m / m ^ m := by
    have hsub_eq : 1 - t = m / (μ * κ + m) := by
      dsimp only [t]
      field_simp [h2.ne']
      ring
    rw [hsub_eq, inv_div, Real.div_rpow h2.le hm.le]
  rw [h1sub] at hnb
  have hone : (m ^ m / (μ * κ + m) ^ m) * ((μ * κ + m) ^ m / m ^ m) = 1 := by
    have hmp : m ^ m ≠ 0 := (Real.rpow_pos_of_pos hm m).ne'
    have h2p : (μ * κ + m) ^ m ≠ 0 := (Real.rpow_pos_of_pos h2 m).ne'
    field_simp [hmp, h2p]
  rw [hone] at hnb
  exact hnb.congr_fun fun n ↦ (kappaMuNormalizedWeight_eq hμ hm hsnr hκ n)

/-- Summability of the normalized $\kappa$-$\mu$ shadowed series weights. -/
theorem summable_kappaMuNormalizedWeight {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) :
    Summable
      (fun n : ℕ ↦ kappaMuSeriesCoeff κ μ m avgSnr n *
        kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) * Real.Gamma (μ + (n : ℝ))) :=
  (hasSum_kappaMuNormalizedWeight hμ hm hsnr hκ).summable

/-- The normalized $\kappa$-$\mu$ shadowed series weights sum to `1`. -/
theorem tsum_kappaMuNormalizedWeight_eq_one {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) :
    (∑' n : ℕ, kappaMuSeriesCoeff κ μ m avgSnr n *
        kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) * Real.Gamma (μ + (n : ℝ))) = 1 :=
  (hasSum_kappaMuNormalizedWeight hμ hm hsnr hκ).tsum_eq

/-- Reduction of the $\kappa$-$\mu$ shadowed fading PDF at `κ = 0` to the classical Nakagami-$m$
SNR PDF (`nakagamiSnrPDF μ avgSnr lam`). -/
theorem kappaMuShadowedPDFHypergeom_zero_kappa {μ m avgSnr : ℝ} (hm : 0 < m) (lam : ℝ) :
    kappaMuShadowedPDFHypergeom 0 μ m avgSnr lam = nakagamiSnrPDF μ avgSnr lam := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [kappaMuShadowedPDFHypergeom_of_nonpos hlam, nakagamiSnrPDF_of_nonpos hlam]
  · rw [kappaMuShadowedPDFHypergeom_of_pos hlam, nakagamiSnrPDF_of_pos hlam,
      kappaMuAlpha1_apply, kappaMuRate_apply, kappaMuAlpha3_apply]
    simp only [mul_zero, zero_mul, zero_div, SpecialFunctions.confluentHypergeometric_zero,
      mul_one, add_zero, Real.one_rpow, zero_add]
    have hmp : m ^ m ≠ 0 := (Real.rpow_pos_of_pos hm m).ne'
    field_simp [hmp]

/-- Reduction of the $\kappa$-$\mu$ shadowed fading PDF at `κ = 0, μ = 1` to the classical
Rayleigh SNR PDF (`rayleighSnrPDF avgSnr lam`). -/
theorem kappaMuShadowedPDFHypergeom_rayleigh {m avgSnr : ℝ} (hm : 0 < m) (lam : ℝ) :
    kappaMuShadowedPDFHypergeom 0 1 m avgSnr lam = rayleighSnrPDF avgSnr lam := by
  rw [kappaMuShadowedPDFHypergeom_zero_kappa hm]
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [nakagamiSnrPDF_of_nonpos hlam, rayleighSnrPDF_of_nonpos hlam]
  · rw [nakagamiSnrPDF_of_pos hlam, rayleighSnrPDF_of_pos hlam]
    simp

/-- Reduction of the $\kappa$-$\mu$ shadowed fading PDF at `κ = 0, μ = 1 / 2` to the classical
one-sided Gaussian SNR PDF (`oneSidedGaussianSnrPDF avgSnr lam`). -/
theorem kappaMuShadowedPDFHypergeom_oneSidedGaussian {m avgSnr : ℝ} (hm : 0 < m)
    (hsnr : 0 < avgSnr) (lam : ℝ) :
    kappaMuShadowedPDFHypergeom 0 (1 / 2) m avgSnr lam = oneSidedGaussianSnrPDF avgSnr lam := by
  rw [kappaMuShadowedPDFHypergeom_zero_kappa hm]
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [nakagamiSnrPDF_of_nonpos hlam, oneSidedGaussianSnrPDF_of_nonpos hlam]
  · rw [nakagamiSnrPDF_of_pos hlam, oneSidedGaussianSnrPDF_of_pos hlam, Real.Gamma_one_half_eq]
    have hhalf : ((1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsnr_sqrt : avgSnr ^ (1 / 2 : ℝ) = Real.sqrt avgSnr := (Real.sqrt_eq_rpow avgSnr).symm
    have hlam_pow : lam ^ ((1 / 2 : ℝ) - 1) = 1 / Real.sqrt lam := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hlam.le,
        ← Real.sqrt_eq_rpow, one_div]
    have hsqrt_prod :
        Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt avgSnr * Real.sqrt lam =
          Real.sqrt (2 * Real.pi * avgSnr * lam) := by
      rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
    have hexp_eq : -((1 / 2 : ℝ) * lam / avgSnr) = -(lam / (2 * avgSnr)) := by ring
    rw [hhalf, hsnr_sqrt, hlam_pow, hexp_eq]
    congr 1
    rw [← hsqrt_prod]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hssnr : Real.sqrt avgSnr ≠ 0 := (Real.sqrt_pos.2 hsnr).ne'
    have hslam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
    field_simp [hs2, hspi, hssnr, hslam]

/-- Reduction of the $\kappa$-$\mu$ shadowed fading PDF at `μ = 1` to the shadowed Rician SNR
PDF. -/
theorem kappaMuShadowedPDFHypergeom_shadowedRician (K m avgSnr lam : ℝ) :
    kappaMuShadowedPDFHypergeom K 1 m avgSnr lam =
      if 0 < lam then
        m ^ m * (1 + K) / (avgSnr * (K + m) ^ m) * Real.exp (-((1 + K) * lam / avgSnr)) *
          SpecialFunctions.confluentHypergeometric m 1 (K * (1 + K) * lam / ((K + m) * avgSnr))
      else 0 := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [kappaMuShadowedPDFHypergeom_of_nonpos hlam, ite_eq_right (not_lt.2 hlam)]
  · rw [kappaMuShadowedPDFHypergeom_of_pos hlam, ite_eq_left hlam, kappaMuAlpha1_apply,
      kappaMuRate_apply, kappaMuAlpha3_apply]
    simp only [Real.rpow_one, Real.Gamma_one, one_mul, sub_self, Real.rpow_zero, mul_one, sq]
    rw [show -((1 + K) / avgSnr * lam) = -((1 + K) * lam / avgSnr) by ring,
      show K * (1 + K) / ((K + m) * avgSnr) * lam =
        K * (1 + K) * lam / ((K + m) * avgSnr) by ring]

/-- Reduction of the Rician-$K$ SNR PDF (`ricianSnrPDF K avgSnr lam`) at `K = 0` to the classical
Rayleigh SNR PDF (`rayleighSnrPDF avgSnr lam`). -/
theorem ricianSnrPDF_zero_kappa (avgSnr lam : ℝ) :
    ricianSnrPDF 0 avgSnr lam = rayleighSnrPDF avgSnr lam := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [ricianSnrPDF_of_nonpos hlam, rayleighSnrPDF_of_nonpos hlam]
  · rw [ricianSnrPDF_of_pos hlam, rayleighSnrPDF_of_pos hlam]
    simp only [add_zero, zero_mul, zero_div]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]

/-- Almost-everywhere pointwise identification of `nakagamiSnrPDF m avgSnr` with Mathlib's
canonical Gamma PDF `ProbabilityTheory.gammaPDFReal m (m / avgSnr)`. -/
theorem nakagamiSnrPDF_eq_gammaPDFReal {m avgSnr lam : ℝ} (hm : 0 ≤ m) (hsnr : 0 ≤ avgSnr)
    (hlam : lam ≠ 0) :
    nakagamiSnrPDF m avgSnr lam = ProbabilityTheory.gammaPDFReal m (m / avgSnr) lam := by
  rcases lt_trichotomy lam 0 with hlt | rfl | hgt
  · rw [nakagamiSnrPDF_of_nonpos hlt.le, ProbabilityTheory.gammaPDFReal,
      ite_eq_right (not_le.2 hlt)]
  · exact absurd rfl hlam
  · rw [nakagamiSnrPDF_of_pos hgt, ProbabilityTheory.gammaPDFReal, ite_eq_left hgt.le,
      Real.div_rpow hm hsnr, div_div, mul_comm (avgSnr ^ m) (Real.Gamma m), div_mul_eq_mul_div,
      show m / avgSnr * lam = m * lam / avgSnr by ring]

/-- Lebesgue almost-everywhere equality between `nakagamiSnrPDF m avgSnr` and
`ProbabilityTheory.gammaPDFReal m (m / avgSnr)`. -/
theorem nakagamiSnrPDF_ae_eq_gammaPDFReal {m avgSnr : ℝ} (hm : 0 ≤ m) (hsnr : 0 ≤ avgSnr) :
    nakagamiSnrPDF m avgSnr =ᵐ[volume] ProbabilityTheory.gammaPDFReal m (m / avgSnr) := by
  filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := (0 : ℝ)))] with lam hlam
  exact nakagamiSnrPDF_eq_gammaPDFReal hm hsnr (Set.mem_compl_singleton_iff.1 hlam)

/-- Integral of `nakagamiSnrPDF m avgSnr` over `(-∞, x]` equals the CDF of the squared Nakagami
law `(TauCeti.Probability.nakagamiMeasure m avgSnr).map (· ^ 2)`. -/
theorem integral_Iic_nakagamiSnrPDF_eq_cdf_nakagamiMeasure_sq {m avgSnr : ℝ} (hm : 0 < m)
    (hsnr : 0 < avgSnr) (x : ℝ) :
    ∫ lam in Iic x, nakagamiSnrPDF m avgSnr lam =
      ProbabilityTheory.cdf ((TauCeti.Probability.nakagamiMeasure m avgSnr).map (· ^ 2)) x := by
  rw [TauCeti.Probability.nakagamiMeasure_map_sq hm hsnr,
    ProbabilityTheory.cdf_gammaMeasure_eq_integral hm (div_pos hm hsnr) x]
  exact setIntegral_congr_ae measurableSet_Iic
    ((nakagamiSnrPDF_ae_eq_gammaPDFReal hm.le hsnr.le).mono fun _ h _ ↦ h)

/-- Pointwise identification (`lam ≠ 0`) of `rayleighSnrPDF avgSnr` with Mathlib's canonical
exponential PDF `ProbabilityTheory.exponentialPDFReal (1 / avgSnr)`. -/
theorem rayleighSnrPDF_eq_exponentialPDFReal (avgSnr : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    rayleighSnrPDF avgSnr lam = ProbabilityTheory.exponentialPDFReal (1 / avgSnr) lam := by
  rcases lt_trichotomy lam 0 with hlt | rfl | hgt
  · rw [rayleighSnrPDF_of_nonpos hlt.le, ProbabilityTheory.exponentialPDFReal,
      ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.2 hlt)]
  · exact absurd rfl hlam
  · rw [rayleighSnrPDF_of_pos hgt, ProbabilityTheory.exponentialPDFReal,
      ProbabilityTheory.gammaPDFReal, ite_eq_left hgt.le,
      show 1 / avgSnr * lam = lam / avgSnr by ring]
    simp

/-- Lebesgue almost-everywhere equality between `rayleighSnrPDF avgSnr` and
`ProbabilityTheory.exponentialPDFReal (1 / avgSnr)`. -/
theorem rayleighSnrPDF_ae_eq_exponentialPDFReal (avgSnr : ℝ) :
    rayleighSnrPDF avgSnr =ᵐ[volume] ProbabilityTheory.exponentialPDFReal (1 / avgSnr) := by
  filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := (0 : ℝ)))] with lam hlam
  exact rayleighSnrPDF_eq_exponentialPDFReal avgSnr (Set.mem_compl_singleton_iff.1 hlam)

/-- Integral of `rayleighSnrPDF avgSnr` over `(-∞, x]` equals the CDF of Mathlib's canonical
exponential distribution `ProbabilityTheory.expMeasure (1 / avgSnr)`. -/
theorem integral_Iic_rayleighSnrPDF_eq_cdf_expMeasure {avgSnr : ℝ} (hsnr : 0 < avgSnr) (x : ℝ) :
    ∫ lam in Iic x, rayleighSnrPDF avgSnr lam =
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (1 / avgSnr)) x := by
  rw [ProbabilityTheory.cdf_expMeasure_eq_integral (one_div_pos.2 hsnr) x]
  exact setIntegral_congr_ae measurableSet_Iic
    ((rayleighSnrPDF_ae_eq_exponentialPDFReal avgSnr).mono fun _ h _ ↦ h)

/-- Pointwise identification (`lam ≠ 0`) of `oneSidedGaussianSnrPDF avgSnr` with Mathlib's
canonical Gamma PDF `ProbabilityTheory.gammaPDFReal (1 / 2) (1 / (2 * avgSnr))`. -/
theorem oneSidedGaussianSnrPDF_eq_gammaPDFReal {avgSnr lam : ℝ} (hsnr : 0 < avgSnr)
    (hlam : lam ≠ 0) :
    oneSidedGaussianSnrPDF avgSnr lam =
      ProbabilityTheory.gammaPDFReal (1 / 2) (1 / (2 * avgSnr)) lam := by
  rcases lt_trichotomy lam 0 with hlt | rfl | hgt
  · rw [oneSidedGaussianSnrPDF_of_nonpos hlt.le, ProbabilityTheory.gammaPDFReal,
      ite_eq_right (not_le.2 hlt)]
  · exact absurd rfl hlam
  · rw [oneSidedGaussianSnrPDF_of_pos hgt, ProbabilityTheory.gammaPDFReal, ite_eq_left hgt.le,
      Real.Gamma_one_half_eq]
    have hrate_sqrt : (1 / (2 * avgSnr)) ^ (1 / 2 : ℝ) = 1 / Real.sqrt (2 * avgSnr) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hlam_pow : lam ^ ((1 / 2 : ℝ) - 1) = 1 / Real.sqrt lam := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hgt.le,
        ← Real.sqrt_eq_rpow, one_div]
    have hsqrt_prod :
        Real.sqrt (2 * avgSnr) * Real.sqrt Real.pi * Real.sqrt lam =
          Real.sqrt (2 * Real.pi * avgSnr * lam) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hexp : -(1 / (2 * avgSnr) * lam) = -(lam / (2 * avgSnr)) := by ring
    rw [hrate_sqrt, hlam_pow, hexp]
    congr 1
    rw [← hsqrt_prod]
    have hs2a : Real.sqrt (2 * avgSnr) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hslam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hgt).ne'
    field_simp [hs2a, hspi, hslam]

/-- Lebesgue almost-everywhere equality between `oneSidedGaussianSnrPDF avgSnr` and
`ProbabilityTheory.gammaPDFReal (1 / 2) (1 / (2 * avgSnr))`. -/
theorem oneSidedGaussianSnrPDF_ae_eq_gammaPDFReal {avgSnr : ℝ} (hsnr : 0 < avgSnr) :
    oneSidedGaussianSnrPDF avgSnr =ᵐ[volume]
      ProbabilityTheory.gammaPDFReal (1 / 2) (1 / (2 * avgSnr)) := by
  filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := (0 : ℝ)))] with lam hlam
  exact oneSidedGaussianSnrPDF_eq_gammaPDFReal hsnr (Set.mem_compl_singleton_iff.1 hlam)

/-- Integral of `oneSidedGaussianSnrPDF avgSnr` over `(-∞, x]` equals the CDF of Mathlib's
canonical Gamma measure `ProbabilityTheory.gammaMeasure (1 / 2) (1 / (2 * avgSnr))`. -/
theorem integral_Iic_oneSidedGaussianSnrPDF_eq_cdf_gammaMeasure {avgSnr : ℝ} (hsnr : 0 < avgSnr)
    (x : ℝ) :
    ∫ lam in Iic x, oneSidedGaussianSnrPDF avgSnr lam =
      ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure (1 / 2) (1 / (2 * avgSnr))) x := by
  rw [ProbabilityTheory.cdf_gammaMeasure_eq_integral (by norm_num)
    (one_div_pos.2 (by positivity)) x]
  exact setIntegral_congr_ae measurableSet_Iic
    ((oneSidedGaussianSnrPDF_ae_eq_gammaPDFReal hsnr).mono fun _ h _ ↦ h)

/-- Large-shadowing limit (`m → ∞`) of the $\kappa$-$\mu$ shadowed fading SNR PDF at `κ = 0` to
the classical Nakagami-$m$ SNR PDF (Table 1). -/
theorem tendsto_kappaMuShadowedPDFHypergeom_atTop_nakagamiSnrPDF (μ avgSnr lam : ℝ) :
    Tendsto (fun m : ℝ ↦ kappaMuShadowedPDFHypergeom 0 μ m avgSnr lam) atTop
      (𝓝 (nakagamiSnrPDF μ avgSnr lam)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  exact (kappaMuShadowedPDFHypergeom_zero_kappa hm lam).symm

/-- Large-shadowing limit (`m → ∞`) of the $\kappa$-$\mu$ shadowed fading SNR PDF at
`κ = 0, μ = 1` to the classical Rayleigh SNR PDF (Table 1). -/
theorem tendsto_kappaMuShadowedPDFHypergeom_atTop_rayleighSnrPDF (avgSnr lam : ℝ) :
    Tendsto (fun m : ℝ ↦ kappaMuShadowedPDFHypergeom 0 1 m avgSnr lam) atTop
      (𝓝 (rayleighSnrPDF avgSnr lam)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  exact (kappaMuShadowedPDFHypergeom_rayleigh hm lam).symm

/-- Large-shadowing limit (`m → ∞`) of the $\kappa$-$\mu$ shadowed fading SNR PDF at
`κ = 0, μ = 1 / 2` to the classical one-sided Gaussian SNR PDF (Table 1). -/
theorem tendsto_kappaMuShadowedPDFHypergeom_atTop_oneSidedGaussianSnrPDF {avgSnr : ℝ}
    (hsnr : 0 < avgSnr) (lam : ℝ) :
    Tendsto (fun m : ℝ ↦ kappaMuShadowedPDFHypergeom 0 (1 / 2) m avgSnr lam) atTop
      (𝓝 (oneSidedGaussianSnrPDF avgSnr lam)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  exact (kappaMuShadowedPDFHypergeom_oneSidedGaussian hm hsnr lam).symm

/-! ### Dual-Hop and Best-Relay Selection CCDFs, CDFs, and PDFs -/

/-- Summability of the series terms defining `kappaMuCCDFSeries κ μ m avgSnr lam`. -/
theorem summable_kappaMuCCDFTerm {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (lam : ℝ) :
    Summable fun n : ℕ ↦
      kappaMuSeriesCoeff κ μ m avgSnr n * kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
        Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * lam) := by
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  refine (summable_kappaMuNormalizedWeight hμ hm hsnr hκ).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · exact mul_nonneg
      (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.rpow_nonneg hr.le _))
      (Real.upperIncompleteGamma_nonneg _ _)
  · exact mul_le_mul_of_nonneg_left
      (Real.upperIncompleteGamma_le_gamma (by positivity) _)
      (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.rpow_nonneg hr.le _))

/-- Evaluation of `kappaMuCCDFSeries` at threshold `0`: `kappaMuCCDFSeries κ μ m avgSnr 0 = 1`. -/
theorem kappaMuCCDFSeries_zero {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m) (hsnr : 0 < avgSnr)
    (hκ : 0 ≤ κ) : kappaMuCCDFSeries κ μ m avgSnr 0 = 1 := by
  rw [kappaMuCCDFSeries_apply]
  have hcongr :
      (∑' n : ℕ, kappaMuSeriesCoeff κ μ m avgSnr n *
        kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
        Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * 0)) =
      ∑' n : ℕ, kappaMuSeriesCoeff κ μ m avgSnr n *
        kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) * Real.Gamma (μ + (n : ℝ)) := by
    refine tsum_congr fun n ↦ ?_
    rw [mul_zero, Real.upperIncompleteGamma_zero_right (by positivity)]
  rw [hcongr, tsum_kappaMuNormalizedWeight_eq_one hμ hm hsnr hκ]

/-- Nonnegativity of `kappaMuCCDFSeries κ μ m avgSnr lam` for all `lam : ℝ`. -/
theorem kappaMuCCDFSeries_nonneg {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (lam : ℝ) :
    0 ≤ kappaMuCCDFSeries κ μ m avgSnr lam := by
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  rw [kappaMuCCDFSeries_apply]
  refine tsum_nonneg fun n ↦ ?_
  exact mul_nonneg
    (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.rpow_nonneg hr.le _))
    (Real.upperIncompleteGamma_nonneg _ _)

/-- Upper bound `kappaMuCCDFSeries κ μ m avgSnr lam ≤ 1` for all `lam : ℝ`. -/
theorem kappaMuCCDFSeries_le_one {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (lam : ℝ) :
    kappaMuCCDFSeries κ μ m avgSnr lam ≤ 1 := by
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  rw [kappaMuCCDFSeries_apply, ← tsum_kappaMuNormalizedWeight_eq_one hμ hm hsnr hκ]
  refine (summable_kappaMuCCDFTerm hμ hm hsnr hκ lam).tsum_le_tsum (fun n ↦ ?_)
    (summable_kappaMuNormalizedWeight hμ hm hsnr hκ)
  exact mul_le_mul_of_nonneg_left
    (Real.upperIncompleteGamma_le_gamma (by positivity) _)
    (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.rpow_nonneg hr.le _))

/-- Tail integral identity: for `0 ≤ lam`, `∫ u in Set.Ioi lam, kappaMuShadowedPDF κ μ m avgSnr u`
equals `kappaMuCCDFSeries κ μ m avgSnr lam`. -/
theorem integral_Ioi_kappaMuShadowedPDF_eq_ccdf {κ μ m avgSnr lam : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) :
    ∫ u in Ioi lam, kappaMuShadowedPDF κ μ m avgSnr u = kappaMuCCDFSeries κ μ m avgSnr lam := by
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  let term : ℕ → ℝ → ℝ := fun n u ↦
    kappaMuSeriesCoeff κ μ m avgSnr n * Real.exp (-(kappaMuRate κ μ avgSnr * u)) *
      u ^ (μ - 1 + (n : ℝ))
  have hcongr :
      ∫ u in Ioi lam, kappaMuShadowedPDF κ μ m avgSnr u =
        ∫ u in Ioi lam, ∑' n : ℕ, term n u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : lam < u) ↦ ?_
    rw [kappaMuShadowedPDF_of_pos (hlam.trans_lt hu)]
  have hterm_eq : ∀ (n : ℕ) (u : ℝ),
      term n u = kappaMuSeriesCoeff κ μ m avgSnr n *
        (u ^ ((μ + (n : ℝ)) - 1) * Real.exp (-(kappaMuRate κ μ avgSnr * u))) := by
    intro n u
    dsimp only [term]
    rw [show μ - 1 + (n : ℝ) = (μ + (n : ℝ)) - 1 by ring]
    ring
  have hF_int : ∀ n : ℕ, Integrable (term n) (volume.restrict (Ioi lam)) := by
    intro n
    have hint := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (by positivity : 0 < μ + (n : ℝ)) hr hlam
    exact IntegrableOn.congr_fun (hint.const_mul (kappaMuSeriesCoeff κ μ m avgSnr n))
      (fun u _ ↦ (hterm_eq n u).symm) measurableSet_Ioi
  have hF_eval : ∀ n : ℕ,
      ∫ u in Ioi lam, term n u =
        kappaMuSeriesCoeff κ μ m avgSnr n * kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
          Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * lam) := by
    intro n
    have h1 : ∫ u in Ioi lam, term n u =
        kappaMuSeriesCoeff κ μ m avgSnr n *
          ∫ u in Ioi lam, u ^ ((μ + (n : ℝ)) - 1) * Real.exp (-(kappaMuRate κ μ avgSnr * u)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hterm_eq n u
    rw [h1, Real.integral_Ioi_rpow_mul_exp_neg_mul (μ + (n : ℝ)) hr hlam, mul_assoc]
  have hF_sum : Summable fun n : ℕ ↦ ∫ u in Ioi lam, ‖term n u‖ := by
    have hnorm : ∀ n : ℕ, ∫ u in Ioi lam, ‖term n u‖ = ∫ u in Ioi lam, term n u := by
      intro n
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : lam < u) ↦ ?_
      rw [Real.norm_of_nonneg]
      exact mul_nonneg
        (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.exp_nonneg _))
        (Real.rpow_nonneg (hlam.trans_lt hu).le _)
    simp_rw [hnorm, hF_eval]
    exact summable_kappaMuCCDFTerm hμ hm hsnr hκ lam
  rw [hcongr, ← integral_tsum_of_summable_integral_norm hF_int hF_sum, kappaMuCCDFSeries_apply]
  exact tsum_congr hF_eval

/-- Unit total integral of `kappaMuShadowedPDF` on `(0, ∞)` for `0 < μ`, `0 < m`, `0 < avgSnr`,
and `0 ≤ κ`. -/
theorem integral_Ioi_kappaMuShadowedPDF_eq_one {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) :
    ∫ lam in Ioi (0 : ℝ), kappaMuShadowedPDF κ μ m avgSnr lam = 1 := by
  rw [integral_Ioi_kappaMuShadowedPDF_eq_ccdf hμ hm hsnr hκ le_rfl,
    kappaMuCCDFSeries_zero hμ hm hsnr hκ]

/-- Derivative of `kappaMuCCDFSeries κ μ m avgSnr` on `(0, ∞)` is `-kappaMuShadowedPDF`. -/
theorem hasDerivAt_kappaMuCCDFSeries {κ μ m avgSnr lam : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (hlam : 0 < lam) :
    HasDerivAt (kappaMuCCDFSeries κ μ m avgSnr) (-kappaMuShadowedPDF κ μ m avgSnr lam) lam := by
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  set r : ℝ := kappaMuRate κ μ avgSnr
  let g : ℕ → ℝ → ℝ := fun n y ↦
    kappaMuSeriesCoeff κ μ m avgSnr n * r ^ (-(μ + (n : ℝ))) *
      Real.upperIncompleteGamma (μ + (n : ℝ)) (r * y)
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    -(kappaMuSeriesCoeff κ μ m avgSnr n * Real.exp (-(r * y)) * y ^ (μ - 1 + (n : ℝ)))
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (lam / 2) (2 * lam) → HasDerivAt (g n) (g' n y) y := by
    intro n y hy
    have hy_pos : 0 < y := (half_pos hlam).trans hy.1
    have hmul : HasDerivAt (fun z : ℝ ↦ r * z) r y := by
      simpa using (hasDerivAt_id y).const_mul r
    have hcomp :=
      (Real.hasDerivAt_upperIncompleteGamma (μ + (n : ℝ)) (mul_pos hr hy_pos)).comp y hmul
    rw [Function.comp_def] at hcomp
    have hmul_const :=
      hcomp.const_mul (kappaMuSeriesCoeff κ μ m avgSnr n * r ^ (-(μ + (n : ℝ))))
    refine hmul_const.congr_deriv ?_
    dsimp only [g']
    rw [Real.mul_rpow hr.le hy_pos.le, show μ + (n : ℝ) - 1 = (μ + (n : ℝ)) + (-1 : ℝ) by ring,
      Real.rpow_add hr, Real.rpow_neg_one, show μ - 1 + (n : ℝ) = (μ + (n : ℝ)) - 1 by ring]
    have hr_pow_cancel : r ^ (-(μ + (n : ℝ))) * r ^ (μ + (n : ℝ)) = 1 := by
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    calc
      kappaMuSeriesCoeff κ μ m avgSnr n * r ^ (-(μ + (n : ℝ))) *
          (-((r ^ (μ + (n : ℝ)) * r⁻¹ * y ^ ((μ + (n : ℝ)) - 1)) * Real.exp (-(r * y))) * r)
        = -(kappaMuSeriesCoeff κ μ m avgSnr n *
            (r ^ (-(μ + (n : ℝ))) * r ^ (μ + (n : ℝ))) * (r⁻¹ * r) *
            Real.exp (-(r * y)) * y ^ ((μ + (n : ℝ)) - 1)) := by ring
      _ = -(kappaMuSeriesCoeff κ μ m avgSnr n * Real.exp (-(r * y)) *
            y ^ ((μ + (n : ℝ)) - 1)) := by
          rw [hr_pow_cancel, inv_mul_cancel₀ hr.ne', mul_one, mul_one]
  let C : ℝ := max ((lam / 2) ^ (μ - 1)) ((2 * lam) ^ (μ - 1)) * Real.exp (-(r * (lam / 2)))
  let u : ℕ → ℝ := fun n ↦ C * kappaMuSeriesCoeff κ μ m avgSnr n * (2 * lam) ^ n
  have hu : Summable u := by
    have hμ_neg : ∀ kn : ℕ, (kn : ℝ) ≠ -μ := fun kn ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) kn]
    have hchf := SpecialFunctions.summable_confluentHypergeometric ℝ m μ hμ_neg
      (kappaMuAlpha3 κ μ m avgSnr * (2 * lam))
    have hscale := hchf.mul_left (C * kappaMuAlpha1 κ μ m avgSnr)
    refine hscale.congr fun n ↦ ?_
    dsimp only [u]
    rw [confluentHypergeometricCoefficient_real_eq, kappaMuSeriesCoeff_apply,
      gamma_add_nat_eq_mul_ascPochhammer hm n,
      gamma_add_nat_eq_mul_ascPochhammer hμ n, smul_eq_mul, mul_pow]
    have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
    have hPμ : (ascPochhammer ℝ n).eval μ ≠ 0 := (ascPochhammer_pos n μ hμ).ne'
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hGμ, hGm, hPμ, hfact]
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (lam / 2) (2 * lam) → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hy_pos : 0 < y := (half_pos hlam).trans hy.1
    dsimp only [g', u, C]
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.exp_nonneg _))
      (Real.rpow_nonneg hy_pos.le _))]
    have hexp_le : Real.exp (-(r * y)) ≤ Real.exp (-(r * (lam / 2))) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hy.1.le hr.le))
    have hrpow_le :
        y ^ (μ - 1 + (n : ℝ)) ≤
          max ((lam / 2) ^ (μ - 1)) ((2 * lam) ^ (μ - 1)) * (2 * lam) ^ n := by
      rw [Real.rpow_add hy_pos, Real.rpow_natCast]
      have hbase : y ^ (μ - 1) ≤ max ((lam / 2) ^ (μ - 1)) ((2 * lam) ^ (μ - 1)) := by
        rcases le_total (μ - 1) 0 with hle | hge
        · exact (Real.rpow_le_rpow_of_nonpos (half_pos hlam) hy.1.le hle).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow hy_pos.le hy.2.le hge).trans (le_max_right _ _)
      exact mul_le_mul hbase (pow_le_pow_left₀ hy_pos.le hy.2.le n) (pow_nonneg hy_pos.le n)
        (le_trans (Real.rpow_nonneg (half_pos hlam).le _) (le_max_left _ _))
    calc
      kappaMuSeriesCoeff κ μ m avgSnr n * Real.exp (-(r * y)) * y ^ (μ - 1 + (n : ℝ))
        ≤ kappaMuSeriesCoeff κ μ m avgSnr n * Real.exp (-(r * (lam / 2))) *
            (max ((lam / 2) ^ (μ - 1)) ((2 * lam) ^ (μ - 1)) * (2 * lam) ^ n) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hexp_le (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n))
            hrpow_le (Real.rpow_nonneg hy_pos.le _)
            (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.exp_nonneg _))
      _ = max ((lam / 2) ^ (μ - 1)) ((2 * lam) ^ (μ - 1)) * Real.exp (-(r * (lam / 2))) *
            kappaMuSeriesCoeff κ μ m avgSnr n * (2 * lam) ^ n := by ring
  have hmem : lam ∈ Ioo (lam / 2) (2 * lam) := ⟨half_lt_self hlam, by linarith⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (lam / 2) (2 * lam)).isPreconnected hg hg' hmem
    (summable_kappaMuCCDFTerm hμ hm hsnr hκ lam) hmem
  have hfn_eq : (fun z : ℝ ↦ ∑' n : ℕ, g n z) = kappaMuCCDFSeries κ μ m avgSnr := by
    ext z
    rw [kappaMuCCDFSeries_apply]
  have hd_eq : ∑' n : ℕ, g' n lam = -kappaMuShadowedPDF κ μ m avgSnr lam := by
    dsimp only [g']
    rw [tsum_neg, kappaMuShadowedPDF_of_pos hlam]
  rwa [hfn_eq, hd_eq] at hderiv

/-- Derivative of the dual-hop minimum-SNR CDF `dualHopCDF` on `(0, ∞)` is `dualHopPDF`. -/
theorem hasDerivAt_dualHopCDF {κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 0 < μ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1) (hκ_1 : 0 ≤ κ_1)
    (hμ_2 : 0 < μ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (hκ_2 : 0 ≤ κ_2)
    (hlam : 0 < lam) :
    HasDerivAt (dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2)
      (dualHopPDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam) lam := by
  have hd1 := hasDerivAt_kappaMuCCDFSeries hμ_1 hm_1 hsnr_1 hκ_1 hlam
  have hd2 := hasDerivAt_kappaMuCCDFSeries hμ_2 hm_2 hsnr_2 hκ_2 hlam
  have hprod := (hd1.mul hd2).const_sub (1 : ℝ)
  refine (hprod.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp only [dualHopCDF_apply, Pi.mul_apply])
  rw [dualHopPDF_apply]
  ring

/-- Derivative of the best-relay selection CDF `bestRelayCDF P` on `(0, ∞)` is `bestRelayPDF P`. -/
theorem hasDerivAt_bestRelayCDF {P : ℕ} {κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 0 < μ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1) (hκ_1 : 0 ≤ κ_1)
    (hμ_2 : 0 < μ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (hκ_2 : 0 ≤ κ_2)
    (hlam : 0 < lam) :
    HasDerivAt (bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2)
      (bestRelayPDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam) lam := by
  have hpow := (hasDerivAt_dualHopCDF hμ_1 hm_1 hsnr_1 hκ_1 hμ_2 hm_2 hsnr_2 hκ_2 hlam).pow P
  refine (hpow.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp only [bestRelayCDF_apply, Pi.pow_apply])
  rw [bestRelayPDF_apply]
  ring

/-- Continuity of `kappaMuCCDFSeries κ μ m avgSnr` on `ℝ` for positive `μ`, `m`, `avgSnr` and
nonnegative `κ`. -/
theorem continuous_kappaMuCCDFSeries {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) : Continuous (kappaMuCCDFSeries κ μ m avgSnr) := by
  have hfn : kappaMuCCDFSeries κ μ m avgSnr = fun lam ↦ ∑' n : ℕ,
      kappaMuSeriesCoeff κ μ m avgSnr n * kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
        Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * lam) :=
    funext fun lam ↦ kappaMuCCDFSeries_apply _ _ _ _ lam
  rw [hfn]
  refine continuous_tsum
    (fun n ↦ continuous_const.mul
      ((Real.continuous_upperIncompleteGamma (by positivity)).comp
        (continuous_const.mul continuous_id)))
    (summable_kappaMuNormalizedWeight hμ hm hsnr hκ) fun n lam ↦ ?_
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  have hnn : 0 ≤ kappaMuSeriesCoeff κ μ m avgSnr n *
      kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
      Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * lam) :=
    mul_nonneg (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.rpow_nonneg hr.le _))
      (Real.upperIncompleteGamma_nonneg _ _)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left (Real.upperIncompleteGamma_le_gamma (by positivity) _)
    (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.rpow_nonneg hr.le _))

/-- Vanishing limit `kappaMuCCDFSeries κ μ m avgSnr lam → 0` as `lam → ∞`. -/
theorem tendsto_kappaMuCCDFSeries_atTop_zero {κ μ m avgSnr : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) :
    Tendsto (kappaMuCCDFSeries κ μ m avgSnr) atTop (𝓝 0) := by
  have hr : 0 < kappaMuRate κ μ avgSnr := kappaMuRate_pos hμ hsnr hκ
  let F : ℝ → ℕ → ℝ := fun lam n ↦
    kappaMuSeriesCoeff κ μ m avgSnr n * kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
      Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * lam)
  have hlim : ∀ n : ℕ, Tendsto (fun lam : ℝ ↦ F lam n) atTop (𝓝 0) := by
    intro n
    have hg := (Real.tendsto_upperIncompleteGamma_atTop (μ + (n : ℝ))).comp
      (tendsto_id.const_mul_atTop hr)
    simpa [F] using hg.const_mul
      (kappaMuSeriesCoeff κ μ m avgSnr n * kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))))
  have hbound : ∀ᶠ lam : ℝ in atTop, ∀ n : ℕ, ‖F lam n‖ ≤
      kappaMuSeriesCoeff κ μ m avgSnr n * kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
        Real.Gamma (μ + (n : ℝ)) := by
    refine Eventually.of_forall fun lam n ↦ ?_
    have hnn : 0 ≤ F lam n :=
      mul_nonneg
        (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.rpow_nonneg hr.le _))
        (Real.upperIncompleteGamma_nonneg _ _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (Real.upperIncompleteGamma_le_gamma (by positivity) _)
      (mul_nonneg (kappaMuSeriesCoeff_nonneg hμ hm hsnr hκ n) (Real.rpow_nonneg hr.le _))
  have hts := tendsto_tsum_of_dominated_convergence
    (summable_kappaMuNormalizedWeight hμ hm hsnr hκ) hlim hbound
  rw [tsum_zero] at hts
  exact hts.congr fun lam ↦ (kappaMuCCDFSeries_apply _ _ _ _ lam).symm

/-- Value of `dualHopCDF` at threshold `0`: `dualHopCDF ... 0 = 0`. -/
theorem dualHopCDF_zero {κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 0 < μ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1) (hκ_1 : 0 ≤ κ_1)
    (hμ_2 : 0 < μ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (hκ_2 : 0 ≤ κ_2) :
    dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 0 = 0 := by
  rw [dualHopCDF_apply, kappaMuCCDFSeries_zero hμ_1 hm_1 hsnr_1 hκ_1,
    kappaMuCCDFSeries_zero hμ_2 hm_2 hsnr_2 hκ_2]
  norm_num

/-- Limit `dualHopCDF ... lam → 1` as `lam → ∞`. -/
theorem tendsto_dualHopCDF_atTop_one {κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 0 < μ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1) (hκ_1 : 0 ≤ κ_1)
    (hμ_2 : 0 < μ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (hκ_2 : 0 ≤ κ_2) :
    Tendsto (dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)).sub
    ((tendsto_kappaMuCCDFSeries_atTop_zero hμ_1 hm_1 hsnr_1 hκ_1).mul
      (tendsto_kappaMuCCDFSeries_atTop_zero hμ_2 hm_2 hsnr_2 hκ_2))
  simp only [mul_zero, sub_zero] at h
  exact h.congr fun lam ↦ (dualHopCDF_apply _ _ _ _ _ _ _ _ lam).symm

/-- Value of `bestRelayCDF P` at threshold `0` for `1 ≤ P`: `bestRelayCDF P ... 0 = 0`. -/
theorem bestRelayCDF_zero {P : ℕ} (hP : 1 ≤ P)
    {κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 0 < μ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1) (hκ_1 : 0 ≤ κ_1)
    (hμ_2 : 0 < μ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (hκ_2 : 0 ≤ κ_2) :
    bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 0 = 0 := by
  rw [bestRelayCDF_apply, dualHopCDF_zero hμ_1 hm_1 hsnr_1 hκ_1 hμ_2 hm_2 hsnr_2 hκ_2,
    zero_pow (by omega : P ≠ 0)]

/-- Limit `bestRelayCDF P ... lam → 1` as `lam → ∞`. -/
theorem tendsto_bestRelayCDF_atTop_one (P : ℕ)
    {κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 0 < μ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1) (hκ_1 : 0 ≤ κ_1)
    (hμ_2 : 0 < μ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (hκ_2 : 0 ≤ κ_2) :
    Tendsto (bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2) atTop (𝓝 1) := by
  have h := (tendsto_dualHopCDF_atTop_one hμ_1 hm_1 hsnr_1 hκ_1 hμ_2 hm_2 hsnr_2 hκ_2).pow P
  rw [one_pow] at h
  exact h.congr fun lam ↦ (bestRelayCDF_apply P _ _ _ _ _ _ _ _ lam).symm

/-- Double-series expansion of the dual-hop minimum-SNR CDF `dualHopCDF` (Eqs. (15) and (17)
in `main.tex`). -/
theorem dualHopCDF_eq_tsum (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) :
    dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam =
      1 - ∑' e_2 : ℕ, ∑' e_1 : ℕ,
        (kappaMuSeriesCoeff κ_1 μ_1 m_1 avgSnr_1 e_1 *
          kappaMuSeriesCoeff κ_2 μ_2 m_2 avgSnr_2 e_2 *
          kappaMuRate κ_1 μ_1 avgSnr_1 ^ (-(μ_1 + (e_1 : ℝ))) *
          kappaMuRate κ_2 μ_2 avgSnr_2 ^ (-(μ_2 + (e_2 : ℝ)))) *
        Real.upperIncompleteGamma (μ_1 + (e_1 : ℝ)) (kappaMuRate κ_1 μ_1 avgSnr_1 * lam) *
        Real.upperIncompleteGamma (μ_2 + (e_2 : ℝ)) (kappaMuRate κ_2 μ_2 avgSnr_2 * lam) := by
  rw [dualHopCDF_apply, kappaMuCCDFSeries_apply, kappaMuCCDFSeries_apply, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun e_2 ↦ ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun e_1 ↦ ?_
  ring

/-- Corrected double-series expansion of the dual-hop minimum-SNR PDF `dualHopPDF` on `(0, ∞)`
(corresponding to Eqs. (16) and (18) with cancelled rate powers in $\lambda_{e_4}$
and $\lambda_{e_5}$, resp. $\lambda_{e_6}$ and $\lambda_{e_7}$). -/
theorem dualHopPDF_eq_tsum (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    dualHopPDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam =
      (∑' s_2 : ℕ, ∑' e_4 : ℕ,
        (kappaMuSeriesCoeff κ_1 μ_1 m_1 avgSnr_1 s_2 *
          kappaMuSeriesCoeff κ_2 μ_2 m_2 avgSnr_2 e_4 *
          kappaMuRate κ_2 μ_2 avgSnr_2 ^ (-(μ_2 + (e_4 : ℝ)))) *
          lam ^ (μ_1 + (s_2 : ℝ) - 1) * Real.exp (-(kappaMuRate κ_1 μ_1 avgSnr_1 * lam)) *
          Real.upperIncompleteGamma (μ_2 + (e_4 : ℝ)) (kappaMuRate κ_2 μ_2 avgSnr_2 * lam)) +
      (∑' s_3 : ℕ, ∑' e_5 : ℕ,
        (kappaMuSeriesCoeff κ_1 μ_1 m_1 avgSnr_1 s_3 *
          kappaMuSeriesCoeff κ_2 μ_2 m_2 avgSnr_2 e_5 *
          kappaMuRate κ_1 μ_1 avgSnr_1 ^ (-(μ_1 + (s_3 : ℝ)))) *
          lam ^ (μ_2 + (e_5 : ℝ) - 1) * Real.exp (-(kappaMuRate κ_2 μ_2 avgSnr_2 * lam)) *
          Real.upperIncompleteGamma (μ_1 + (s_3 : ℝ)) (kappaMuRate κ_1 μ_1 avgSnr_1 * lam)) := by
  rw [dualHopPDF_apply, kappaMuShadowedPDF_of_pos hlam, kappaMuShadowedPDF_of_pos hlam,
    kappaMuCCDFSeries_apply, kappaMuCCDFSeries_apply]
  congr 1
  · rw [← tsum_mul_right]
    refine tsum_congr fun s_2 ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun e_4 ↦ ?_
    rw [show μ_1 - 1 + (s_2 : ℝ) = μ_1 + (s_2 : ℝ) - 1 by ring]
    ring
  · rw [← tsum_mul_left]
    refine tsum_congr fun s_3 ↦ ?_
    rw [← tsum_mul_right]
    refine tsum_congr fun e_5 ↦ ?_
    rw [show μ_2 - 1 + (e_5 : ℝ) = μ_2 + (e_5 : ℝ) - 1 by ring]
    ring

/-- Un-repaired dual-hop minimum-SNR PDF series matching Eq. (16) (lines 238–246 of
`main.tex`) and Eq. (18) (lines 259–267), which keeps the uncancelled rate power
`kappaMuRate κ_1 μ_1 avgSnr_1 ^ (-(μ_1 + s_2))` in $\lambda_{e_4}$ (resp. $\lambda_{e_6}$) and
`kappaMuRate κ_2 μ_2 avgSnr_2 ^ (-(μ_2 + e_5))` in $\lambda_{e_5}$ (resp. $\lambda_{e_7}$). -/
def dualHopPDFRaw (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) : ℝ :=
  (∑' s_2 : ℕ, ∑' e_4 : ℕ,
    (kappaMuSeriesCoeff κ_1 μ_1 m_1 avgSnr_1 s_2 *
      kappaMuSeriesCoeff κ_2 μ_2 m_2 avgSnr_2 e_4 *
      kappaMuRate κ_1 μ_1 avgSnr_1 ^ (-(μ_1 + (s_2 : ℝ))) *
      kappaMuRate κ_2 μ_2 avgSnr_2 ^ (-(μ_2 + (e_4 : ℝ)))) *
      lam ^ (μ_1 + (s_2 : ℝ) - 1) * Real.exp (-(kappaMuRate κ_1 μ_1 avgSnr_1 * lam)) *
      Real.upperIncompleteGamma (μ_2 + (e_4 : ℝ)) (kappaMuRate κ_2 μ_2 avgSnr_2 * lam)) +
  (∑' s_3 : ℕ, ∑' e_5 : ℕ,
    (kappaMuSeriesCoeff κ_1 μ_1 m_1 avgSnr_1 s_3 *
      kappaMuSeriesCoeff κ_2 μ_2 m_2 avgSnr_2 e_5 *
      kappaMuRate κ_1 μ_1 avgSnr_1 ^ (-(μ_1 + (s_3 : ℝ))) *
      kappaMuRate κ_2 μ_2 avgSnr_2 ^ (-(μ_2 + (e_5 : ℝ)))) *
      lam ^ (μ_2 + (e_5 : ℝ) - 1) * Real.exp (-(kappaMuRate κ_2 μ_2 avgSnr_2 * lam)) *
      Real.upperIncompleteGamma (μ_1 + (s_3 : ℝ)) (kappaMuRate κ_1 μ_1 avgSnr_1 * lam))

/-- Evaluation lemma for `dualHopPDFRaw`. -/
@[simp, grind =]
theorem dualHopPDFRaw_apply (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) :
    dualHopPDFRaw κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam =
      (∑' s_2 : ℕ, ∑' e_4 : ℕ,
        (kappaMuSeriesCoeff κ_1 μ_1 m_1 avgSnr_1 s_2 *
          kappaMuSeriesCoeff κ_2 μ_2 m_2 avgSnr_2 e_4 *
          kappaMuRate κ_1 μ_1 avgSnr_1 ^ (-(μ_1 + (s_2 : ℝ))) *
          kappaMuRate κ_2 μ_2 avgSnr_2 ^ (-(μ_2 + (e_4 : ℝ)))) *
          lam ^ (μ_1 + (s_2 : ℝ) - 1) * Real.exp (-(kappaMuRate κ_1 μ_1 avgSnr_1 * lam)) *
          Real.upperIncompleteGamma (μ_2 + (e_4 : ℝ)) (kappaMuRate κ_2 μ_2 avgSnr_2 * lam)) +
      (∑' s_3 : ℕ, ∑' e_5 : ℕ,
        (kappaMuSeriesCoeff κ_1 μ_1 m_1 avgSnr_1 s_3 *
          kappaMuSeriesCoeff κ_2 μ_2 m_2 avgSnr_2 e_5 *
          kappaMuRate κ_1 μ_1 avgSnr_1 ^ (-(μ_1 + (s_3 : ℝ))) *
          kappaMuRate κ_2 μ_2 avgSnr_2 ^ (-(μ_2 + (e_5 : ℝ)))) *
          lam ^ (μ_2 + (e_5 : ℝ) - 1) * Real.exp (-(kappaMuRate κ_2 μ_2 avgSnr_2 * lam)) *
          Real.upperIncompleteGamma (μ_1 + (s_3 : ℝ)) (kappaMuRate κ_1 μ_1 avgSnr_1 * lam)) := by
  simp only [dualHopPDFRaw]

private lemma halfRate_kappaMuSeriesCoeff (n : ℕ) :
    kappaMuSeriesCoeff 0 1 1 (1 / 2) n = if n = 0 then 2 else 0 := by
  cases n with
  | zero =>
    simp [kappaMuSeriesCoeff_apply, kappaMuAlpha1_apply, kappaMuAlpha3_apply]
  | succ n =>
    simp [kappaMuSeriesCoeff_apply, kappaMuAlpha3_apply]

/-- Concrete Rayleigh counterexample (`avgSnr = 1 / 2`, `lam = 1`) showing that `dualHopPDFRaw`
(Eq. (16), lines 238–246, and Eq. (18), lines 259–267) equals `2 * Real.exp (-4)` whereas
the true derivative `dualHopPDF` equals `4 * Real.exp (-4)`. -/
theorem dualHopPDFRaw_ne_dualHopPDF :
    dualHopPDFRaw 0 1 1 (1 / 2) 0 1 1 (1 / 2) 1 ≠
      dualHopPDF 0 1 1 (1 / 2) 0 1 1 (1 / 2) 1 := by
  have hrate : kappaMuRate 0 1 (1 / 2) = 2 := by
    simp [kappaMuRate_apply]
  have hgam : Real.upperIncompleteGamma 1 2 = Real.exp (-2) := by
    simp [Real.upperIncompleteGamma_one_left (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp_sq : Real.exp (-2) ^ 2 = Real.exp (-4) := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hraw : dualHopPDFRaw 0 1 1 (1 / 2) 0 1 1 (1 / 2) 1 = 2 * Real.exp (-4) := by
    rw [dualHopPDFRaw_apply]
    simp_rw [halfRate_kappaMuSeriesCoeff]
    rw [tsum_eq_single 0 (fun s hs ↦ by simp [hs]),
      tsum_eq_single 0 (fun e he ↦ by simp [he]),
      tsum_eq_single 0 (fun s hs ↦ by simp [hs]),
      tsum_eq_single 0 (fun e he ↦ by simp [he])]
    simp only [↓reduceIte, CharP.cast_eq_zero, add_zero, hrate, Real.rpow_neg_one, sub_self,
      Real.rpow_zero, mul_one, hgam]
    ring_nf
    rw [hexp_sq]
  have htrue : dualHopPDF 0 1 1 (1 / 2) 0 1 1 (1 / 2) 1 = 4 * Real.exp (-4) := by
    rw [dualHopPDF_eq_tsum _ _ _ _ _ _ _ _ zero_lt_one]
    simp_rw [halfRate_kappaMuSeriesCoeff]
    rw [tsum_eq_single 0 (fun s hs ↦ by simp [hs]),
      tsum_eq_single 0 (fun e he ↦ by simp [he]),
      tsum_eq_single 0 (fun s hs ↦ by simp [hs]),
      tsum_eq_single 0 (fun e he ↦ by simp [he])]
    simp only [↓reduceIte, CharP.cast_eq_zero, add_zero, hrate, Real.rpow_neg_one, sub_self,
      Real.rpow_zero, mul_one, hgam]
    ring_nf
    rw [hexp_sq]
  rw [hraw, htrue]
  linarith [Real.exp_pos (-4)]

/-! ### Single-Hop Erlang-Tail and Multinomial Partition Expansions -/

/-- Finite Erlang polynomial expansion of the $e$-th upper incomplete Gamma term of
`kappaMuCCDFSeries` for positive integer cluster parameter `μ ≥ 1` (Gradshteyn–Ryzhik 8.352.7). -/
theorem kappaMuCCDFTerm_eq_erlang {κ m avgSnr lam : ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) (e : ℕ) :
    kappaMuSeriesCoeff κ (μ : ℝ) m avgSnr e *
        kappaMuRate κ (μ : ℝ) avgSnr ^ (-((μ : ℝ) + (e : ℝ))) *
        Real.upperIncompleteGamma ((μ : ℝ) + (e : ℝ)) (kappaMuRate κ (μ : ℝ) avgSnr * lam) =
      ∑ r ∈ Finset.range (μ + e),
        kappaMuSeriesCoeff κ (μ : ℝ) m avgSnr e * ((μ + e - 1).factorial : ℝ) /
          ((r.factorial : ℝ) * kappaMuRate κ (μ : ℝ) avgSnr ^ (μ + e - r)) *
          lam ^ r * Real.exp (-(kappaMuRate κ (μ : ℝ) avgSnr * lam)) := by
  have hr : 0 < kappaMuRate κ (μ : ℝ) avgSnr := kappaMuRate_pos (Nat.cast_pos.2 hμ) hsnr hκ
  have hme : 1 ≤ μ + e := Nat.le_trans hμ (Nat.le_add_right μ e)
  have hsub : ((μ + e - 1 + 1 : ℕ) : ℝ) = (μ : ℝ) + (e : ℝ) := by
    rw [Nat.sub_add_cancel hme, Nat.cast_add]
  have hgam := Real.upperIncompleteGamma_nat_add_one (μ + e - 1) (mul_nonneg hr.le hlam)
  rw [hsub] at hgam
  rw [hgam, Nat.sub_add_cancel hme]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hrmem ↦ ?_
  have hrle : r ≤ μ + e :=
    Nat.le_of_lt_succ (Nat.le_trans (Finset.mem_range.1 hrmem) (Nat.le_succ _))
  have hrpow :
      kappaMuRate κ (μ : ℝ) avgSnr ^ (-((μ : ℝ) + (e : ℝ))) *
          kappaMuRate κ (μ : ℝ) avgSnr ^ r =
        1 / kappaMuRate κ (μ : ℝ) avgSnr ^ (μ + e - r) := by
    rw [← Real.rpow_natCast (kappaMuRate κ (μ : ℝ) avgSnr) r, ← Real.rpow_add hr,
      ← Real.rpow_natCast (kappaMuRate κ (μ : ℝ) avgSnr) (μ + e - r), one_div,
      ← Real.rpow_neg hr.le, Nat.cast_sub hrle, Nat.cast_add]
    congr 1
    ring
  rw [mul_pow]
  have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  have hrp : kappaMuRate κ (μ : ℝ) avgSnr ^ (μ + e - r) ≠ 0 := (pow_pos hr _).ne'
  calc
    kappaMuSeriesCoeff κ (μ : ℝ) m avgSnr e *
        kappaMuRate κ (μ : ℝ) avgSnr ^ (-((μ : ℝ) + (e : ℝ))) *
        (((μ + e - 1).factorial : ℝ) * Real.exp (-(kappaMuRate κ (μ : ℝ) avgSnr * lam)) *
          (kappaMuRate κ (μ : ℝ) avgSnr ^ r * lam ^ r / (r.factorial : ℝ)))
      = kappaMuSeriesCoeff κ (μ : ℝ) m avgSnr e * ((μ + e - 1).factorial : ℝ) *
          (kappaMuRate κ (μ : ℝ) avgSnr ^ (-((μ : ℝ) + (e : ℝ))) *
            kappaMuRate κ (μ : ℝ) avgSnr ^ r) / (r.factorial : ℝ) *
          lam ^ r * Real.exp (-(kappaMuRate κ (μ : ℝ) avgSnr * lam)) := by ring
    _ = _ := by
        rw [hrpow]
        field_simp [hfac, hrp]

/-- Summability of the individual Gamma-exponential terms of `kappaMuShadowedPDF` at `lam > 0`
for positive integer `μ ≥ 1`. -/
theorem summable_kappaMuPDFTerm {κ m avgSnr lam : ℝ} {μ : ℕ} (hμ : 1 ≤ μ) (hm : 0 < m)
    (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (hlam : 0 < lam) :
    Summable fun n : ℕ ↦
      kappaMuSeriesCoeff κ (μ : ℝ) m avgSnr n * Real.exp (-(kappaMuRate κ (μ : ℝ) avgSnr * lam)) *
        lam ^ ((μ : ℝ) - 1 + (n : ℝ)) := by
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.2 hμ
  have hμ_neg : ∀ kn : ℕ, (kn : ℝ) ≠ -(μ : ℝ) := fun kn ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) kn]
  have hchf := (SpecialFunctions.summable_confluentHypergeometric ℝ m (μ : ℝ) hμ_neg
    (kappaMuAlpha3 κ (μ : ℝ) m avgSnr * lam)).mul_left
    (kappaMuAlpha1 κ (μ : ℝ) m avgSnr * Real.exp (-(kappaMuRate κ (μ : ℝ) avgSnr * lam)) *
      lam ^ ((μ : ℝ) - 1))
  refine hchf.congr fun n ↦ ?_
  rw [confluentHypergeometricCoefficient_real_eq, kappaMuSeriesCoeff_apply,
    gamma_add_nat_eq_mul_ascPochhammer hm n,
    gamma_add_nat_eq_mul_ascPochhammer hμ_pos n, smul_eq_mul, mul_pow, Real.rpow_add hlam,
    Real.rpow_natCast]
  have hGμ : Real.Gamma (μ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hμ_pos).ne'
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hPμ : (ascPochhammer ℝ n).eval (μ : ℝ) ≠ 0 := (ascPochhammer_pos n (μ : ℝ) hμ_pos).ne'
  have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp [hGμ, hGm, hPμ, hfact]

private def orderStatTupleEquiv (μ_1 μ_2 : ℕ) :
    OrderStatTupleIndex μ_1 μ_2 ≃
      Σ (p : ℕ × ℕ), Fin (μ_1 + p.1) × Fin (μ_2 + p.2) where
  toFun idx := ⟨(idx.1.1, idx.1.2.1), ⟨idx.1.2.2.1, idx.2.1⟩, ⟨idx.1.2.2.2, idx.2.2⟩⟩
  invFun q := ⟨(q.1.1, q.1.2, q.2.1.1, q.2.2.1), q.2.1.2, q.2.2.2⟩
  left_inv idx := by cases idx; rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl

private lemma hasSum_tupleErlang {μ_1 μ_2 : ℕ} {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1) (hκ_1 : 0 ≤ κ_1)
    (hμ_2 : 1 ≤ μ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (hκ_2 : 0 ≤ κ_2) (hlam : 0 ≤ lam) :
    HasSum (fun idx : OrderStatTupleIndex μ_1 μ_2 ↦
        tupleErlangCoeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 idx *
          lam ^ (idx.1.2.2.1 + idx.1.2.2.2) *
          Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 +
            kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) * lam)))
      (kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
        kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) := by
  let rA : ℝ := kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1
  let rB : ℝ := kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2
  let a1 : ℕ → ℕ → ℝ := fun e_1 r_1 ↦
    kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 e_1 * ((μ_1 + e_1 - 1).factorial : ℝ) /
      ((r_1.factorial : ℝ) * rA ^ (μ_1 + e_1 - r_1)) * lam ^ r_1 * Real.exp (-(rA * lam))
  let a2 : ℕ → ℕ → ℝ := fun e_2 r_2 ↦
    kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_2 * ((μ_2 + e_2 - 1).factorial : ℝ) /
      ((r_2.factorial : ℝ) * rB ^ (μ_2 + e_2 - r_2)) * lam ^ r_2 * Real.exp (-(rB * lam))
  have hr1 : 0 < rA := kappaMuRate_pos (Nat.cast_pos.2 hμ_1) hsnr_1 hκ_1
  have hr2 : 0 < rB := kappaMuRate_pos (Nat.cast_pos.2 hμ_2) hsnr_2 hκ_2
  have ha1_nn : ∀ e_1 r_1, 0 ≤ a1 e_1 r_1 := fun e_1 r_1 ↦ by
    have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 e_1; positivity
  have ha2_nn : ∀ e_2 r_2, 0 ≤ a2 e_2 r_2 := fun e_2 r_2 ↦ by
    have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 e_2; positivity
  have hs1 : Summable fun e_1 ↦ ∑ r_1 ∈ Finset.range (μ_1 + e_1), a1 e_1 r_1 :=
    (summable_kappaMuCCDFTerm (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 lam).congr
      (kappaMuCCDFTerm_eq_erlang hμ_1 hsnr_1 hκ_1 hlam)
  have hs2 : Summable fun e_2 ↦ ∑ r_2 ∈ Finset.range (μ_2 + e_2), a2 e_2 r_2 :=
    (summable_kappaMuCCDFTerm (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 lam).congr
      (kappaMuCCDFTerm_eq_erlang hμ_2 hsnr_2 hκ_2 hlam)
  have hs1_n : Summable fun e_1 ↦ ‖∑ r_1 ∈ Finset.range (μ_1 + e_1), a1 e_1 r_1‖ :=
    hs1.congr fun e_1 ↦ (Real.norm_of_nonneg (Finset.sum_nonneg fun r_1 _ ↦ ha1_nn e_1 r_1)).symm
  have hs2_n : Summable fun e_2 ↦ ‖∑ r_2 ∈ Finset.range (μ_2 + e_2), a2 e_2 r_2‖ :=
    hs2.congr fun e_2 ↦ (Real.norm_of_nonneg (Finset.sum_nonneg fun r_2 _ ↦ ha2_nn e_2 r_2)).symm
  have hprod_sum := summable_mul_of_summable_norm hs1_n hs2_n
  have hprod_eq :
      kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
          kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam =
        ∑' p : ℕ × ℕ,
          (∑ r_1 ∈ Finset.range (μ_1 + p.1), a1 p.1 r_1) *
            (∑ r_2 ∈ Finset.range (μ_2 + p.2), a2 p.2 r_2) := by
    rw [kappaMuCCDFSeries_apply, kappaMuCCDFSeries_apply,
      tsum_congr (kappaMuCCDFTerm_eq_erlang hμ_1 hsnr_1 hκ_1 hlam),
      tsum_congr (kappaMuCCDFTerm_eq_erlang hμ_2 hsnr_2 hκ_2 hlam),
      tsum_mul_tsum_of_summable_norm hs1_n hs2_n]
  let G : (Σ (p : ℕ × ℕ), Fin (μ_1 + p.1) × Fin (μ_2 + p.2)) → ℝ :=
    fun q ↦ a1 q.1.1 q.2.1.1 * a2 q.1.2 q.2.2.1
  have hinner : ∀ p : ℕ × ℕ,
      ∑' r : Fin (μ_1 + p.1) × Fin (μ_2 + p.2), G ⟨p, r⟩ =
        (∑ r_1 ∈ Finset.range (μ_1 + p.1), a1 p.1 r_1) *
          (∑ r_2 ∈ Finset.range (μ_2 + p.2), a2 p.2 r_2) := by
    intro p
    rw [tsum_fintype, Fintype.sum_prod_type]
    have hsum1 :
        ∑ x : Fin (μ_1 + p.1), ∑ y : Fin (μ_2 + p.2), G ⟨p, x, y⟩ =
          ∑ x : Fin (μ_1 + p.1), ∑ r_2 ∈ Finset.range (μ_2 + p.2), a1 p.1 x.1 * a2 p.2 r_2 :=
      Finset.sum_congr rfl fun x _ ↦
        Fin.sum_univ_eq_sum_range (fun r_2 ↦ a1 p.1 x.1 * a2 p.2 r_2) (μ_2 + p.2)
    rw [hsum1, Fin.sum_univ_eq_sum_range
      (fun r_1 ↦ ∑ r_2 ∈ Finset.range (μ_2 + p.2), a1 p.1 r_1 * a2 p.2 r_2) (μ_1 + p.1),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun r_1 _ ↦ (Finset.mul_sum _ _ _).symm
  have hG_sum : Summable G :=
    (summable_sigma_of_nonneg (fun q ↦ mul_nonneg (ha1_nn _ _) (ha2_nn _ _))).2
      ⟨fun _ ↦ (hasSum_fintype _).summable, hprod_sum.congr fun p ↦ (hinner p).symm⟩
  have hG_hasSum : HasSum G
      (kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
        kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) := by
    have hts : ∑' q, G q =
        kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
          kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam := by
      rw [hG_sum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable), hprod_eq]
      exact tsum_congr hinner
    exact hts ▸ hG_sum.hasSum
  have hcongr : HasSum
      (fun q : Σ (p : ℕ × ℕ), Fin (μ_1 + p.1) × Fin (μ_2 + p.2) ↦
        (fun idx : OrderStatTupleIndex μ_1 μ_2 ↦
          tupleErlangCoeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 idx *
            lam ^ (idx.1.2.2.1 + idx.1.2.2.2) * Real.exp (-((rA + rB) * lam)))
          ((orderStatTupleEquiv μ_1 μ_2).symm q))
      (kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
        kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) := by
    refine hG_hasSum.congr_fun fun ⟨⟨e_1, e_2⟩, ⟨r_1, hr1_lt⟩, ⟨r_2, hr2_lt⟩⟩ ↦ ?_
    dsimp only [G, a1, a2]
    have hsymm : (orderStatTupleEquiv μ_1 μ_2).symm
        ⟨(e_1, e_2), ⟨r_1, hr1_lt⟩, ⟨r_2, hr2_lt⟩⟩ =
        ⟨(e_1, e_2, r_1, r_2), hr1_lt, hr2_lt⟩ := rfl
    rw [hsymm, tupleErlangCoeff_apply]
    have hexp :
        Real.exp (-(rA * lam)) * Real.exp (-(rB * lam)) = Real.exp (-((rA + rB) * lam)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [pow_add, ← hexp]
    dsimp only [rA, rB]
    ring
  exact ((orderStatTupleEquiv μ_1 μ_2).symm.hasSum_iff).1 hcongr

private lemma hasSum_finsupp_multinomial_pow {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hsum : Summable f) (k : ℕ) :
    HasSum (fun g : { g : ι →₀ ℕ // g.sum (fun _ v ↦ v) = k } ↦
        (g.1.multinomial : ℝ) * g.1.prod (fun i v ↦ f i ^ v))
      ((∑' i : ι, f i) ^ k) := by
  classical
  let term : { g : ι →₀ ℕ // g.sum (fun _ v ↦ v) = k } → ℝ :=
    fun g ↦ (g.1.multinomial : ℝ) * g.1.prod (fun i v ↦ f i ^ v)
  have hterm_nn : ∀ g, 0 ≤ term g := fun g ↦
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hf _) _)
  let finPart : ∀ (s : Finset ι) (m : s.piAntidiag k),
      { g : ι →₀ ℕ // g.sum (fun _ v ↦ v) = k } := fun s m ↦
    ⟨Finsupp.onFinset s m.1 (fun i hm_ne ↦ (Finset.mem_piAntidiag.1 m.2).2 i hm_ne),
      by
        rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl)]
        exact (Finset.mem_piAntidiag.1 m.2).1⟩
  have hfinPart_inj : ∀ s : Finset ι, Function.Injective (finPart s) := fun s m₁ m₂ h ↦ by
    ext i; exact DFunLike.congr_fun (congrArg Subtype.val h) i
  have hfinPart_term : ∀ (s : Finset ι) (m : s.piAntidiag k),
      term (finPart s m) = (Nat.multinomial s m.1 : ℝ) * ∏ i ∈ s, f i ^ m.1 i := by
    intro s ⟨m, hm⟩
    dsimp only [term, finPart]
    have hsupp : (Finsupp.onFinset s m (Finset.mem_piAntidiag.1 hm).2).support ⊆ s :=
      Finsupp.support_onFinset_subset
    rw [Finsupp.multinomial_eq_of_support_subset hsupp,
      Nat.multinomial_congr (fun i _ ↦ Finsupp.onFinset_apply),
      Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ ↦ pow_zero _)]
    simp only [Finsupp.onFinset_apply]
  have hfinPart_sum : ∀ s : Finset ι,
      ∑ g ∈ (s.piAntidiag k).attach.image (finPart s), term g = (∑ i ∈ s, f i) ^ k := by
    intro s
    rw [Finset.sum_image (fun a _ b _ h ↦ hfinPart_inj s h)]
    have hattach :
        ∑ x ∈ (s.piAntidiag k).attach, term (finPart s x) =
          ∑ x ∈ (s.piAntidiag k).attach, (Nat.multinomial s x.1 : ℝ) * ∏ i ∈ s, f i ^ x.1 i :=
      Finset.sum_congr rfl fun x _ ↦ hfinPart_term s x
    rw [hattach, Finset.sum_attach (s.piAntidiag k)
      (fun m ↦ (Nat.multinomial s m : ℝ) * ∏ i ∈ s, f i ^ m i),
      ← Finset.sum_pow_eq_sum_piAntidiag]
  have hfin_le : ∀ u : Finset { g : ι →₀ ℕ // g.sum (fun _ v ↦ v) = k },
      ∑ g ∈ u, term g ≤ (∑' i : ι, f i) ^ k := by
    intro u
    let s : Finset ι := u.biUnion fun g ↦ g.1.support
    have hu_sub : u ⊆ (s.piAntidiag k).attach.image (finPart s) := by
      intro ⟨g, hg⟩ hgu
      have hgsupp : g.support ⊆ s := Finset.subset_biUnion_of_mem (fun x ↦ x.1.support) hgu
      have hg_anti : ⇑g ∈ s.piAntidiag k := by
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, fun i hi ↦ ?_⟩
        · rw [← hg]
          exact (Finsupp.sum_of_support_subset g hgsupp (fun _ v ↦ v) (fun _ _ ↦ rfl)).symm
        · exact hgsupp (Finsupp.mem_support_iff.2 hi)
      refine Finset.mem_image.2 ⟨⟨⇑g, hg_anti⟩, Finset.mem_attach _ _, ?_⟩
      ext i
      rfl
    exact (Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun g _ _ ↦ hterm_nn g).trans
      ((hfinPart_sum s).symm ▸ pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hf i)
        (hsum.sum_le_tsum s fun i _ ↦ hf i) k)
  have hterm_sum : Summable term := summable_of_sum_le hterm_nn hfin_le
  have hle : ∑' g, term g ≤ (∑' i : ι, f i) ^ k := Real.tsum_le_of_sum_le hterm_nn hfin_le
  have hge : (∑' i : ι, f i) ^ k ≤ ∑' g, term g := by
    refine le_of_tendsto (hsum.hasSum.pow k) (Eventually.of_forall fun s ↦ ?_)
    rw [← hfinPart_sum s]
    exact hterm_sum.sum_le_tsum _ (fun g _ ↦ hterm_nn g)
  exact le_antisymm hle hge ▸ hterm_sum.hasSum

/-- Multinomial `HasSum` expansion of the $k$-th power of the product of two single-hop CCDF
series `(kappaMuCCDFSeries ... * kappaMuCCDFSeries ...) ^ k` over `multinomialPartitionSet`. -/
theorem hasSum_multinomialPartition {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1) (hκ_1 : 0 ≤ κ_1)
    (hμ_2 : 1 ≤ μ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2) (hκ_2 : 0 ≤ κ_2)
    (hlam : 0 ≤ lam) (k : ℕ) :
    HasSum (fun g : multinomialPartitionSet μ_1 μ_2 k ↦
        multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
          lam ^ multinomialPowerSum g.1 *
          Real.exp (-(multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
            (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 * lam)))
      ((kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
        kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) ^ k) := by
  let rA : ℝ := kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1
  let rB : ℝ := kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2
  let f : OrderStatTupleIndex μ_1 μ_2 → ℝ := fun idx ↦
    tupleErlangCoeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 idx *
      lam ^ (idx.1.2.2.1 + idx.1.2.2.2) * Real.exp (-((rA + rB) * lam))
  have hf_nn : ∀ idx, 0 ≤ f idx := fun idx ↦ by
    dsimp only [f]
    rw [tupleErlangCoeff_apply]
    have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 idx.1.1
    have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 idx.1.2.1
    have := kappaMuRate_pos (Nat.cast_pos.2 hμ_1) hsnr_1 hκ_1
    have := kappaMuRate_pos (Nat.cast_pos.2 hμ_2) hsnr_2 hκ_2
    positivity
  have hf_sum := hasSum_tupleErlang hμ_1 hm_1 hsnr_1 hκ_1 hμ_2 hm_2 hsnr_2 hκ_2 hlam
  have hmult := hasSum_finsupp_multinomial_pow f hf_nn hf_sum.summable k
  rw [hf_sum.tsum_eq] at hmult
  let ePart : multinomialPartitionSet μ_1 μ_2 k ≃
      { g : OrderStatTupleIndex μ_1 μ_2 →₀ ℕ // g.sum (fun _ v ↦ v) = k } :=
    Equiv.subtypeEquivRight fun _ ↦ mem_multinomialPartitionSet_iff
  have hmult' := (ePart.hasSum_iff).2 hmult
  refine hmult'.congr_fun fun g ↦ ?_
  have hsplit :
      g.1.prod (fun idx v ↦ f idx ^ v) =
        g.1.prod (fun idx v ↦
            tupleErlangCoeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 idx ^ v) *
          lam ^ multinomialPowerSum g.1 *
          Real.exp (-(multinomialRateSum rA rB g.1 * lam)) := by
    have h1 :
        g.1.prod (fun idx v ↦ f idx ^ v) =
          g.1.prod (fun idx v ↦
            tupleErlangCoeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 idx ^ v *
              (lam ^ ((idx.1.2.2.1 + idx.1.2.2.2) * v) *
                Real.exp (-((rA + rB) * (v : ℝ) * lam)))) := by
      refine Finsupp.prod_congr fun idx _ ↦ ?_
      dsimp only [f]
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_assoc]
      congr 2
      exact congrArg Real.exp (by ring)
    rw [h1, Finsupp.prod_mul, Finsupp.prod_mul]
    have hp : g.1.prod (fun idx v ↦ lam ^ ((idx.1.2.2.1 + idx.1.2.2.2) * v)) =
        lam ^ multinomialPowerSum g.1 := by
      rw [Finsupp.prod, multinomialPowerSum_apply, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    have he : g.1.prod (fun idx v ↦ Real.exp (-((rA + rB) * (v : ℝ) * lam))) =
        Real.exp (-(multinomialRateSum rA rB g.1 * lam)) := by
      rw [Finsupp.prod, ← Real.exp_sum, multinomialRateSum_apply, Finsupp.sum, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
    rw [hp, he, mul_assoc]
  rw [multinomialTupleWeight_apply]
  change _ = (g.1.multinomial : ℝ) * g.1.prod (fun idx v ↦ f idx ^ v)
  rw [hsplit]
  ring

end Papers.arxiv_2106_08810

end

