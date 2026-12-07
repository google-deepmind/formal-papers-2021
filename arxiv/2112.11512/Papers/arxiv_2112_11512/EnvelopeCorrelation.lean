module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Gamma
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation
public import TauCeti.Probability.Distributions.Chi.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Envelope Correlation of Proper Complex Gaussian Channels

This module formalizes the bivariate Rayleigh envelope correlation analysis, complete elliptic
integral representations, monotonicity and range bounds, and the envelope correlation matrix
$\bar{\mathbf{R}}$ from Section III-A and Appendices A and B of Wang, Badiu, Chen, and Coon,
*Performance Analysis of IOS-Assisted NOMA System with Channel Correlation and Phase Errors*
(`arXiv:2112.11512v2`).

All definitions and theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_11512.ellipticKParam`, `Papers.arxiv_2112_11512.ellipticEParam`:
  parameter-form complete elliptic integrals $K(x) = K_{\mathrm{mod}}(\sqrt{x})$ and
  $E(x) = E_{\mathrm{mod}}(\sqrt{x})$ for $x = k^2 \in [0, 1]$.
* `Papers.arxiv_2112_11512.envelopeCorrModulus`, `Papers.arxiv_2112_11512.envelopeCorr`:
  the bivariate Rayleigh envelope correlation function
  $f(x) = (\frac{x}{2} - \frac{1}{2}) K(x) + E(x)$ for $x < 1$ with continuous extension
  $f(1) = 1$.
* `Papers.arxiv_2112_11512.strictMonoOn_envelopeCorr`,
  `Papers.arxiv_2112_11512.continuousOn_envelopeCorr`,
  `Papers.arxiv_2112_11512.pi_div_four_le_envelopeCorr`,
  `Papers.arxiv_2112_11512.envelopeCorr_le_one`:
  strict monotonicity, continuity, and $[\pi/4, 1]$ bounds for the envelope correlation function.
* `Papers.arxiv_2112_11512.bivariateRealCovMatrix`,
  `Papers.arxiv_2112_11512.det_bivariateRealCovMatrix`,
  `Papers.arxiv_2112_11512.inv_bivariateRealCovMatrix`:
  the $4 \times 4$ real covariance matrix of a bivariate proper complex Gaussian pair, its
  determinant $(\tau^2 - \tau_1^2 - \tau_2^2)^2$, and its explicit inverse.
* `Papers.arxiv_2112_11512.prop1_envelope_corr`,
  `Papers.arxiv_2112_11512.prop1_envelope_corr_of_lt_one`,
  `Papers.arxiv_2112_11512.prop1_envelope_corr_diag`,
  `Papers.arxiv_2112_11512.cor1_envelope_corr_bounds`:
  closed-form evaluation and $[\pi/4, 1]$ bounds for $\mathbb{E}[|w_n||w_i|]$ under any
  unit-variance proper complex Gaussian law.
* `Papers.arxiv_2112_11512.envelopeCorrMatrix`,
  `Papers.arxiv_2112_11512.trace_mul_self_envelopeCorrMatrix`,
  `Papers.arxiv_2112_11512.expectedCompositeGain`,
  `Papers.arxiv_2112_11512.rateTUpperBound`,
  `Papers.arxiv_2112_11512.omaRateUpperBound`,
  `Papers.arxiv_2112_11512.rateREffGain`,
  `Papers.arxiv_2112_11512.rateRUpperBoundFromGains`,
  `Papers.arxiv_2112_11512.rateRUpperBound`:
  the envelope correlation matrix $\bar{\mathbf{R}}$ and closed-form Section III rate upper bounds.

## Source correspondence

* Section III-A Proposition 1 (`\label{prop11}`, Eq. (28)–(29)) ↔
  `prop1_envelope_corr`, `prop1_envelope_corr_of_lt_one`, `prop1_envelope_corr_diag`.
* Section III-A Corollary 1 ↔ `cor1_envelope_corr_bounds`.
* Section III-A & III-B closed-form upper bounds (`\label{r_t_*}`, Eq. (38)) ↔
  `envelopeCorrMatrix`, `expectedCompositeGain`, `rateTUpperBound`, `omaRateUpperBound`,
  `rateREffGain`, `rateRUpperBoundFromGains`, `rateRUpperBound`.
* Appendix A (Eq. (A.1)–(A.21)) ↔ `bivariateRealCovMatrix`, `det_bivariateRealCovMatrix`,
  `inv_bivariateRealCovMatrix`, `integral_norm_mul_norm_bivariate_properComplexGaussian`.
* Appendix B (Eq. (B.1)–(B.3)) ↔ `hasDerivAt_envelopeCorrModulus`, `strictMonoOn_envelopeCorr`,
  `continuousOn_envelopeCorr`, `pi_div_four_le_envelopeCorr`, `envelopeCorr_le_one`.
* Appendix C trace identity (Eq. (C.2)) ↔ `trace_mul_self_envelopeCorrMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set intervalIntegral
open scoped Topology Matrix ENNReal ComplexOrder

namespace Papers.arxiv_2112_11512

/-! ### Section 1: Parameter-form Complete Elliptic Integrals and Envelope Correlation Function -/

/-- Complete elliptic integral of the first kind parameterized by $x = k^2 \in [0, 1)$,
defined via Legendre's modulus integral as $K_{\mathrm{param}}(x) = K(\sqrt{x})$. -/
def ellipticKParam (x : ℝ) : ℝ := TauCeti.Real.legendreK (Real.sqrt x)

theorem ellipticKParam_def (x : ℝ) :
    ellipticKParam x = TauCeti.Real.legendreK (Real.sqrt x) := (rfl)

/-- Complete elliptic integral of the second kind parameterized by $x = k^2 \in [0, 1]$,
defined via Legendre's modulus integral as $E_{\mathrm{param}}(x) = E(\sqrt{x})$. -/
def ellipticEParam (x : ℝ) : ℝ := TauCeti.Real.legendreEc (Real.sqrt x)

theorem ellipticEParam_def (x : ℝ) :
    ellipticEParam x = TauCeti.Real.legendreEc (Real.sqrt x) := (rfl)

@[simp] theorem ellipticKParam_zero : ellipticKParam 0 = Real.pi / 2 := by simp [ellipticKParam]
@[simp] theorem ellipticEParam_zero : ellipticEParam 0 = Real.pi / 2 := by simp [ellipticEParam]
@[simp] theorem ellipticEParam_one : ellipticEParam 1 = 1 := by simp [ellipticEParam]

@[simp] theorem ellipticKParam_sq (k : ℝ) :
    ellipticKParam (k ^ 2) = TauCeti.Real.legendreK k := by
  simp [ellipticKParam, Real.sqrt_sq_eq_abs]

@[simp] theorem ellipticEParam_sq (k : ℝ) :
    ellipticEParam (k ^ 2) = TauCeti.Real.legendreEc k := by
  simp [ellipticEParam, Real.sqrt_sq_eq_abs]

/-- The bivariate Rayleigh envelope correlation function as a function of the modulus $k$:
$g(k) = \frac{k^2 - 1}{2} K(k) + E(k)$ for $|k| < 1$, continuously extended by $1$ for
$|k| \ge 1$. -/
def envelopeCorrModulus (k : ℝ) : ℝ :=
  if 1 ≤ |k| then 1
  else ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k

theorem envelopeCorrModulus_def (k : ℝ) :
    envelopeCorrModulus k =
      if 1 ≤ |k| then 1
      else ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k := (rfl)

/-- The bivariate Rayleigh envelope correlation function parameterized by
$x = |\mathbb{E}[w_n w_i^*]|^2 = k^2$:
$f(x) = (\frac{x}{2} - \frac{1}{2}) K_{\mathrm{param}}(x) + E_{\mathrm{param}}(x)$ for $x < 1$,
continuously extended by $1$ for $x \ge 1$. -/
def envelopeCorr (x : ℝ) : ℝ :=
  if 1 ≤ x then 1
  else (x / 2 - 1 / 2) * ellipticKParam x + ellipticEParam x

theorem envelopeCorr_def (x : ℝ) :
    envelopeCorr x =
      if 1 ≤ x then 1
      else (x / 2 - 1 / 2) * ellipticKParam x + ellipticEParam x := (rfl)

theorem envelopeCorrModulus_of_abs_lt_one {k : ℝ} (hk : |k| < 1) :
    envelopeCorrModulus k =
      ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k := by
  rw [envelopeCorrModulus, ite_eq_right (not_le.mpr hk)]

theorem envelopeCorrModulus_of_one_le_abs {k : ℝ} (hk : 1 ≤ |k|) :
    envelopeCorrModulus k = 1 := by
  rw [envelopeCorrModulus, ite_eq_left hk]

@[simp] theorem envelopeCorrModulus_neg (k : ℝ) :
    envelopeCorrModulus (-k) = envelopeCorrModulus k := by simp [envelopeCorrModulus]

@[simp] theorem envelopeCorrModulus_abs (k : ℝ) :
    envelopeCorrModulus |k| = envelopeCorrModulus k := by simp [envelopeCorrModulus]

@[simp] theorem envelopeCorrModulus_zero : envelopeCorrModulus 0 = Real.pi / 4 := by
  rw [envelopeCorrModulus_of_abs_lt_one (by simp)]; simp; ring

@[simp] theorem envelopeCorrModulus_one : envelopeCorrModulus 1 = 1 :=
  envelopeCorrModulus_of_one_le_abs (by simp)

theorem envelopeCorr_of_lt_one {x : ℝ} (hx : x < 1) :
    envelopeCorr x = (x / 2 - 1 / 2) * ellipticKParam x + ellipticEParam x := by
  rw [envelopeCorr, ite_eq_right (not_le.mpr hx)]

theorem envelopeCorr_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    envelopeCorr x = 1 := by
  rw [envelopeCorr, ite_eq_left hx]

@[simp] theorem envelopeCorr_zero : envelopeCorr 0 = Real.pi / 4 := by
  rw [envelopeCorr_of_lt_one zero_lt_one]; simp; ring

@[simp] theorem envelopeCorr_one : envelopeCorr 1 = 1 :=
  envelopeCorr_of_one_le le_rfl

theorem envelopeCorr_sq_eq_envelopeCorrModulus (k : ℝ) :
    envelopeCorr (k ^ 2) = envelopeCorrModulus k := by
  by_cases hk : |k| < 1
  · have hk2 : k ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    rw [envelopeCorr_of_lt_one hk2, envelopeCorrModulus_of_abs_lt_one hk,
      ellipticKParam_sq, ellipticEParam_sq]; ring
  · push Not at hk
    have hk2 : 1 ≤ k ^ 2 := by
      calc (1 : ℝ) = 1 ^ 2 := by ring
        _ ≤ |k| ^ 2 := pow_le_pow_left₀ zero_le_one hk 2
        _ = k ^ 2 := sq_abs k
    rw [envelopeCorr_of_one_le hk2, envelopeCorrModulus_of_one_le_abs hk]

theorem envelopeCorr_sq {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    envelopeCorr (k ^ 2) =
      ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k := by
  rw [envelopeCorr_sq_eq_envelopeCorrModulus,
    envelopeCorrModulus_of_abs_lt_one (by rwa [abs_of_nonneg hk0])]

theorem envelopeCorr_eq_envelopeCorrModulus_sqrt {x : ℝ} (hx : 0 ≤ x) :
    envelopeCorr x = envelopeCorrModulus (Real.sqrt x) := by
  conv_lhs => rw [← Real.sq_sqrt hx]
  exact envelopeCorr_sq_eq_envelopeCorrModulus (Real.sqrt x)

/-! ### Section 2: Monotonicity, Continuity, and Range Bounds (Appendix B and Corollary 1) -/

/-- For any nonzero modulus $k$ with $k^2 < 1$, $(1 - k^2) K(k) < E(k)$. -/
theorem one_sub_sq_mul_legendreK_lt_legendreEc {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) :
    (1 - k ^ 2) * TauCeti.Real.legendreK k < TauCeti.Real.legendreEc k := by
  rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreEc_def,
    TauCeti.Real.legendreF_def, TauCeti.Real.legendreE_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    pi_div_two_pos
    (continuousOn_const.mul (TauCeti.Real.continuous_legendreF_integrand hk).continuousOn)
    (TauCeti.Real.continuous_legendreE_integrand k).continuousOn ?_ ?_
  · intro θ _
    have hpos : 0 < 1 - k ^ 2 * sin θ ^ 2 := by
      have hsin : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ; nlinarith [sq_nonneg k]
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, ← Real.sqrt_eq_rpow,
      mul_inv_le_iff₀ (Real.sqrt_pos.2 hpos)]
    nlinarith [Real.sq_sqrt hpos.le, mul_nonneg (sq_nonneg k) (sub_nonneg.2 (sin_sq_le_one θ))]
  · refine ⟨0, ⟨le_rfl, pi_div_two_pos.le⟩, ?_⟩
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk₀
    simp only [sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, one_rpow, mul_one]; linarith

/-- Derivative of the modulus-form envelope correlation function on $0 < |k| < 1$. -/
theorem hasDerivAt_envelopeCorrModulus_aux {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) :
    HasDerivAt
      (fun k : ℝ ↦ ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k)
      ((TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) / (2 * k)) k := by
  have h1 : HasDerivAt (fun k : ℝ ↦ (k ^ 2 - 1) / 2) k k := by
    convert (((hasDerivAt_pow 2 k).sub_const 1).div_const 2) using 1; ring
  refine ((h1.mul (TauCeti.Real.hasDerivAt_legendreK hk)).add
    (TauCeti.Real.hasDerivAt_legendreEc hk)).congr_deriv ?_
  have h1k : 1 - k ^ 2 ≠ 0 := by linarith
  field_simp; ring

theorem hasDerivAt_envelopeCorrModulus {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt envelopeCorrModulus
      ((TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) / (2 * k)) k := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  refine (hasDerivAt_envelopeCorrModulus_aux hk.1.ne' hk2).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hk] with x hx
  exact envelopeCorrModulus_of_abs_lt_one (by rw [abs_of_pos hx.1]; exact hx.2)

/-- As $k \to 1^-$, $(1 - k^2) K(k) \to 0$. -/
theorem tendsto_one_sub_sq_mul_legendreK_nhdsLT_one :
    Tendsto (fun k : ℝ ↦ (1 - k ^ 2) * TauCeti.Real.legendreK k) (𝓝[<] 1) (𝓝 0) := by
  have hupper : Tendsto (fun k : ℝ ↦ (Real.pi / 2) * Real.sqrt (1 - k ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous fun k : ℝ ↦ (Real.pi / 2) * Real.sqrt (1 - k ^ 2) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
    have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
    exact mul_nonneg (by linarith) (TauCeti.Real.legendreK_pos hk2).le
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
    have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
    have hpos : 0 < 1 - k ^ 2 := by linarith
    calc (1 - k ^ 2) * TauCeti.Real.legendreK k
        ≤ (1 - k ^ 2) * (Real.pi / 2 / Real.sqrt (1 - k ^ 2)) :=
          mul_le_mul_of_nonneg_left (TauCeti.Real.legendreK_le_pi_div_two_div_sqrt hk2) hpos.le
      _ = (Real.pi / 2) * Real.sqrt (1 - k ^ 2) := by
          have hne : Real.sqrt (1 - k ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
          apply mul_right_cancel₀ hne
          rw [mul_div_assoc', div_mul_cancel₀ _ hne, mul_assoc, ← sq, Real.sq_sqrt hpos.le]; ring

/-- As $k \to 1^-$, $\frac{k^2 - 1}{2} K(k) + E(k) \to 1$. -/
theorem tendsto_envelopeCorrModulus_nhdsLT_one :
    Tendsto
      (fun k : ℝ ↦ ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k)
      (𝓝[<] 1) (𝓝 1) := by
  have h1 : Tendsto (fun k : ℝ ↦ ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k)
      (𝓝[<] 1) (𝓝 0) := by
    have h := tendsto_one_sub_sq_mul_legendreK_nhdsLT_one.const_mul (-1 / 2 : ℝ)
    simp only [mul_zero] at h
    exact h.congr fun k ↦ by ring
  have h2 : Tendsto TauCeti.Real.legendreEc (𝓝[<] 1) (𝓝 1) := by
    simpa [TauCeti.Real.legendreEc_one] using
      (TauCeti.Real.continuous_legendreEc.tendsto 1).mono_left nhdsWithin_le_nhds
  simpa using h1.add h2

/-- The modulus-form envelope correlation function is continuous on $[0, 1]$. -/
theorem continuousOn_envelopeCorrModulus :
    ContinuousOn envelopeCorrModulus (Icc 0 1) := by
  intro k hk
  rcases hk.2.eq_or_lt with rfl | hk1
  · have hlim : Tendsto envelopeCorrModulus (𝓝[<] 1) (𝓝 (envelopeCorrModulus 1)) := by
      rw [envelopeCorrModulus_one]
      refine tendsto_envelopeCorrModulus_nhdsLT_one.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact (envelopeCorrModulus_of_abs_lt_one (by rw [abs_of_pos hx.1]; exact hx.2)).symm
    have hsub : Icc (0 : ℝ) 1 ⊆ Iio 1 ∪ {1} := fun x hx ↦
      hx.2.lt_or_eq.imp id mem_singleton_iff.mpr
    have hsup : Tendsto envelopeCorrModulus (𝓝[Iio 1 ∪ {1}] 1) (𝓝 (envelopeCorrModulus 1)) := by
      rw [nhdsWithin_union, nhdsWithin_singleton]; exact hlim.sup (tendsto_pure_nhds _ _)
    exact hsup.mono_left (nhdsWithin_mono 1 hsub)
  · have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk1]
    have hcont : ContinuousAt
        (fun x : ℝ ↦ ((x ^ 2 - 1) / 2) * TauCeti.Real.legendreK x + TauCeti.Real.legendreEc x)
        k :=
      (ContinuousAt.mul (by fun_prop)
        (TauCeti.Real.continuousOn_legendreK.continuousAt
          ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hk2))).add
        TauCeti.Real.continuous_legendreEc.continuousAt
    have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
    have hk_mem : k ∈ {x : ℝ | |x| < 1} := by change |k| < 1; rwa [abs_of_nonneg hk.1]
    have heq : envelopeCorrModulus =ᶠ[𝓝 k]
        (fun x : ℝ ↦ ((x ^ 2 - 1) / 2) * TauCeti.Real.legendreK x + TauCeti.Real.legendreEc x) := by
      filter_upwards [hopen.mem_nhds hk_mem] with x hx
      exact envelopeCorrModulus_of_abs_lt_one hx
    exact (hcont.congr_of_eventuallyEq heq).continuousWithinAt

/-- The modulus-form envelope correlation function is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_envelopeCorrModulus :
    StrictMonoOn envelopeCorrModulus (Icc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) continuousOn_envelopeCorrModulus
    (f' := fun k ↦
      (TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) / (2 * k))
    (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [interior_Icc] at hk; exact (hasDerivAt_envelopeCorrModulus hk).hasDerivWithinAt
  · rw [interior_Icc] at hk
    have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
    exact div_pos (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hk.1.ne' hk2))
      (by linarith [hk.1])

/-- The parameter-form envelope correlation function $f(x)$ is continuous on $[0, 1]$. -/
theorem continuousOn_envelopeCorr :
    ContinuousOn envelopeCorr (Icc 0 1) := by
  have hcomp : ContinuousOn (fun x : ℝ ↦ envelopeCorrModulus (Real.sqrt x)) (Icc 0 1) :=
    continuousOn_envelopeCorrModulus.comp Real.continuous_sqrt.continuousOn
      fun x hx ↦ ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.mpr hx.2⟩
  exact hcomp.congr fun x hx ↦ envelopeCorr_eq_envelopeCorrModulus_sqrt hx.1

/-- The parameter-form envelope correlation function $f(x)$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_envelopeCorr :
    StrictMonoOn envelopeCorr (Icc 0 1) := by
  intro x hx y hy hxy
  rw [envelopeCorr_eq_envelopeCorrModulus_sqrt hx.1,
    envelopeCorr_eq_envelopeCorrModulus_sqrt hy.1]
  exact strictMonoOn_envelopeCorrModulus
    ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.mpr hx.2⟩
    ⟨Real.sqrt_nonneg y, Real.sqrt_le_one.mpr hy.2⟩
    (Real.sqrt_lt_sqrt hx.1 hxy)

/-- Lower bound $\frac{\pi}{4} \le f(x)$ for $x \in [0, 1]$. -/
theorem pi_div_four_le_envelopeCorr {x : ℝ} (hx : x ∈ Icc 0 1) :
    Real.pi / 4 ≤ envelopeCorr x := by
  rw [← envelopeCorr_zero]
  exact strictMonoOn_envelopeCorr.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1

/-- Upper bound $f(x) \le 1$ for $x \in [0, 1]$. -/
theorem envelopeCorr_le_one {x : ℝ} (hx : x ∈ Icc 0 1) :
    envelopeCorr x ≤ 1 := by
  rw [← envelopeCorr_one]
  exact strictMonoOn_envelopeCorr.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2

/-- Strict upper bound $f(x) < 1$ for $x \in [0, 1)$. -/
theorem envelopeCorr_lt_one {x : ℝ} (hx : x ∈ Ico 0 1) :
    envelopeCorr x < 1 := by
  rw [← envelopeCorr_one]
  exact strictMonoOn_envelopeCorr ⟨hx.1, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2

/-- Strict lower bound $\frac{\pi}{4} < f(x)$ for $x \in (0, 1]$. -/
theorem pi_div_four_lt_envelopeCorr {x : ℝ} (hx : x ∈ Ioc 0 1) :
    Real.pi / 4 < envelopeCorr x := by
  rw [← envelopeCorr_zero]
  exact strictMonoOn_envelopeCorr ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-! ### Section 3: Bivariate Real Covariance Matrix and Quadrature -/

/-- The $4 \times 4$ real covariance matrix of $(X_n, Y_n, X_i, Y_i)$ with marginal variance
$\tau$ and cross-covariances $\tau_1, \tau_2$. -/
def bivariateRealCovMatrix (τ τ₁ τ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![τ, 0, τ₁, τ₂], ![0, τ, -τ₂, τ₁], ![τ₁, -τ₂, τ, 0], ![τ₂, τ₁, 0, τ]]

theorem bivariateRealCovMatrix_def (τ τ₁ τ₂ : ℝ) :
    bivariateRealCovMatrix τ τ₁ τ₂ =
      ![![τ, 0, τ₁, τ₂], ![0, τ, -τ₂, τ₁], ![τ₁, -τ₂, τ, 0], ![τ₂, τ₁, 0, τ]] := (rfl)

/-- Determinant of the $4 \times 4$ real covariance matrix:
$\det \mathbf{C} = (\tau^2 - \tau_1^2 - \tau_2^2)^2$. -/
theorem det_bivariateRealCovMatrix (τ τ₁ τ₂ : ℝ) :
    (bivariateRealCovMatrix τ τ₁ τ₂).det = (τ ^ 2 - τ₁ ^ 2 - τ₂ ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [bivariateRealCovMatrix, Fin.succAbove, Fin.lt_def]; ring

/-- Product of `bivariateRealCovMatrix τ τ₁ τ₂` with its sign-flipped companion
`bivariateRealCovMatrix τ (-τ₁) (-τ₂)`. -/
theorem mul_bivariateRealCovMatrix_neg (τ τ₁ τ₂ : ℝ) :
    bivariateRealCovMatrix τ τ₁ τ₂ * bivariateRealCovMatrix τ (-τ₁) (-τ₂) =
      (τ ^ 2 - τ₁ ^ 2 - τ₂ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [bivariateRealCovMatrix] <;> ring

/-- Inverse of the $4 \times 4$ real covariance matrix. -/
theorem inv_bivariateRealCovMatrix {τ τ₁ τ₂ : ℝ} (h : τ ^ 2 - τ₁ ^ 2 - τ₂ ^ 2 ≠ 0) :
    (bivariateRealCovMatrix τ τ₁ τ₂)⁻¹ =
      (τ ^ 2 - τ₁ ^ 2 - τ₂ ^ 2)⁻¹ • bivariateRealCovMatrix τ (-τ₁) (-τ₂) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, mul_bivariateRealCovMatrix_neg, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- Radial Gamma integral $\int_0^\infty R^5 e^{-A R^2}\,dR = A^{-3}$ for $A > 0$. -/
private theorem integral_Ioi_pow_five_mul_exp_neg_mul_sq {A : ℝ} (hA : 0 < A) :
    ∫ R in Ioi (0 : ℝ), R ^ 5 * Real.exp (-A * R ^ 2) = (A ^ 3)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 5) (b := A)
    two_pos (by norm_num) hA
  have hcongr : ∫ R in Ioi (0 : ℝ), R ^ 5 * Real.exp (-A * R ^ 2) =
      ∫ R in Ioi (0 : ℝ), R ^ (5 : ℝ) * Real.exp (-A * R ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun R _ ↦ by norm_cast
  rw [hcongr, h, show ((5 : ℝ) + 1) / 2 = ((2 : ℕ) + 1 : ℝ) by norm_num,
    Real.Gamma_nat_eq_factorial 2, show (Nat.factorial 2 : ℝ) = 2 by norm_num,
    show -((5 : ℝ) + 1) / 2 = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hA.le, Real.rpow_natCast]; ring

private theorem integrableOn_Ioi_pow_five_mul_exp_neg_mul_sq {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun R : ℝ ↦ R ^ 5 * Real.exp (-A * R ^ 2)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_Ioi_pow_five_mul_exp_neg_mul_sq hA]; positivity

private theorem one_sub_mul_cos_pos {a : ℝ} (ha : |a| < 1) (ψ : ℝ) :
    0 < 1 - a * Real.cos ψ := by
  have hle : a * Real.cos ψ ≤ |a * Real.cos ψ| := le_abs_self _
  have habs : |a * Real.cos ψ| ≤ |a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one ψ)
  linarith

/-- Angular Poisson integral $\int_{-\pi}^\pi (1 - a \cos\psi)^{-1}\,d\psi = 2\pi / \sqrt{1 - a^2}$
for $|a| < 1$, proved via symmetry and `TauCeti.Real.legendrePic_zero_modulus`. -/
private theorem integral_inv_one_sub_mul_cos {a : ℝ} (ha : |a| < 1) :
    ∫ ψ in -Real.pi..Real.pi, (1 - a * Real.cos ψ)⁻¹ =
      2 * Real.pi / Real.sqrt (1 - a ^ 2) := by
  have ha2 : a ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  have hpos (ψ : ℝ) : 0 < 1 - a * Real.cos ψ := one_sub_mul_cos_pos ha ψ
  have hpos' (ψ : ℝ) : 0 < 1 + a * Real.cos ψ := by
    simpa using one_sub_mul_cos_pos (a := -a) (by simpa using ha) ψ
  have hcont : Continuous fun ψ : ℝ ↦ (1 - a * Real.cos ψ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun ψ ↦ (hpos ψ).ne'
  have hcont' : Continuous fun ψ : ℝ ↦ (1 + a * Real.cos ψ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun ψ ↦ (hpos' ψ).ne'
  have hsplit1 : ∫ ψ in -Real.pi..Real.pi, (1 - a * Real.cos ψ)⁻¹ =
      2 * ∫ ψ in (0 : ℝ)..Real.pi, (1 - a * Real.cos ψ)⁻¹ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0)
      (fun ψ ↦ (1 - a * Real.cos ψ)⁻¹)
    simp only [Real.cos_neg, neg_neg, neg_zero] at hneg
    rw [hneg]; ring
  have hsplit2 : ∫ ψ in (0 : ℝ)..Real.pi, (1 - a * Real.cos ψ)⁻¹ =
      ∫ ψ in (0 : ℝ)..Real.pi / 2, ((1 - a * Real.cos ψ)⁻¹ + (1 + a * Real.cos ψ)⁻¹) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun ψ ↦ (1 - a * Real.cos ψ)⁻¹) Real.pi (a := 0) (b := Real.pi / 2)
    simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      Real.cos_pi_sub, mul_neg, sub_neg_eq_add] at hsub
    rw [← hsub, ← intervalIntegral.integral_add
      (hcont.intervalIntegrable _ _) (hcont'.intervalIntegrable _ _)]
  set α2 : ℝ := -a ^ 2 / (1 - a ^ 2)
  have h1a : 0 < 1 - a ^ 2 := sub_pos.mpr ha2
  have hα2 : α2 < 1 :=
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a)) h1a.le).trans_lt zero_lt_one
  have hrewrite :
      (∫ ψ in (0 : ℝ)..Real.pi / 2, ((1 - a * Real.cos ψ)⁻¹ + (1 + a * Real.cos ψ)⁻¹)) =
        (2 / (1 - a ^ 2)) * TauCeti.Real.legendrePic 0 α2 := by
    rw [TauCeti.Real.legendrePic_def, TauCeti.Real.legendrePi_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    have h1 : 0 < 1 - a * Real.cos ψ := hpos ψ
    have h2 : 0 < 1 + a * Real.cos ψ := hpos' ψ
    have h3 : 0 < 1 - a ^ 2 * Real.cos ψ ^ 2 := by
      rw [show 1 - a ^ 2 * Real.cos ψ ^ 2 = (1 - a * Real.cos ψ) * (1 + a * Real.cos ψ) by ring]
      positivity
    have h3' : 0 < 1 - Real.cos ψ ^ 2 * a ^ 2 := by linarith
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      Real.one_rpow, mul_one, inv_eq_one_div, α2, Real.sin_sq]
    field_simp; grind
  rw [hsplit1, hsplit2, hrewrite, TauCeti.Real.legendrePic_zero_modulus hα2]
  have h1α : 1 - α2 = (1 - a ^ 2)⁻¹ := by dsimp [α2]; field_simp; ring
  rw [h1α, Real.sqrt_inv]
  have hs : Real.sqrt (1 - a ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1a).ne'
  have hsq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a.le
  field_simp; rw [hsq]

/-- Angular integral $\int_{-\pi}^\pi (1 - a \cos\psi)^{-3}\,d\psi =
\pi (2 + a^2) / (1 - a^2)^{5/2}$ for $|a| < 1$. -/
private theorem integral_inv_one_sub_mul_cos_cube {a : ℝ} (ha : |a| < 1) :
    ∫ ψ in -Real.pi..Real.pi, ((1 - a * Real.cos ψ) ^ 3)⁻¹ =
      Real.pi * (2 + a ^ 2) / ((1 - a ^ 2) ^ 2 * Real.sqrt (1 - a ^ 2)) := by
  have ha2 : a ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  have h1a : 0 < 1 - a ^ 2 := sub_pos.mpr ha2
  have hpos (ψ : ℝ) : 0 < 1 - a * Real.cos ψ := one_sub_mul_cos_pos ha ψ
  let H : ℝ → ℝ := fun ψ ↦
    (a * Real.sin ψ * (4 - a ^ 2 - 3 * a * Real.cos ψ)) /
      (2 * (1 - a ^ 2) ^ 2 * (1 - a * Real.cos ψ) ^ 2)
  let H' : ℝ → ℝ := fun ψ ↦
    ((1 - a * Real.cos ψ) ^ 3)⁻¹ -
      ((2 + a ^ 2) / (2 * (1 - a ^ 2) ^ 2)) * (1 - a * Real.cos ψ)⁻¹
  have hderiv (ψ : ℝ) : HasDerivAt H (H' ψ) ψ := by
    have hN1 : HasDerivAt (fun ψ : ℝ ↦ a * Real.sin ψ) (a * Real.cos ψ) ψ := by
      simpa using (Real.hasDerivAt_sin ψ).const_mul a
    have hN2 : HasDerivAt (fun ψ : ℝ ↦ 4 - a ^ 2 - 3 * a * Real.cos ψ)
        (-(3 * a * (-Real.sin ψ))) ψ := by
      simpa using ((Real.hasDerivAt_cos ψ).const_mul (3 * a)).const_sub (4 - a ^ 2)
    have hD1 : HasDerivAt (fun ψ : ℝ ↦ 1 - a * Real.cos ψ) (-(a * (-Real.sin ψ))) ψ := by
      simpa using ((Real.hasDerivAt_cos ψ).const_mul a).const_sub 1
    have hD : HasDerivAt (fun ψ : ℝ ↦ 2 * (1 - a ^ 2) ^ 2 * (1 - a * Real.cos ψ) ^ 2)
        (2 * (1 - a ^ 2) ^ 2 * (2 * (1 - a * Real.cos ψ) ^ 1 * -(a * -Real.sin ψ))) ψ := by
      have hp := hD1.pow 2
      simp only [Nat.cast_ofNat, Nat.reduceSub] at hp
      exact hp.const_mul (2 * (1 - a ^ 2) ^ 2)
    have hD_ne : 2 * (1 - a ^ 2) ^ 2 * (1 - a * Real.cos ψ) ^ 2 ≠ 0 := by
      have := hpos ψ; positivity
    refine ((hN1.mul hN2).div hD hD_ne).congr_deriv ?_
    dsimp [H']
    have hposψ : 0 < 1 - a * Real.cos ψ := hpos ψ
    have hposψ' : 0 < 1 - Real.cos ψ * a := by linarith
    simp only [inv_eq_one_div]; field_simp; grind [Real.sin_sq_add_cos_sq ψ]
  have hcont1 : Continuous fun ψ : ℝ ↦ ((1 - a * Real.cos ψ) ^ 3)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun ψ ↦ pow_ne_zero 3 (hpos ψ).ne'
  have hcont2 : Continuous fun ψ : ℝ ↦ (1 - a * Real.cos ψ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun ψ ↦ (hpos ψ).ne'
  have hcontH' : Continuous H' := hcont1.sub (continuous_const.mul hcont2)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ψ _ ↦ hderiv ψ) (hcontH'.intervalIntegrable (-Real.pi) Real.pi)
  have hH_pi : H Real.pi = 0 := by simp [H]
  have hH_neg_pi : H (-Real.pi) = 0 := by simp [H]
  rw [hH_pi, hH_neg_pi, sub_self] at hint
  dsimp [H'] at hint
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      ((hcont2.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, integral_inv_one_sub_mul_cos ha,
    sub_eq_zero] at hint
  rw [hint, div_mul_div_comm]
  have h2 : 1 - a ^ 2 ≠ 0 := h1a.ne'
  have hs : Real.sqrt (1 - a ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1a).ne'
  field_simp

/-- Shifted angular integral $\int_{-\pi}^\pi (1 - a \cos(\theta_0 - \theta_1))^{-3}\,d\theta_1 =
\pi (2 + a^2) / (1 - a^2)^{5/2}$ for $|a| < 1$. -/
private theorem integral_inv_one_sub_mul_cos_sub_cube {a : ℝ} (ha : |a| < 1) (θ₀ : ℝ) :
    ∫ θ₁ in -Real.pi..Real.pi, ((1 - a * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹ =
      Real.pi * (2 + a ^ 2) / ((1 - a ^ 2) ^ 2 * Real.sqrt (1 - a ^ 2)) := by
  let g : ℝ → ℝ := fun ψ ↦ ((1 - a * Real.cos ψ) ^ 3)⁻¹
  have hg_per : Function.Periodic g (2 * Real.pi) := fun ψ ↦ by
    simp only [g, Real.cos_add_two_pi]
  have hcongr : (∫ θ₁ in -Real.pi..Real.pi, ((1 - a * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹) =
      ∫ θ₁ in -Real.pi..Real.pi, g (θ₁ - θ₀) := by
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    dsimp [g]; rw [← Real.cos_neg (θ₀ - θ₁), neg_sub]
  rw [hcongr, intervalIntegral.integral_comp_sub_right g θ₀]
  have hperiod := hg_per.intervalIntegral_add_eq (-Real.pi - θ₀) (-Real.pi)
  rw [show -Real.pi - θ₀ + 2 * Real.pi = Real.pi - θ₀ by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hperiod
  rw [hperiod]
  exact integral_inv_one_sub_mul_cos_cube ha

/-- Elliptic integral reduction of the $\theta \in [0, \pi / 2]$ integral to
$\frac{k^2 - 1}{2} K(k) + E(k)$. -/
private theorem integral_elliptic_reduction {k : ℝ} (hk : k ^ 2 < 1) :
    ((1 - k ^ 2) ^ 2 / 2) *
      (∫ θ in (0 : ℝ)..Real.pi / 2,
        Real.sin (2 * θ) ^ 2 * (2 + k ^ 2 * Real.sin (2 * θ) ^ 2) /
          ((1 - k ^ 2 * Real.sin (2 * θ) ^ 2) ^ 2 *
            Real.sqrt (1 - k ^ 2 * Real.sin (2 * θ) ^ 2))) =
      ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k := by
  have hΔ (φ : ℝ) : 0 < 1 - k ^ 2 * Real.sin φ ^ 2 := by
    have hsin : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
    nlinarith [sq_nonneg k]
  let g : ℝ → ℝ := fun φ ↦
    Real.sin φ ^ 2 * (2 + k ^ 2 * Real.sin φ ^ 2) /
      ((1 - k ^ 2 * Real.sin φ ^ 2) ^ 2 * Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2))
  have hg_cont : Continuous g := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun φ ↦ ?_
    exact mul_ne_zero (pow_ne_zero 2 (hΔ φ).ne') (Real.sqrt_pos.2 (hΔ φ)).ne'
  have hdouble : (∫ θ in (0 : ℝ)..Real.pi / 2, g (2 * θ)) =
      ∫ φ in (0 : ℝ)..Real.pi / 2, g φ := by
    rw [intervalIntegral.integral_comp_mul_left (f := g) two_ne_zero]
    simp only [mul_zero, smul_eq_mul]
    rw [show 2 * (Real.pi / 2) = Real.pi by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    have hsub := intervalIntegral.integral_comp_sub_left g Real.pi
      (a := Real.pi / 2) (b := Real.pi)
    simp only [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    have hsymm : ∫ x in Real.pi / 2..Real.pi, g (Real.pi - x) =
        ∫ x in Real.pi / 2..Real.pi, g x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [g]; rw [Real.sin_pi_sub]
    rw [hsymm] at hsub; linarith
  rw [show (∫ θ in (0 : ℝ)..Real.pi / 2,
        Real.sin (2 * θ) ^ 2 * (2 + k ^ 2 * Real.sin (2 * θ) ^ 2) /
          ((1 - k ^ 2 * Real.sin (2 * θ) ^ 2) ^ 2 *
            Real.sqrt (1 - k ^ 2 * Real.sin (2 * θ) ^ 2))) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, g (2 * θ) from rfl, hdouble]
  let F : ℝ → ℝ := fun φ ↦
    (Real.sin φ * Real.cos φ * (-2 * (1 + k ^ 2) + 4 * k ^ 4 * Real.sin φ ^ 2)) /
      (4 * (1 - k ^ 2 * Real.sin φ ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2))
  let F' : ℝ → ℝ := fun φ ↦
    ((1 - k ^ 2) ^ 2 / 2) * g φ -
      (((k ^ 2 - 1) / 2) * (1 - k ^ 2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) +
        (1 - k ^ 2 * Real.sin φ ^ 2) ^ (1 / 2 : ℝ))
  have hderiv (φ : ℝ) : HasDerivAt F (F' φ) φ := by
    have hsc : HasDerivAt (fun φ : ℝ ↦ Real.sin φ * Real.cos φ)
        (Real.cos φ * Real.cos φ + Real.sin φ * -Real.sin φ) φ :=
      (Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)
    have hP : HasDerivAt (fun φ : ℝ ↦ -2 * (1 + k ^ 2) + 4 * k ^ 4 * Real.sin φ ^ 2)
        (4 * k ^ 4 * (2 * Real.sin φ ^ 1 * Real.cos φ)) φ := by
      have hp := ((Real.hasDerivAt_sin φ).pow 2).const_mul (4 * k ^ 4)
      simp only [Nat.cast_ofNat, Nat.reduceSub] at hp
      simpa using hp.const_add (-2 * (1 + k ^ 2))
    have hΔ' : HasDerivAt (fun φ : ℝ ↦ 1 - k ^ 2 * Real.sin φ ^ 2)
        (-(k ^ 2 * (2 * Real.sin φ ^ 1 * Real.cos φ))) φ := by
      have hp := ((Real.hasDerivAt_sin φ).pow 2).const_mul (k ^ 2)
      simp only [Nat.cast_ofNat, Nat.reduceSub] at hp
      simpa using hp.const_sub 1
    have hD1 : HasDerivAt (fun φ : ℝ ↦ 4 * (1 - k ^ 2 * Real.sin φ ^ 2))
        (4 * -(k ^ 2 * (2 * Real.sin φ ^ 1 * Real.cos φ))) φ := hΔ'.const_mul 4
    have hD2 : HasDerivAt (fun φ : ℝ ↦ Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2))
        (-(k ^ 2 * (2 * Real.sin φ ^ 1 * Real.cos φ)) /
          (2 * Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2))) φ := hΔ'.sqrt (hΔ φ).ne'
    have hD_ne :
        4 * (1 - k ^ 2 * Real.sin φ ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2) ≠ 0 := by
      have := hΔ φ; positivity
    refine (((hsc.mul hP).div (hD1.mul hD2) hD_ne)).congr_deriv ?_
    dsimp [F', g]
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, ← Real.sqrt_eq_rpow]
    have hΔφ : 0 < 1 - k ^ 2 * Real.sin φ ^ 2 := hΔ φ
    have hΔφ' : 0 < 1 - Real.sin φ ^ 2 * k ^ 2 := by linarith [hΔ φ]
    simp only [inv_eq_one_div]; field_simp; grind [Real.sin_sq_add_cos_sq φ]
  have hcontF' : Continuous F' :=
    (continuous_const.mul hg_cont).sub
      ((continuous_const.mul (TauCeti.Real.continuous_legendreF_integrand hk)).add
        (TauCeti.Real.continuous_legendreE_integrand k))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ ↦ hderiv φ) (hcontF'.intervalIntegrable 0 (Real.pi / 2))
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F (Real.pi / 2) = 0 := by simp [F]
  rw [hFpi, hF0, sub_self] at hint
  dsimp [F'] at hint
  rw [intervalIntegral.integral_sub
      ((hg_cont.intervalIntegrable _ _).const_mul _)
      (((TauCeti.Real.intervalIntegrable_legendreF_integrand hk _ _).const_mul _).add
        (TauCeti.Real.intervalIntegrable_legendreE_integrand k _ _)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((TauCeti.Real.intervalIntegrable_legendreF_integrand hk _ _).const_mul _)
      (TauCeti.Real.intervalIntegrable_legendreE_integrand k _ _),
    intervalIntegral.integral_const_mul, sub_eq_zero] at hint
  rw [hint, TauCeti.Real.legendreK_def, TauCeti.Real.legendreEc_def,
    TauCeti.Real.legendreF_def, TauCeti.Real.legendreE_def]

/-- In polar coordinates $(R, \theta)$ with $R > 0$ and $\theta \in (-\pi, \pi)$, the point
$(R \cos\theta, R \sin\theta)$ lies in $(0, \infty) \times (0, \infty)$ if and only if
$\theta \in (0, \pi / 2)$. -/
private theorem polarCoord_symm_mem_Ioi_prod_Ioi_iff {R θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (R * Real.cos θ, R * Real.sin θ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ↔
      θ ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  simp only [mem_prod, mem_Ioi, mul_pos_iff_of_pos_left hR, mem_Ioo]
  constructor
  · rintro ⟨hcos, hsin⟩
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -θ)
        (by linarith [hθ.1] : -θ ≤ Real.pi)
      rw [Real.sin_neg] at h3; linarith
    · by_contra hge
      push Not at hge
      have hcos_nonpos :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos, hθ.2])
      linarith
  · rintro ⟨h0, hpi⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩,
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])⟩

/-- Polar coordinate transformation on the first quadrant $(0, \infty) \times (0, \infty)$
for `lintegral`. -/
private theorem lintegral_Ioi_prod_Ioi_polarCoord (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), f (r₀, r₁)) =
      ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ∫⁻ R in Ioi (0 : ℝ),
        ENNReal.ofReal R * f (R * Real.cos θ, R * Real.sin θ) := by
  have h1 : (∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), f (r₀, r₁)) =
      ∫⁻ q : ℝ × ℝ, (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator f q := by
    rw [lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod f hf.aemeasurable]
  rw [h1, ← lintegral_comp_polarCoord_symm]
  simp only [polarCoord_target, polarCoord_symm_apply, smul_eq_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_ind : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 *
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator f (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
    (measurable_fst.ennreal_ofReal).mul
      ((hf.indicator (measurableSet_Ioi.prod measurableSet_Ioi)).comp (by fun_prop))
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  have hinner : ∀ R ∈ Ioi (0 : ℝ),
      (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal R *
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator f (R * Real.cos θ, R * Real.sin θ)) =
      ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal R * f (R * Real.cos θ, R * Real.sin θ) := by
    intro R hR
    have hsub : Ioo (0 : ℝ) (Real.pi / 2) ⊆ Ioo (-Real.pi) Real.pi := fun θ hθ ↦
      ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
    rw [← inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict measurableSet_Ioo,
      ← lintegral_indicator (s := Ioo (0 : ℝ) (Real.pi / 2)) measurableSet_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    by_cases hθ' : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)
    · have hmem := (polarCoord_symm_mem_Ioi_prod_Ioi_iff hR hθ).mpr hθ'
      simp [indicator_of_mem hmem, indicator_of_mem hθ']
    · have hnotmem : (R * Real.cos θ, R * Real.sin θ) ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
        fun h ↦ hθ' ((polarCoord_symm_mem_Ioi_prod_Ioi_iff hR hθ).mp h)
      simp [indicator_of_notMem hnotmem, indicator_of_notMem hθ']
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  exact lintegral_lintegral_swap
    (by fun_prop : AEMeasurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * f (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) _)

/-- The $2 \times 2$ standard correlated complex covariance matrix
$\begin{pmatrix} 1 & k \\ k & 1 \end{pmatrix}$. -/
def bivariateComplexCovMatrix (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (k : ℂ); (k : ℂ), 1]

theorem bivariateComplexCovMatrix_def (k : ℝ) :
    bivariateComplexCovMatrix k = !![1, (k : ℂ); (k : ℂ), 1] := (rfl)

@[simp]
theorem det_bivariateComplexCovMatrix (k : ℝ) :
    (bivariateComplexCovMatrix k).det = ((1 - k ^ 2 : ℝ) : ℂ) := by
  simp [bivariateComplexCovMatrix, Matrix.det_fin_two]; ring

theorem isHermitian_bivariateComplexCovMatrix (k : ℝ) :
    (bivariateComplexCovMatrix k).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bivariateComplexCovMatrix]

private theorem dotProduct_mulVec_bivariateComplexCovMatrix (k : ℝ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ (bivariateComplexCovMatrix k *ᵥ x) =
      ((‖x 0 + (k : ℂ) * x 1‖ ^ 2 + (1 - k ^ 2) * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [bivariateComplexCovMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Fin.isValue, Pi.star_apply, Complex.star_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm,
      Complex.normSq_apply, Complex.one_re, Complex.one_im]
    ring
  · simp only [bivariateComplexCovMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Fin.isValue, Pi.star_apply, Complex.star_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring

theorem posSemidef_bivariateComplexCovMatrix {k : ℝ} (hk : k ^ 2 ≤ 1) :
    (bivariateComplexCovMatrix k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_bivariateComplexCovMatrix k) fun x ↦ ?_
  rw [dotProduct_mulVec_bivariateComplexCovMatrix, Complex.nonneg_iff]
  have h1 : 0 ≤ 1 - k ^ 2 := sub_nonneg.mpr hk
  exact ⟨by simp only [Complex.ofReal_re]; positivity, rfl⟩

theorem posDef_bivariateComplexCovMatrix {k : ℝ} (hk : k ^ 2 < 1) :
    (bivariateComplexCovMatrix k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_bivariateComplexCovMatrix k) fun x hx ↦ ?_
  rw [dotProduct_mulVec_bivariateComplexCovMatrix, Complex.pos_iff]
  refine ⟨?_, rfl⟩
  simp only [Complex.ofReal_re]
  have h1 : 0 < 1 - k ^ 2 := sub_pos.mpr hk
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    have hpos : 0 < ‖x 0 + (k : ℂ) * x 1‖ ^ 2 := by
      rw [hx1, mul_zero, add_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
    positivity
  · have hpos : 0 < (1 - k ^ 2) * ‖x 1‖ ^ 2 :=
      mul_pos h1 (sq_pos_of_pos (norm_pos_iff.mpr hx1))
    positivity

theorem inv_bivariateComplexCovMatrix {k : ℝ} (hk : k ^ 2 < 1) :
    (bivariateComplexCovMatrix k)⁻¹ =
      (((1 - k ^ 2)⁻¹ : ℝ) : ℂ) • !![1, -(k : ℂ); -(k : ℂ), 1] := by
  have hne : (1 : ℂ) - (k : ℂ) ^ 2 ≠ 0 := by
    have : ((1 - k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hk).ne'
    simpa using this
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [bivariateComplexCovMatrix, smul_eq_mul] <;> grind

private theorem properComplexGaussianPDFReal_bivariate_polar {k : ℝ} (hk : k ^ 2 < 1)
    (r₀ θ₀ r₁ θ₁ : ℝ) :
    TauCeti.Probability.properComplexGaussianPDFReal 0 (bivariateComplexCovMatrix k)
        ![Complex.polarCoord.symm (r₀, θ₀), Complex.polarCoord.symm (r₁, θ₁)] =
      Real.exp (-((r₀ ^ 2 + r₁ ^ 2 - 2 * k * r₀ * r₁ * Real.cos (θ₀ - θ₁)) / (1 - k ^ 2))) /
        (Real.pi ^ 2 * (1 - k ^ 2)) := by
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _
      (posDef_bivariateComplexCovMatrix hk),
    det_bivariateComplexCovMatrix, Complex.ofReal_re, Fintype.card_fin,
    inv_bivariateComplexCovMatrix hk]
  congr 2
  rw [sub_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
    Complex.star_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.polarCoord_symm_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im]
  rw [Real.cos_sub, inv_mul_eq_div]
  congr 2
  grind [Real.cos_sq_add_sin_sq θ₀, Real.cos_sq_add_sin_sq θ₁]

private theorem setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (g x)) = ENNReal.ofReal (∫ x in a..b, g x) := by
  have hint : IntegrableOn g (Ioo a b) :=
    (hg_cont.intervalIntegrable a b).1.mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nn),
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- Radial quadrant reduction for fixed angles $(\theta_0, \theta_1)$. -/
private theorem lintegral_radial_quadrant {k : ℝ} (hk : k ^ 2 < 1) (θ₀ θ₁ : ℝ) :
    (∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ),
      ENNReal.ofReal
        (r₀ ^ 2 * r₁ ^ 2 *
          Real.exp (-((r₀ ^ 2 + r₁ ^ 2 - 2 * k * r₀ * r₁ * Real.cos (θ₀ - θ₁)) / (1 - k ^ 2))) /
            (Real.pi ^ 2 * (1 - k ^ 2)))) =
    ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal
        (((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * θ) ^ 2 *
          ((1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹) := by
  have hk_abs : |k| < 1 := by rwa [← sq_lt_one_iff_abs_lt_one]
  have h1k : 0 < 1 - k ^ 2 := sub_pos.mpr hk
  let f : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal
      (q.1 ^ 2 * q.2 ^ 2 *
        Real.exp (-((q.1 ^ 2 + q.2 ^ 2 - 2 * k * q.1 * q.2 * Real.cos (θ₀ - θ₁)) / (1 - k ^ 2))) /
          (Real.pi ^ 2 * (1 - k ^ 2)))
  rw [lintegral_Ioi_prod_Ioi_polarCoord f (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  set A : ℝ := (1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) / (1 - k ^ 2)
  have ha : |k * Real.sin (2 * θ)| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg k) (Real.abs_sin_le_one _)).trans_lt hk_abs
  have hnum_pos : 0 < 1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁) :=
    one_sub_mul_cos_pos ha (θ₀ - θ₁)
  have hA : 0 < A := div_pos hnum_pos h1k
  have hpoint : ∀ R ∈ Ioi (0 : ℝ),
      ENNReal.ofReal R * f (R * Real.cos θ, R * Real.sin θ) =
        ENNReal.ofReal (Real.sin (2 * θ) ^ 2 / (4 * Real.pi ^ 2 * (1 - k ^ 2))) *
          ENNReal.ofReal (R ^ 5 * Real.exp (-A * R ^ 2)) := by
    intro R hR
    have hR0 : 0 ≤ R := le_of_lt hR
    have hc0 : 0 ≤ Real.sin (2 * θ) ^ 2 / (4 * Real.pi ^ 2 * (1 - k ^ 2)) := by positivity
    rw [← ENNReal.ofReal_mul hR0, ← ENNReal.ofReal_mul hc0]
    congr 1
    dsimp [f, A]
    have h2θ : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hexp :
        -(((R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 -
            2 * k * (R * Real.cos θ) * (R * Real.sin θ) * Real.cos (θ₀ - θ₁)) / (1 - k ^ 2)) =
        -((1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) / (1 - k ^ 2)) * R ^ 2 := by
      rw [h2θ]; field_simp; grind [Real.cos_sq_add_sin_sq θ]
    rw [hexp, h2θ]; field_simp; ring
  have hnn_ae : ∀ᵐ R ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ R ^ 5 * Real.exp (-A * R ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with R (hR : 0 < R); positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
    lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_pow_five_mul_exp_neg_mul_sq hA) hnn_ae,
    integral_Ioi_pow_five_mul_exp_neg_mul_sq hA,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp [A]; simp only [inv_eq_one_div]; field_simp

/-- Complex polar coordinate transformation for the 2D complex integral over
$\mathbb{C} \times \mathbb{C}$. -/
private theorem lintegral_complex_polar_bivariate {k : ℝ} (hk : k ^ 2 < 1) :
    (∫⁻ w : ℂ × ℂ,
      ENNReal.ofReal
        (TauCeti.Probability.properComplexGaussianPDFReal 0 (bivariateComplexCovMatrix k)
          ![w.1, w.2] * (‖w.1‖ * ‖w.2‖))) =
    ∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
      ∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ),
        ENNReal.ofReal
          (r₀ ^ 2 * r₁ ^ 2 *
            Real.exp (-((r₀ ^ 2 + r₁ ^ 2 - 2 * k * r₀ * r₁ * Real.cos (θ₀ - θ₁)) / (1 - k ^ 2))) /
              (Real.pi ^ 2 * (1 - k ^ 2))) := by
  let G : ℂ → ℂ → ℝ≥0∞ := fun w₁ w₂ ↦
    ENNReal.ofReal
      (TauCeti.Probability.properComplexGaussianPDFReal 0 (bivariateComplexCovMatrix k)
        ![w₁, w₂] * (‖w₁‖ * ‖w₂‖))
  have hG_meas : Measurable (Function.uncurry G) := by
    refine Measurable.ennreal_ofReal (Measurable.mul ?_ (by fun_prop))
    have hmap : Measurable fun w : ℂ × ℂ ↦ (![w.1, w.2] : Fin 2 → ℂ) := by
      rw [measurable_pi_iff]; intro i; fin_cases i <;> simp [measurable_fst, measurable_snd]
    exact (TauCeti.Probability.measurable_properComplexGaussianPDFReal 0
      (bivariateComplexCovMatrix k)).comp hmap
  have hcont_polar : Continuous Complex.polarCoord.symm := by
    rw [funext Complex.polarCoord_symm_apply]; fun_prop
  change (∫⁻ w : ℂ × ℂ, Function.uncurry G w) = _
  rw [Measure.volume_eq_prod, lintegral_prod _ hG_meas.aemeasurable]
  dsimp only [Function.uncurry]
  have hinner (w₁ : ℂ) :
      (∫⁻ w₂ : ℂ, G w₁ w₂) =
        ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, ∫⁻ r₁ in Ioi (0 : ℝ),
          ENNReal.ofReal r₁ * G w₁ (Complex.polarCoord.symm (r₁, θ₁)) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * G w₁ (Complex.polarCoord.symm p) :=
      (measurable_fst.ennreal_ofReal).mul
        ((hG_meas.comp (measurable_const.prodMk measurable_id)).comp hcont_polar.measurable)
    rw [← Complex.lintegral_comp_polarCoord_symm (G w₁)]
    simp only [polarCoord_target, smul_eq_mul]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hm1.aemeasurable, lintegral_lintegral_swap hm1.aemeasurable]
  simp_rw [hinner]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  simp only [polarCoord_target, smul_eq_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_outer : Measurable fun p₀ : ℝ × ℝ ↦
      ENNReal.ofReal p₀.1 *
        ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, ∫⁻ r₁ in Ioi (0 : ℝ),
          ENNReal.ofReal r₁ *
            G (Complex.polarCoord.symm p₀) (Complex.polarCoord.symm (r₁, θ₁)) := by
    let H₀ : ((ℝ × ℝ) × ℝ) × ℝ → ℝ≥0∞ := fun q ↦
      ENNReal.ofReal q.2 *
        G (Complex.polarCoord.symm q.1.1) (Complex.polarCoord.symm (q.2, q.1.2))
    have hH₀ : Measurable H₀ :=
      (measurable_snd.ennreal_ofReal).mul
        (hG_meas.comp
          ((hcont_polar.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
            (hcont_polar.measurable.comp
              (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
    exact (measurable_fst.ennreal_ofReal).mul
      ((hH₀.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).lintegral_prod_right'
        (ν := volume.restrict (Ioo (-Real.pi) Real.pi)))
  rw [lintegral_prod _ hmeas_outer.aemeasurable,
    lintegral_lintegral_swap hmeas_outer.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ₀ _ ↦ ?_
  have hpull (r₀ : ℝ) :
      ENNReal.ofReal r₀ *
        (∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, ∫⁻ r₁ in Ioi (0 : ℝ),
          ENNReal.ofReal r₁ *
            G (Complex.polarCoord.symm (r₀, θ₀)) (Complex.polarCoord.symm (r₁, θ₁))) =
      ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, ∫⁻ r₁ in Ioi (0 : ℝ),
        ENNReal.ofReal r₀ *
          (ENNReal.ofReal r₁ *
            G (Complex.polarCoord.symm (r₀, θ₀)) (Complex.polarCoord.symm (r₁, θ₁))) := by
    have hm2 : Measurable fun p₁ : ℝ × ℝ ↦
        ENNReal.ofReal p₁.2 *
          G (Complex.polarCoord.symm (r₀, θ₀)) (Complex.polarCoord.symm (p₁.2, p₁.1)) :=
      (measurable_snd.ennreal_ofReal).mul
        (hG_meas.comp (measurable_const.prodMk
          (hcont_polar.measurable.comp (measurable_snd.prodMk measurable_fst))))
    rw [← lintegral_const_mul _
      (hm2.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ₁ _ ↦ ?_
    dsimp only
    rw [← lintegral_const_mul _]
    exact (measurable_id.ennreal_ofReal).mul
      (hG_meas.comp (measurable_const.prodMk
        (hcont_polar.measurable.comp (measurable_id.prodMk measurable_const))))
  simp_rw [hpull]
  let H₃ : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal q.1.1 *
      (ENNReal.ofReal q.2 *
        G (Complex.polarCoord.symm (q.1.1, θ₀)) (Complex.polarCoord.symm (q.2, q.1.2)))
  have hH₃ : Measurable H₃ :=
    ((measurable_fst.comp measurable_fst).ennreal_ofReal).mul
      ((measurable_snd.ennreal_ofReal).mul
        (hG_meas.comp
          ((hcont_polar.measurable.comp
              ((measurable_fst.comp measurable_fst).prodMk measurable_const)).prodMk
            (hcont_polar.measurable.comp
              (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))))
  rw [lintegral_lintegral_swap
    (hH₃.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ₁ _ ↦ ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r₀ hr₀ ↦ ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r₁ hr₁ ↦ ?_
  have hr₀_pos : 0 < r₀ := hr₀
  have hr₁_pos : 0 < r₁ := hr₁
  dsimp [G]
  rw [properComplexGaussianPDFReal_bivariate_polar hk,
    Complex.norm_polarCoord_symm, Complex.norm_polarCoord_symm,
    abs_of_pos hr₀_pos, abs_of_pos hr₁_pos,
    ← ENNReal.ofReal_mul hr₁_pos.le, ← ENNReal.ofReal_mul hr₀_pos.le]
  congr 1; ring

/-- Exact closed-form evaluation of $\mathbb{E}[|z_0||z_1|]$ for the bivariate proper complex
Gaussian with covariance $\begin{pmatrix} 1 & k \\ k & 1 \end{pmatrix}$ and $k^2 < 1$. -/
theorem integral_norm_mul_norm_bivariate_properComplexGaussian {k : ℝ} (hk : k ^ 2 < 1) :
    ∫ z : Fin 2 → ℂ, ‖z 0‖ * ‖z 1‖
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (bivariateComplexCovMatrix k) =
    ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure 0 (bivariateComplexCovMatrix k)
  have hk_abs : |k| < 1 := by rwa [← sq_lt_one_iff_abs_lt_one]
  have hint : Integrable (fun z : Fin 2 → ℂ ↦ ‖z 0‖ * ‖z 1‖) μ :=
    ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
      (bivariateComplexCovMatrix k) 0 2 (by simp)).norm).integrable_mul
    ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
      (bivariateComplexCovMatrix k) 1 2 (by simp)).norm)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ by positivity)
      hint.aestronglyMeasurable]
  have hd : ∫⁻ z : Fin 2 → ℂ, ENNReal.ofReal (‖z 0‖ * ‖z 1‖) ∂μ =
      ∫⁻ z : Fin 2 → ℂ,
        ENNReal.ofReal
          (TauCeti.Probability.properComplexGaussianPDFReal 0 (bivariateComplexCovMatrix k) z *
            (‖z 0‖ * ‖z 1‖)) := by
    dsimp [μ]
    rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0
      (posDef_bivariateComplexCovMatrix hk),
      lintegral_withDensity_eq_lintegral_mul _
        (TauCeti.Probability.measurable_properComplexGaussianPDF 0
          (bivariateComplexCovMatrix k)) (by fun_prop)]
    refine lintegral_congr fun z ↦ ?_
    simp only [Pi.mul_apply, TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
      ← ENNReal.ofReal_mul (TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 _ z)]
  have hfin2 :
      (∫⁻ z : Fin 2 → ℂ,
        ENNReal.ofReal
          (TauCeti.Probability.properComplexGaussianPDFReal 0 (bivariateComplexCovMatrix k) z *
            (‖z 0‖ * ‖z 1‖))) =
      ∫⁻ w : ℂ × ℂ,
        ENNReal.ofReal
          (TauCeti.Probability.properComplexGaussianPDFReal 0 (bivariateComplexCovMatrix k)
            ![w.1, w.2] * (‖w.1‖ * ‖w.2‖)) := by
    simpa [Function.comp_def] using
      ((volume_preserving_finTwoArrow ℂ).symm.lintegral_comp_emb
        MeasurableEquiv.finTwoArrow.symm.measurableEmbedding
        (fun z : Fin 2 → ℂ ↦
          ENNReal.ofReal
            (TauCeti.Probability.properComplexGaussianPDFReal 0 (bivariateComplexCovMatrix k) z *
              (‖z 0‖ * ‖z 1‖)))).symm
  rw [hd, hfin2, lintegral_complex_polar_bivariate hk]
  simp_rw [lintegral_radial_quadrant hk]
  have hswap1 :
      (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
        ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal
            (((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * θ) ^ 2 *
              ((1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹)) =
      ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ∫⁻ θ₀ in Ioo (-Real.pi) Real.pi,
        ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal
            (((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * θ) ^ 2 *
              ((1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹) := by
    have hinner_swap (θ₀ : ℝ) :
        (∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal
            (((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * θ) ^ 2 *
              ((1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹)) =
        ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal
            (((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * θ) ^ 2 *
              ((1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹) :=
      lintegral_lintegral_swap (by fun_prop)
    simp_rw [hinner_swap]
    have hm_outer : Measurable fun p : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal
          (((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * p.1.2) ^ 2 *
            ((1 - k * Real.sin (2 * p.1.2) * Real.cos (p.1.1 - p.2)) ^ 3)⁻¹) := by fun_prop
    exact lintegral_lintegral_swap hm_outer.lintegral_prod_right'.aemeasurable
  rw [hswap1]
  have hθ₁_eval : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal
          (((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * θ) ^ 2 *
            ((1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹)) =
      ENNReal.ofReal
        (((1 - k ^ 2) ^ 2 / 2) *
          (Real.sin (2 * θ) ^ 2 * (2 + k ^ 2 * Real.sin (2 * θ) ^ 2) /
            ((1 - k ^ 2 * Real.sin (2 * θ) ^ 2) ^ 2 *
              Real.sqrt (1 - k ^ 2 * Real.sin (2 * θ) ^ 2)))) := by
    intro θ _
    have ha : |k * Real.sin (2 * θ)| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg k) (Real.abs_sin_le_one _)).trans_lt hk_abs
    have ha2 : (k * Real.sin (2 * θ)) ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    have hinner_θ₁ (θ₀ : ℝ) :
        (∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal
            (((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * θ) ^ 2 *
              ((1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹)) =
        ENNReal.ofReal
          (((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * θ) ^ 2 *
            (Real.pi * (2 + (k * Real.sin (2 * θ)) ^ 2) /
              ((1 - (k * Real.sin (2 * θ)) ^ 2) ^ 2 *
                Real.sqrt (1 - (k * Real.sin (2 * θ)) ^ 2)))) := by
      have hpos (θ₁ : ℝ) : 0 < 1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁) :=
        one_sub_mul_cos_pos ha (θ₀ - θ₁)
      have hcont_θ₁ : Continuous fun θ₁ : ℝ ↦
          ((1 - k ^ 2) ^ 2 / (4 * Real.pi ^ 2)) * Real.sin (2 * θ) ^ 2 *
            ((1 - k * Real.sin (2 * θ) * Real.cos (θ₀ - θ₁)) ^ 3)⁻¹ :=
        continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ₁ ↦ pow_ne_zero 3 (hpos θ₁).ne')
      rw [setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral
        (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) hcont_θ₁
        (fun θ₁ ↦ by have := hpos θ₁; positivity)]
      rw [intervalIntegral.integral_const_mul,
        integral_inv_one_sub_mul_cos_sub_cube ha θ₀]
    simp_rw [hinner_θ₁]
    have h1a : 0 < 1 - (k * Real.sin (2 * θ)) ^ 2 := sub_pos.mpr ha2
    rw [setLIntegral_const, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1a' : 0 < 1 - k ^ 2 * Real.sin (2 * θ) ^ 2 := by
      have : (k * Real.sin (2 * θ)) ^ 2 = k ^ 2 * Real.sin (2 * θ) ^ 2 := by ring
      linarith
    rw [show (k * Real.sin (2 * θ)) ^ 2 = k ^ 2 * Real.sin (2 * θ) ^ 2 by ring]
    field_simp; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hθ₁_eval]
  have hΔ (θ : ℝ) : 0 < 1 - k ^ 2 * Real.sin (2 * θ) ^ 2 := by
    have hsin : Real.sin (2 * θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    nlinarith [sq_nonneg k]
  have hcont_θ : Continuous fun θ : ℝ ↦
      ((1 - k ^ 2) ^ 2 / 2) *
        (Real.sin (2 * θ) ^ 2 * (2 + k ^ 2 * Real.sin (2 * θ) ^ 2) /
          ((1 - k ^ 2 * Real.sin (2 * θ) ^ 2) ^ 2 *
            Real.sqrt (1 - k ^ 2 * Real.sin (2 * θ) ^ 2))) :=
    continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
      mul_ne_zero (pow_ne_zero 2 (hΔ θ).ne') (Real.sqrt_pos.2 (hΔ θ)).ne')
  rw [setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral
    (by positivity : (0 : ℝ) ≤ Real.pi / 2) hcont_θ
    (fun θ ↦ by have := hΔ θ; positivity)]
  rw [intervalIntegral.integral_const_mul, integral_elliptic_reduction hk]
  have hval_nn :
      0 ≤ ((k ^ 2 - 1) / 2) * TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k := by
    have h1 : Real.pi / 4 ≤ envelopeCorr (k ^ 2) :=
      pi_div_four_le_envelopeCorr ⟨sq_nonneg k, hk.le⟩
    rw [envelopeCorr_sq_eq_envelopeCorrModulus,
      envelopeCorrModulus_of_abs_lt_one hk_abs] at h1
    linarith [Real.pi_pos]
  exact ENNReal.toReal_ofReal hval_nn

/-- Degenerate case $k = 1$: $\mathbb{E}[|z_0||z_1|] = 1$ under covariance
$\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
theorem integral_norm_mul_norm_bivariate_properComplexGaussian_one :
    ∫ z : Fin 2 → ℂ, ‖z 0‖ * ‖z 1‖
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (bivariateComplexCovMatrix 1) = 1 := by
  let L₁ : Matrix (Fin 2) (Fin 1) ℂ := !![1; 1]
  have hL₁ : L₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * L₁ᴴ = bivariateComplexCovMatrix 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L₁, bivariateComplexCovMatrix, Matrix.mul_apply]
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)) L₁ 0
  simp only [Matrix.mulVec_zero, add_zero, hL₁] at hmap
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have hcongr : (fun w : Fin 1 → ℂ ↦ ‖(L₁ *ᵥ w) 0‖ * ‖(L₁ *ᵥ w) 1‖) =
      (fun w : Fin 1 → ℂ ↦ ‖w 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2) := by
    funext w; simp [L₁, Matrix.mulVec, dotProduct, sq]
  rw [hcongr,
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)) 0]
  simp

/-- Unified evaluation of $\mathbb{E}[|z_0||z_1|] = f(k^2)$ for the $2 \times 2$ covariance
$\begin{pmatrix} 1 & k \\ k & 1 \end{pmatrix}$ across the entire range $k \in [0, 1]$. -/
theorem integral_norm_mul_norm_bivariate_properComplexGaussian_eq_envelopeCorr
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ∫ z : Fin 2 → ℂ, ‖z 0‖ * ‖z 1‖
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (bivariateComplexCovMatrix k) =
    envelopeCorr (k ^ 2) := by
  rcases hk1.lt_or_eq with hlt | rfl
  · have hk2 : k ^ 2 < 1 := by nlinarith
    rw [integral_norm_mul_norm_bivariate_properComplexGaussian hk2, envelopeCorr_sq hk0 hlt]
  · simp [integral_norm_mul_norm_bivariate_properComplexGaussian_one]

private def bivariateProjectionPhase {ι : Type*} (C : Matrix ι ι ℂ) (n i : ι) : ℂ :=
  if ‖C n i‖ = 0 then 1 else C n i / (‖C n i‖ : ℂ)

private theorem norm_bivariateProjectionPhase {ι : Type*} (C : Matrix ι ι ℂ) (n i : ι) :
    ‖bivariateProjectionPhase C n i‖ = 1 := by
  dsimp [bivariateProjectionPhase]; split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self h]

private theorem bivariateProjectionPhase_mul_conj {ι : Type*} (C : Matrix ι ι ℂ) (n i : ι) :
    bivariateProjectionPhase C n i * (starRingEnd ℂ) (bivariateProjectionPhase C n i) = 1 := by
  rw [Complex.mul_conj', norm_bivariateProjectionPhase]; norm_num

private theorem cov_mul_conj_bivariateProjectionPhase {ι : Type*} (C : Matrix ι ι ℂ) (n i : ι) :
    C n i * (starRingEnd ℂ) (bivariateProjectionPhase C n i) = (‖C n i‖ : ℂ) := by
  dsimp [bivariateProjectionPhase]; split_ifs with hk
  · simp [norm_eq_zero.mp hk]
  · have hkC : (‖C n i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    rw [map_div₀, Complex.conj_ofReal, mul_div_assoc',
      Complex.mul_conj', sq, mul_div_cancel_right₀ _ hkC]

private theorem bivariateProjectionPhase_mul_cov_symm {ι : Type*}
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (n i : ι) :
    bivariateProjectionPhase C n i * C i n = (‖C n i‖ : ℂ) := by
  have h1 := congrArg star (cov_mul_conj_bivariateProjectionPhase C n i)
  rw [star_mul, ← Complex.star_def, star_star, hC.isHermitian.apply i n, Complex.star_def,
    Complex.conj_ofReal] at h1
  exact h1

/-- Bivariate projection matrix mapping $w \in \mathbb{C}^\iota$ to
$(w_n, u w_i) \in \mathbb{C}^2$ where $u = C_{n,i} / \|C_{n,i}\|$ aligns the cross-covariance
to the nonnegative real number $\|C_{n,i}\|$. -/
private def bivariateProjectionMatrix {ι : Type*} [DecidableEq ι]
    (C : Matrix ι ι ℂ) (n i : ι) : Matrix (Fin 2) ι ℂ :=
  Matrix.of ![(fun j ↦ if j = n then 1 else 0),
    (fun j ↦ if j = i then bivariateProjectionPhase C n i else 0)]

private theorem bivariateProjectionMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (n i : ι) (w : ι → ℂ) :
    (bivariateProjectionMatrix C n i *ᵥ w) 0 = w n ∧
    (bivariateProjectionMatrix C n i *ᵥ w) 1 = bivariateProjectionPhase C n i * w i := by
  simp [bivariateProjectionMatrix, Matrix.mulVec, dotProduct]

private theorem bivariateProjectionMatrix_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) (n i : ι) :
    bivariateProjectionMatrix C n i * C * (bivariateProjectionMatrix C n i)ᴴ =
      bivariateComplexCovMatrix ‖C n i‖ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bivariateProjectionMatrix,
    Matrix.of_apply]
  fin_cases a <;> fin_cases b <;>
    simp [bivariateComplexCovMatrix, apply_ite (starRingEnd ℂ), mul_ite, ite_mul, hdiag,
      cov_mul_conj_bivariateProjectionPhase, bivariateProjectionPhase_mul_cov_symm hC,
      mul_assoc, bivariateProjectionPhase_mul_conj]

/-- For any positive semidefinite covariance matrix $C$ with unit diagonal,
$\|C_{n,i}\| \le 1$. -/
theorem norm_cov_le_one_of_unit_diag {ι : Type*}
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) (n i : ι) :
    ‖C n i‖ ≤ 1 := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, bivariateProjectionPhase C n i]
  have hsub : D * (C.submatrix ![n, i] ![n, i]) * Dᴴ = bivariateComplexCovMatrix ‖C n i‖ := by
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, D, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;>
      simp [bivariateComplexCovMatrix, hdiag, cov_mul_conj_bivariateProjectionPhase,
        bivariateProjectionPhase_mul_cov_symm hC, bivariateProjectionPhase_mul_conj]
  have hpsd : (bivariateComplexCovMatrix ‖C n i‖).PosSemidef := by
    rw [← hsub]; exact (hC.submatrix ![n, i]).mul_mul_conjTranspose_same D
  have hnn := hpsd.dotProduct_mulVec_nonneg ![-(‖C n i‖ : ℂ), 1]
  rw [dotProduct_mulVec_bivariateComplexCovMatrix, Complex.nonneg_iff] at hnn
  have hre := hnn.1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, neg_add_cancel, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_one, one_pow, zero_add,
    Complex.ofReal_re] at hre
  have hsq : ‖C n i‖ ^ 2 ≤ 1 := by linarith
  nlinarith [norm_nonneg (C n i)]

/-- Single-coordinate Rayleigh envelope mean $\mathbb{E}[|w_n|] = \frac{\sqrt{\pi}}{2}$
for a zero-mean proper complex Gaussian with unit variance $C_{n,n} = 1$. -/
theorem integral_norm_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (n : ι) (hdiag : C n n = 1) :
    ∫ w : ι → ℂ, ‖w n‖ ∂TauCeti.Probability.properComplexGaussianMeasure 0 C =
      Real.sqrt Real.pi / 2 := by
  have hre : 0 < (C n n).re := by rw [hdiag]; simp
  have hmap := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure 0 hC n hre
  simp only [Pi.zero_apply, sub_zero, hdiag, Complex.one_re] at hmap
  have hmeas : Measurable (fun w : ι → ℂ ↦ ‖w n‖) := (continuous_apply n).norm.measurable
  have hint := integral_map (μ := TauCeti.Probability.properComplexGaussianMeasure 0 C)
    hmeas.aemeasurable (f := id) (by fun_prop)
  dsimp only [id] at hint
  rw [hmap] at hint
  rw [← hint,
    TauCeti.Probability.integral_id_chiMeasure (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
  have hsqrt : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by positivity)]; norm_num
  have hG1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
    rw [show (2 : ℝ) / 2 = 1 by ring, Real.Gamma_one]
  have hG32 : Real.Gamma (((2 : ℝ) + 1) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [hsqrt, hG1, hG32]; ring

/-- For any zero-mean proper complex Gaussian vector
$\mathbf{w} \sim \mathcal{CN}(\mathbf{0}, \mathbf{C})$ with unit diagonal variances $C_{m,m} = 1$,
the envelope correlation is given by $\mathbb{E}[|w_n||w_i|] = f(|C_{n,i}|^2)$. -/
theorem prop1_envelope_corr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) (n i : ι) :
    ∫ w : ι → ℂ, ‖w n‖ * ‖w i‖ ∂TauCeti.Probability.properComplexGaussianMeasure 0 C =
      envelopeCorr (‖C n i‖ ^ 2) := by
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : ι → ℂ) hC (bivariateProjectionMatrix C n i) 0
  simp only [Matrix.mulVec_zero, add_zero,
    bivariateProjectionMatrix_cov hC hdiag n i] at hmap
  rw [← integral_norm_mul_norm_bivariate_properComplexGaussian_eq_envelopeCorr
    (norm_nonneg _) (norm_cov_le_one_of_unit_diag hC hdiag n i),
    ← hmap, integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext w
  obtain ⟨h0, h1⟩ := bivariateProjectionMatrix_mulVec C n i w
  rw [h0, h1, norm_mul, norm_bivariateProjectionPhase, one_mul]

/-- Explicit elliptic-integral form of the envelope correlation when $\|C_{n,i}\| < 1$:
$\mathbb{E}[|w_n||w_i|] = (\frac{|C_{n,i}|^2}{2} - \frac{1}{2}) K(|C_{n,i}|^2) +
E(|C_{n,i}|^2)$. -/
theorem prop1_envelope_corr_of_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) (n i : ι)
    (hni : ‖C n i‖ < 1) :
    ∫ w : ι → ℂ, ‖w n‖ * ‖w i‖ ∂TauCeti.Probability.properComplexGaussianMeasure 0 C =
      (‖C n i‖ ^ 2 / 2 - 1 / 2) * ellipticKParam (‖C n i‖ ^ 2) +
        ellipticEParam (‖C n i‖ ^ 2) := by
  have hk2 : ‖C n i‖ ^ 2 < 1 := by
    rwa [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg _)]
  rw [prop1_envelope_corr hC hdiag n i, envelopeCorr_of_lt_one hk2]

/-- For any zero-mean proper complex Gaussian vector
$\mathbf{w} \sim \mathcal{CN}(\mathbf{0}, \mathbf{C})$ with unit diagonal variances,
$\frac{\pi}{4} \le \mathbb{E}[|w_n||w_i|] \le 1$. -/
theorem cor1_envelope_corr_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) (n i : ι) :
    Real.pi / 4 ≤
      ∫ w : ι → ℂ, ‖w n‖ * ‖w i‖ ∂TauCeti.Probability.properComplexGaussianMeasure 0 C ∧
    ∫ w : ι → ℂ, ‖w n‖ * ‖w i‖ ∂TauCeti.Probability.properComplexGaussianMeasure 0 C ≤ 1 := by
  rw [prop1_envelope_corr hC hdiag n i]
  have hle1 : ‖C n i‖ ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg _)]
    exact norm_cov_le_one_of_unit_diag hC hdiag n i
  have hmem : ‖C n i‖ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, hle1⟩
  exact ⟨pi_div_four_le_envelopeCorr hmem, envelopeCorr_le_one hmem⟩

/-- Diagonal envelope correlation $\mathbb{E}[|w_n|^2] = 1$. -/
theorem prop1_envelope_corr_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (n : ι) (hdiag : C n n = 1) :
    ∫ w : ι → ℂ, ‖w n‖ * ‖w n‖ ∂TauCeti.Probability.properComplexGaussianMeasure 0 C = 1 := by
  have hcongr : (fun w : ι → ℂ ↦ ‖w n‖ * ‖w n‖) =
      (fun w : ι → ℂ ↦ ‖w n - (0 : ι → ℂ) n‖ ^ 2) := by funext w; simp [sq]
  rw [hcongr,
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC n,
    hdiag, Complex.one_re]

/-! ### Section 4: Envelope Correlation Matrix $\bar{\mathbf{R}}$ and Rate Upper Bounds -/

/-- The envelope correlation matrix $\bar{\mathbf{R}} = \mathbb{E}[|\mathbf{w}||\mathbf{w}|^T]$
associated with a real channel correlation matrix $\mathbf{R}$, with unit diagonal and off-diagonal
entries $f(R_{m,n}^2)$. -/
def envelopeCorrMatrix {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦ if m = n then 1 else envelopeCorr (R m n ^ 2)

theorem envelopeCorrMatrix_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    envelopeCorrMatrix R =
      Matrix.of fun m n ↦ if m = n then 1 else envelopeCorr (R m n ^ 2) := (rfl)

@[simp] theorem envelopeCorrMatrix_apply {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (m n : Fin N) :
    envelopeCorrMatrix R m n = if m = n then 1 else envelopeCorr (R m n ^ 2) := (rfl)

theorem envelopeCorrMatrix_diag {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) :
    envelopeCorrMatrix R n n = 1 := by simp [envelopeCorrMatrix]

theorem envelopeCorrMatrix_of_ne {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) {m n : Fin N}
    (h : m ≠ n) : envelopeCorrMatrix R m n = envelopeCorr (R m n ^ 2) := by
  simp [envelopeCorrMatrix, h]

/-- For a real positive semidefinite correlation matrix $\mathbf{R}$ with unit diagonal, the
entries of $\bar{\mathbf{R}} = \mathrm{envelopeCorrMatrix}(\mathbf{R})$ equal the second-order
envelope expectations $\mathbb{E}[|w_m||w_n|]$ under $\mathcal{CN}(\mathbf{0}, \mathbf{R})$. -/
theorem envelopeCorrMatrix_eq_integral_norm_mul_norm {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : (R.map Complex.ofReal).PosSemidef) (hdiag : ∀ m, R m m = 1) (m n : Fin N) :
    envelopeCorrMatrix R m n =
      ∫ w : Fin N → ℂ, ‖w m‖ * ‖w n‖
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (R.map Complex.ofReal) := by
  have hdiagC : ∀ k, (R.map Complex.ofReal) k k = 1 := fun k ↦ by simp [hdiag k]
  rw [prop1_envelope_corr hR hdiagC m n, envelopeCorrMatrix_apply]
  split_ifs with h
  · subst h; simp [hdiag m]
  · simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem isSymm_envelopeCorrMatrix {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm) :
    (envelopeCorrMatrix R).IsSymm := by
  ext m n; simp only [Matrix.transpose_apply, envelopeCorrMatrix_apply]
  by_cases h : n = m
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hR.apply n m]

theorem pi_div_four_le_envelopeCorrMatrix {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (m n : Fin N) (hR : |R m n| ≤ 1) : Real.pi / 4 ≤ envelopeCorrMatrix R m n := by
  simp only [envelopeCorrMatrix_apply]; split_ifs with h
  · linarith [Real.pi_le_four]
  · exact pi_div_four_le_envelopeCorr ⟨sq_nonneg _, by rwa [sq_le_one_iff_abs_le_one]⟩

theorem envelopeCorrMatrix_le_one {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (m n : Fin N) (hR : |R m n| ≤ 1) : envelopeCorrMatrix R m n ≤ 1 := by
  simp only [envelopeCorrMatrix_apply]; split_ifs with h
  · exact le_rfl
  · exact envelopeCorr_le_one ⟨sq_nonneg _, by rwa [sq_le_one_iff_abs_le_one]⟩

/-- Trace identity for the square of the symmetric envelope correlation matrix $\bar{\mathbf{R}}$:
$\mathrm{tr}(\bar{\mathbf{R}} \bar{\mathbf{R}}) = N + \sum_{m} \sum_{n \ne m} \bar{R}_{m,n}^2$. -/
theorem trace_mul_self_envelopeCorrMatrix {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.IsSymm) :
    (envelopeCorrMatrix R * envelopeCorrMatrix R).trace =
      (N : ℝ) + ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2 := by
  have hsymm := isSymm_envelopeCorrMatrix hR
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hrow (m : Fin N) :
      ∑ n : Fin N, envelopeCorrMatrix R m n * envelopeCorrMatrix R n m =
        1 + ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), envelopeCorrMatrix_diag, mul_one]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hsymm.apply n m, sq]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

/-- Expected composite channel gain $\mathbb{E}[H_u] = N (1 - \epsilon_u^2) +
\epsilon_u^2 \mathrm{tr}(\bar{\mathbf{R}}\bar{\mathbf{R}})$. -/
def expectedCompositeGain {N : ℕ} (R_bar : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) : ℝ :=
  (N : ℝ) * (1 - ε ^ 2) + ε ^ 2 * (R_bar * R_bar).trace

theorem expectedCompositeGain_def {N : ℕ} (R_bar : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) :
    expectedCompositeGain R_bar ε =
      (N : ℝ) * (1 - ε ^ 2) + ε ^ 2 * (R_bar * R_bar).trace := (rfl)

@[simp] theorem expectedCompositeGain_zero {N : ℕ} (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    expectedCompositeGain R_bar 0 = (N : ℝ) := by simp [expectedCompositeGain]

@[simp] theorem expectedCompositeGain_one {N : ℕ} (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    expectedCompositeGain R_bar 1 = (R_bar * R_bar).trace := by simp [expectedCompositeGain]

/-- Closed-form Jensen upper bound $R_t^*$ on the average achievable rate of user $T$. -/
def rateTUpperBound {N : ℕ} (gamma_0 q_t eta_t α ε_t : ℝ) (R_bar : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * expectedCompositeGain R_bar ε_t)

theorem rateTUpperBound_def {N : ℕ} (gamma_0 q_t eta_t α ε_t : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateTUpperBound gamma_0 q_t eta_t α ε_t R_bar =
      Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * expectedCompositeGain R_bar ε_t) := (rfl)

/-- Closed-form Jensen upper bound $\tilde{R}_u^*$ on the average achievable rate of user $u$
in the OMA scheme. -/
def omaRateUpperBound {N : ℕ} (gamma_0 eta_u ε_u : ℝ) (R_bar : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + gamma_0 * eta_u * expectedCompositeGain R_bar ε_u)

theorem omaRateUpperBound_def {N : ℕ} (gamma_0 eta_u ε_u : ℝ) (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    omaRateUpperBound gamma_0 eta_u ε_u R_bar =
      (1 / 2 : ℝ) * Real.logb 2 (1 + gamma_0 * eta_u * expectedCompositeGain R_bar ε_u) := (rfl)

/-- Effective expected SNR factor $f_u = \gamma_0 \eta_u c_u^2 (N(1 - \epsilon_u^2) +
\epsilon_u^2 \mathrm{tr}(\bar{\mathbf{R}}\bar{\mathbf{R}}))$ for user $R$'s rate upper bound. -/
def rateREffGain {N : ℕ} (gamma_0 eta_u coeff_u ε_u : ℝ) (R_bar : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  gamma_0 * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u

theorem rateREffGain_def {N : ℕ} (gamma_0 eta_u coeff_u ε_u : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateREffGain gamma_0 eta_u coeff_u ε_u R_bar =
      gamma_0 * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u := (rfl)

/-- Closed-form upper bound $R_r^*$ on the average achievable rate of user $R$ in terms of the
effective gains $f_t$ and $f_r$. -/
def rateRUpperBoundFromGains (q_t q_r f_t f_r : ℝ) : ℝ :=
  min (Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + f_t⁻¹)))
      (Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + f_r⁻¹)))

theorem rateRUpperBoundFromGains_def (q_t q_r f_t f_r : ℝ) :
    rateRUpperBoundFromGains q_t q_r f_t f_r =
      min (Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + f_t⁻¹)))
          (Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + f_r⁻¹))) := (rfl)

/-- Closed-form Jensen upper bound $R_r^*$ on the average achievable rate of user $R$. -/
def rateRUpperBound {N : ℕ} (gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  rateRUpperBoundFromGains q_t q_r
    (rateREffGain gamma_0 eta_t α ε_t R_bar) (rateREffGain gamma_0 eta_r β ε_r R_bar)

theorem rateRUpperBound_def {N : ℕ} (gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateRUpperBound gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r R_bar =
      rateRUpperBoundFromGains q_t q_r
        (rateREffGain gamma_0 eta_t α ε_t R_bar) (rateREffGain gamma_0 eta_r β ε_r R_bar) := (rfl)

end Papers.arxiv_2112_11512
