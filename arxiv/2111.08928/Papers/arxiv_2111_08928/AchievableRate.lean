module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Volodymyr Shyianov, Faouzi
   Bellili, Amine Mezghani, Robert W. Heath, "Achievable Rate of Near-Field Communications Based
   on Physically Consistent Models", arXiv:2111.08928 (v2), https://arxiv.org/abs/2111.08928.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2111_08928.ChuAntennaCircuit
public import Papers.arxiv_2111_08928.NoisyTwoPortModel
public import Papers.arxiv_2111_08928.MutualImpedance
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# SISO Channel Power, Effective Noise PSD, and Water-Filling Power Allocation

This module formalizes Section V of *Achievable Rate of Near-Field Communications Based on
Physically Consistent Models* (`arXiv:2111.08928v2`) under standard Lean axioms.

We formalize the finite-dimensional joint cumulative distribution function of the transmit voltage
process, the per-frequency transmit power constraint and its achievable-rate upper bound, the
closed-form expressions for the SISO wireless channel power gain $|H(f)|^2$ and effective noise
power spectral density $N(f)$ (including the stochastic $L^2(\Omega, \mu)$ Bochner expectation
derivation of $N(f)$ from the second moment of the random output noise voltage $W(f)$), together
with the frequency-domain water-filling optimal transmit power allocation, existence of the
threshold $\gamma_0 > 0$ via the intermediate value theorem, global Karush--Kuhn--Tucker (KKT)
Lagrangian optimality and constrained-maximum attainment over feasible passband power allocations,
and dominance over uniform passband power allocation.

## Main declarations

* `Papers.arxiv_2111_08928.processJointCDF`,
  `Papers.arxiv_2111_08928.processJointCDF_nonneg`,
  `Papers.arxiv_2111_08928.processJointCDF_le_one`,
  `Papers.arxiv_2111_08928.processJointCDF_mono`: finite-dimensional joint cumulative distribution
  function $\mathbb{P}_{v_{\mathrm{T}}}[v_{\mathrm{T}}(t_1) \le v_1, \dots, v_{\mathrm{T}}(t_n) \le
  v_n]$ of a continuous-time input voltage process, together with $[0, 1]$ probability bounds and
  coordinatewise monotonicity.
* `Papers.arxiv_2111_08928.IsPerFrequencyPowerBounded`,
  `Papers.arxiv_2111_08928.isPerFrequencyPowerBounded_iff`,
  `Papers.arxiv_2111_08928.sisoBandAchievableRate_le_of_isPerFrequencyPowerBounded`:
  per-frequency transmit power spectral density constraint $P_{\mathrm{t}}(f) \le P_{\max}$ and its
  monotone achievable-rate upper bound over any passband.
* `Papers.arxiv_2111_08928.sisoNoiseNumeratorX`, `Papers.arxiv_2111_08928.sisoDenomSqY`,
  `Papers.arxiv_2111_08928.sisoChannelPower`, `Papers.arxiv_2111_08928.sisoEffectiveNoisePSD`,
  `Papers.arxiv_2111_08928.integral_norm_sq_sisoOutputNoise_eq_sisoOutputNoiseVoltagePSD`,
  `Papers.arxiv_2111_08928.integral_norm_sq_sisoOutputNoise_div_four_mul_R`,
  `Papers.arxiv_2111_08928.exists_noise_signals_memLp_two`:
  auxiliary numerator $X(f)$, squared determinant $Y(f)$, channel power gain $|H(f)|^2$, and
  effective noise PSD $N(f)$, together with their reciprocal, unilateral, and passive two-port
  positivity properties, stochastic $L^2(\Omega, \mu)$ Bochner expectation derivation from
  `sisoOutputNoise`, and concrete intended-domain non-vacuity on $\mathrm{Fin}\,3$.
* `Papers.arxiv_2111_08928.chuNearFieldChannelPower`,
  `Papers.arxiv_2111_08928.chuNearFieldNoisePSD`,
  `Papers.arxiv_2111_08928.chuFarFieldChannelPower`,
  `Papers.arxiv_2111_08928.chuFarFieldNoisePSD`: specialization of the SISO channel power and
  effective noise PSD to Chu's $\mathrm{TM}_1$ antennas in the near-field and far-field regimes.
* `Papers.arxiv_2111_08928.sisoChannelToNoiseRatio`,
  `Papers.arxiv_2111_08928.waterFillingPSD`,
  `Papers.arxiv_2111_08928.waterFillingPSDLiteral`,
  `Papers.arxiv_2111_08928.waterFillingAchievableRate`,
  `Papers.arxiv_2111_08928.waterFillingBandAchievableRate`,
  `Papers.arxiv_2111_08928.waterFilling_rate_le_of_power_le`,
  `Papers.arxiv_2111_08928.exists_waterFilling_threshold`,
  `Papers.arxiv_2111_08928.exists_waterFilling_optimal_allocation`,
  `Papers.arxiv_2111_08928.sisoBandAchievableRate_uniform_le_waterFilling`,
  `Papers.arxiv_2111_08928.exists_waterFilling_ge_uniformPassband`: water-filling transmit PSD,
  closed-form water-filling achievable rate, global Lagrangian optimality, threshold existence and
  constrained-maximum attainment for Eq. (27) and Eq. (30), and dominance over uniform passband
  power allocation.

## Source correspondence

* Section V (``, ``,
  ``, ``, ``,
  Eqs. (21a)–(23), lines 566–585): Eqs. (21a)–(21b) cite the classical Gel'fand--Yaglom / Gallager
  continuous-time Gaussian mutual-information identity motivating the spectral integral objective
  formalized in Eq. (2) and Eq. (21c) (`sisoAchievableRate`); Eq. (22) is formalized by
  `processJointCDF`, `processJointCDF_nonneg`, `processJointCDF_le_one`, `processJointCDF_mono`;
  and Eq. (23) is formalized by `IsPerFrequencyPowerBounded`, `isPerFrequencyPowerBounded_iff`, and
  `sisoBandAchievableRate_le_of_isPerFrequencyPowerBounded`.
* Section III.A.1 (``, ``,
  ``, lines 340–407), Section III.A.3 (``,
  Eq. (12b), line 437), and Section V.A (``, ``,
  ``, Eqs. (24a)–(26), lines 586–647): `sisoNoiseNumeratorX`,
  `sisoNoiseNumeratorX_of_reciprocal`, `sisoNoiseNumeratorX_of_unilateral`,
  `sisoNoiseNumeratorX_nonneg_of_reciprocal`, `sisoDenomSqY`, `sisoChannelPower`,
  `norm_sq_sisoChannelTransfer_eq_sisoChannelPower`, `sisoEffectiveNoisePSD`,
  `sisoOutputNoiseVoltagePSD`, `sisoEffectiveNoisePSD_eq_div_four_mul_R`,
  `integral_norm_sq_sisoOutputNoise_eq_sisoOutputNoiseVoltagePSD`,
  `integral_norm_sq_sisoOutputNoise_div_four_mul_R`, `exists_noise_signals_memLp_two`,
  `chuNearFieldChannelPower`, `chuNearFieldNoisePSD`, `chuFarFieldChannelPower`,
  `chuFarFieldNoisePSD`.
* Section V.B (``,
  ``, ``, Eqs. (27)–(30),
  lines 648–684): `sisoChannelToNoiseRatio`, `waterFillingPSD`, `waterFillingPSDLiteral`,
  `waterFillingAchievableRate`, `waterFillingBandAchievableRate`,
  `logb_one_add_waterFillingPSD_mul`, `sisoAchievableRate_waterFillingPSD`,
  `sisoBandAchievableRate_waterFillingPSD`, `waterFilling_rate_le_of_power_le`,
  `exists_waterFilling_threshold`, `exists_waterFilling_optimal_allocation`, `uniformPassbandPSD`,
  `setIntegral_uniformPassbandPSD`, `sisoBandAchievableRate_uniform_le_waterFilling`,
  `exists_waterFilling_ge_uniformPassband`.

## Formalization Notes

* In Section V.B, Eq. (28) (``, line 664 of
  `arXiv:2111.08928v2`), the water-filling transmit PSD is printed with an extra prefactor
  $P_{\max}$ as $P_{\mathrm{t}}^{\star}(f) = P_{\max} \max(0, 1/\gamma_0 - 1/\gamma(f))$.
  Substituting this literal expression into the achievable rate objective of Eq. (27) gives
  $\log_2(1 + P_{\max}(1/\gamma_0 - 1/\gamma(f))\gamma(f))$ on the active band, which coincides
  with Eq. (29) (``, $\max(0, \log_2(\gamma(f)/\gamma_0))$) only when
  $P_{\max} = 1$. We formalize both the standard water-filling solution `waterFillingPSD` and the
  literal expression `waterFillingPSDLiteral`, prove Eq. (29) for `waterFillingPSD`, and prove
  the concrete counterexample `waterFillingPSDLiteral_rate_integrand_ne_of_P_max_ne_one` for
  $P_{\max} = 2$.
* In Section V.B, Eq. (30) (lines 678–680 of `arXiv:2111.08928v2`), the water-filling power
  constraint omits the positive-part truncation $\max(0, \cdot)$ (or active-support restriction
  $\{f : \gamma(f) \ge \gamma_0\}$) in the second integral $\int_0^\infty (1/\gamma_0 -
  1/\gamma(f))\,\mathrm{d}f$. We prove that the equality holds when $\gamma(f) \ge \gamma_0$ on
  the integration domain (`setIntegral_waterFillingPSD_eq_of_ge`) and provide a concrete
  counterexample on $[0, 1]$ (`setIntegral_waterFillingPSD_ne_untruncated`) where $\gamma(f) =
  1/2 < \gamma_0 = 1$ makes the untruncated integral strictly negative ($-1 \neq 0$).
-/

public section

namespace Papers.arxiv_2111_08928

open MeasureTheory

/-! ### Section V.A: Input Process CDF, Power Constraint, Channel Power Gain, and Effective Noise -/

/-- Finite-dimensional joint cumulative distribution function
$\mathbb{P}_{v_{\mathrm{T}}}[v_{\mathrm{T}}(t_1) \le v_1, \dots, v_{\mathrm{T}}(t_n) \le v_n]$
of a real-valued input voltage stochastic process $v_{\mathrm{T}} : \mathbb{R} \to \Omega \to
\mathbb{R}$ evaluated under a probability measure $\mu$ on $\Omega$. -/
noncomputable def processJointCDF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (v_T : ℝ → Ω → ℝ) (t v : Fin n → ℝ) : ℝ :=
  μ.real {ω | ∀ i, v_T (t i) ω ≤ v i}

/-- Unfolding lemma for `processJointCDF`. -/
theorem processJointCDF_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (v_T : ℝ → Ω → ℝ) (t v : Fin n → ℝ) :
    processJointCDF μ v_T t v = μ.real {ω | ∀ i, v_T (t i) ω ≤ v i} := by
  rfl

/-- `processJointCDF` is always non-negative. -/
theorem processJointCDF_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (v_T : ℝ → Ω → ℝ) (t v : Fin n → ℝ) :
    0 ≤ processJointCDF μ v_T t v := by
  unfold processJointCDF; exact measureReal_nonneg

/-- Under any probability measure $\mu$, `processJointCDF` is bounded above by $1$. -/
theorem processJointCDF_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (v_T : ℝ → Ω → ℝ) (t v : Fin n → ℝ) :
    processJointCDF μ v_T t v ≤ 1 := by
  unfold processJointCDF; exact measureReal_le_one

/-- Coordinatewise monotonicity of `processJointCDF`: if $v_i \le v_i'$ for every sample time
index $i$, then the joint CDF at $v$ does not exceed that at $v'$. -/
theorem processJointCDF_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} (v_T : ℝ → Ω → ℝ) {t v v' : Fin n → ℝ}
    (hv : ∀ i, v i ≤ v' i) :
    processJointCDF μ v_T t v ≤ processJointCDF μ v_T t v' := by
  unfold processJointCDF
  exact measureReal_mono (fun _ hω i ↦ le_trans (hω i) (hv i))

/-- Per-frequency transmit power spectral density constraint $P_{\mathrm{t}}(f) \le P_{\max}$ for
all frequencies $f$. -/
def IsPerFrequencyPowerBounded (P_t : ℝ → ℝ) (P_max : ℝ) : Prop :=
  ∀ f, P_t f ≤ P_max

/-- Unfolding lemma for `IsPerFrequencyPowerBounded`. -/
theorem isPerFrequencyPowerBounded_def (P_t : ℝ → ℝ) (P_max : ℝ) :
    IsPerFrequencyPowerBounded P_t P_max = (∀ f, P_t f ≤ P_max) := by
  rfl

@[simp, grind =]
theorem isPerFrequencyPowerBounded_iff (P_t : ℝ → ℝ) (P_max : ℝ) :
    IsPerFrequencyPowerBounded P_t P_max ↔ ∀ f, P_t f ≤ P_max := by
  rfl

/-- Under a pointwise transmit power spectral density bound $P_{\mathrm{t}}(f) \le P_{\max}$
(`IsPerFrequencyPowerBounded P_t P_max`), the band-limited achievable rate with non-negative $P_t$
and positive noise $N$ on `passband f_c W` does not exceed the rate under the constant PSD
$f \mapsto P_{\max}$. -/
theorem sisoBandAchievableRate_le_of_isPerFrequencyPowerBounded
    {f_c W P_max : ℝ} {P_t : ℝ → ℝ} {H : ℝ → ℂ} {N : ℝ → ℝ}
    (hBound : IsPerFrequencyPowerBounded P_t P_max)
    (hP_nonneg : ∀ f ∈ passband f_c W, 0 ≤ P_t f)
    (hN_pos : ∀ f ∈ passband f_c W, 0 < N f)
    (hInt_P : IntegrableOn (fun f ↦ Real.logb 2 (1 + sisoSpectralSNR P_t H N f)) (passband f_c W))
    (hInt_max :
      IntegrableOn (fun f ↦ Real.logb 2 (1 + sisoSpectralSNR (fun _ ↦ P_max) H N f))
        (passband f_c W)) :
    sisoBandAchievableRate f_c W P_t H N ≤
      sisoBandAchievableRate f_c W (fun _ ↦ P_max) H N := by
  rw [sisoBandAchievableRate_def, sisoBandAchievableRate_def]
  refine setIntegral_mono_on hInt_P hInt_max (by rw [passband_def]; exact measurableSet_Icc)
    fun f hf ↦ ?_
  have h1P : 0 < 1 + sisoSpectralSNR P_t H N f := by
    have hsn : 0 ≤ sisoSpectralSNR P_t H N f :=
      sisoSpectralSNR_nonneg (hP_nonneg f hf) (hN_pos f hf)
    linarith
  have h1max : 0 < 1 + sisoSpectralSNR (fun _ ↦ P_max) H N f := by
    have hle : sisoSpectralSNR P_t H N f ≤ sisoSpectralSNR (fun _ ↦ P_max) H N f := by
      rw [sisoSpectralSNR_def, sisoSpectralSNR_def]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hBound f) (sq_nonneg ‖H f‖)) (hN_pos f hf).le
    linarith
  have hle : sisoSpectralSNR P_t H N f ≤ sisoSpectralSNR (fun _ ↦ P_max) H N f := by
    rw [sisoSpectralSNR_def, sisoSpectralSNR_def]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hBound f) (sq_nonneg ‖H f‖)) (hN_pos f hf).le
  exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn h1P h1max (by linarith)

/-- Auxiliary noise numerator quantity
$$X(f) = |Z_{\mathrm{RT}}(f)|^2 \Re[Z_{\mathrm{T}}(f)] +
\Re\!\left[(R + \overline{Z_{\mathrm{T}}(f)}) Z_{\mathrm{TR}}(f) \Re[Z_{\mathrm{RT}}(f)] +
(R + Z_{\mathrm{T}}(f)) \overline{Z_{\mathrm{TR}}(f)} \Re[Z_{\mathrm{TR}}(f)]\right] +
|R + Z_{\mathrm{T}}(f)|^2 \Re[Z_{\mathrm{R}}(f)]$$
appearing in the SISO effective noise power spectral density. -/
noncomputable def sisoNoiseNumeratorX (R : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) : ℝ :=
  ‖Z_RT‖ ^ 2 * Z_T.re +
    (((R : ℂ) + star Z_T) * Z_TR * (Z_RT.re : ℂ) +
      ((R : ℂ) + Z_T) * star Z_TR * (Z_TR.re : ℂ)).re +
    ‖(R : ℂ) + Z_T‖ ^ 2 * Z_R.re

/-- Unfolding lemma for `sisoNoiseNumeratorX`. -/
theorem sisoNoiseNumeratorX_def (R : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R =
      ‖Z_RT‖ ^ 2 * Z_T.re +
        (((R : ℂ) + star Z_T) * Z_TR * (Z_RT.re : ℂ) +
          ((R : ℂ) + Z_T) * star Z_TR * (Z_TR.re : ℂ)).re +
        ‖(R : ℂ) + Z_T‖ ^ 2 * Z_R.re := by
  rfl

/-- In the reciprocal regime $Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$, the cross-correlation term in
`sisoNoiseNumeratorX` simplifies to
$2 \Re[(R + \overline{Z_{\mathrm{T}}}) Z_{\mathrm{RT}}] \Re[Z_{\mathrm{RT}}]$. -/
theorem sisoNoiseNumeratorX_of_reciprocal {Z_TR Z_RT : ℂ} (h : Z_TR = Z_RT)
    (R : ℝ) (Z_T Z_R : ℂ) :
    sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R =
      ‖Z_RT‖ ^ 2 * Z_T.re +
        2 * (((R : ℂ) + star Z_T) * Z_RT).re * Z_RT.re +
        ‖(R : ℂ) + Z_T‖ ^ 2 * Z_R.re := by
  unfold sisoNoiseNumeratorX
  rw [h]
  congr 1
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- In the unilateral far-field regime $Z_{\mathrm{TR}} = 0$, the cross-correlation term in
`sisoNoiseNumeratorX` vanishes and $X(f) = |Z_{\mathrm{RT}}|^2 \Re[Z_{\mathrm{T}}] +
|R + Z_{\mathrm{T}}|^2 \Re[Z_{\mathrm{R}}]$. -/
@[simp, grind =]
theorem sisoNoiseNumeratorX_of_unilateral (R : ℝ) (Z_T Z_RT Z_R : ℂ) :
    sisoNoiseNumeratorX R Z_T 0 Z_RT Z_R =
      ‖Z_RT‖ ^ 2 * Z_T.re + ‖(R : ℂ) + Z_T‖ ^ 2 * Z_R.re := by
  unfold sisoNoiseNumeratorX
  simp

/-- In the unilateral far-field regime $Z_{\mathrm{TR}} = 0$, `sisoNoiseNumeratorX` is non-negative
whenever $\Re[Z_{\mathrm{T}}] \ge 0$ and $\Re[Z_{\mathrm{R}}] \ge 0$. -/
theorem sisoNoiseNumeratorX_nonneg_of_unilateral {R : ℝ} {Z_T Z_RT Z_R : ℂ}
    (hZT : 0 ≤ Z_T.re) (hZR : 0 ≤ Z_R.re) :
    0 ≤ sisoNoiseNumeratorX R Z_T 0 Z_RT Z_R := by
  rw [sisoNoiseNumeratorX_of_unilateral]
  positivity

/-- In the unilateral far-field regime $Z_{\mathrm{TR}} = 0$, `sisoNoiseNumeratorX` is strictly
positive whenever $\Re[Z_{\mathrm{T}}] \ge 0$, $\Re[Z_{\mathrm{R}}] > 0$, and
$R + Z_{\mathrm{T}} \neq 0$. -/
theorem sisoNoiseNumeratorX_pos_of_unilateral {R : ℝ} {Z_T Z_RT Z_R : ℂ}
    (hZT : 0 ≤ Z_T.re) (hZR : 0 < Z_R.re) (hRZT : (R : ℂ) + Z_T ≠ 0) :
    0 < sisoNoiseNumeratorX R Z_T 0 Z_RT Z_R := by
  rw [sisoNoiseNumeratorX_of_unilateral]
  have h1 : 0 ≤ ‖Z_RT‖ ^ 2 * Z_T.re := mul_nonneg (sq_nonneg _) hZT
  have h2 : 0 < ‖(R : ℂ) + Z_T‖ ^ 2 * Z_R.re :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hRZT)) hZR
  linarith

/-- Sum-of-squares identity for `sisoNoiseNumeratorX` in a reciprocal two-port network
($Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$):
$$\Re[Z_{\mathrm{T}}] X(f) =
(\Re[Z_{\mathrm{RT}}] \Re[Z_{\mathrm{T}}] + (R + \Re[Z_{\mathrm{T}}]) \Re[Z_{\mathrm{RT}}])^2 +
(\Im[Z_{\mathrm{RT}}] \Re[Z_{\mathrm{T}}] + \Im[Z_{\mathrm{T}}] \Re[Z_{\mathrm{RT}}])^2 +
\|R + Z_{\mathrm{T}}\|^2 (\Re[Z_{\mathrm{T}}] \Re[Z_{\mathrm{R}}] - (\Re[Z_{\mathrm{RT}}])^2).$$ -/
theorem mul_sisoNoiseNumeratorX_of_reciprocal {Z_TR Z_RT : ℂ} (h : Z_TR = Z_RT)
    (R : ℝ) (Z_T Z_R : ℂ) :
    Z_T.re * sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R =
      (Z_RT.re * Z_T.re + (R + Z_T.re) * Z_RT.re) ^ 2 +
        (Z_RT.im * Z_T.re + Z_T.im * Z_RT.re) ^ 2 +
        ‖(R : ℂ) + Z_T‖ ^ 2 * (Z_T.re * Z_R.re - Z_RT.re ^ 2) := by
  rw [sisoNoiseNumeratorX_of_reciprocal h]
  have hnorm_RT : ‖Z_RT‖ ^ 2 = Z_RT.re ^ 2 + Z_RT.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hnorm_RZT : ‖(R : ℂ) + Z_T‖ ^ 2 = (R + Z_T.re) ^ 2 + Z_T.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    ring
  have hcross :
      (((R : ℂ) + star Z_T) * Z_RT).re =
        (R + Z_T.re) * Z_RT.re + Z_T.im * Z_RT.im := by
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.star_def,
      Complex.conj_re, Complex.add_im, Complex.ofReal_im, Complex.conj_im, zero_add]
    ring
  rw [hnorm_RT, hnorm_RZT, hcross]
  ring

/-- In any reciprocal passive two-port network ($Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$,
$\Re[Z_{\mathrm{T}}] > 0$, and $(\Re[Z_{\mathrm{RT}}])^2 \le \Re[Z_{\mathrm{T}}]
\Re[Z_{\mathrm{R}}]$), the noise numerator $X(f)$ is non-negative. -/
theorem sisoNoiseNumeratorX_nonneg_of_reciprocal {R : ℝ} {Z_T Z_TR Z_RT Z_R : ℂ}
    (hRecip : Z_TR = Z_RT) (hZT : 0 < Z_T.re)
    (hPass : Z_RT.re ^ 2 ≤ Z_T.re * Z_R.re) :
    0 ≤ sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R := by
  have hmul : 0 ≤ Z_T.re * sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R := by
    rw [mul_sisoNoiseNumeratorX_of_reciprocal hRecip]
    have hsub : 0 ≤ Z_T.re * Z_R.re - Z_RT.re ^ 2 := sub_nonneg.mpr hPass
    positivity
  exact nonneg_of_mul_nonneg_right hmul hZT

/-- Squared magnitude of the SISO circuit characteristic denominator:
$$Y(f) = \left|(R_{\mathrm{in}} + Z_{\mathrm{R}}(f))(R + Z_{\mathrm{T}}(f)) -
Z_{\mathrm{TR}}^2(f)\right|^2.$$ -/
noncomputable def sisoDenomSqY (R R_in : ℝ) (Z_T Z_TR Z_R : ℂ) : ℝ :=
  ‖sisoDeterminant R R_in Z_T Z_TR Z_R‖ ^ 2

/-- Unfolding lemma for `sisoDenomSqY`. -/
theorem sisoDenomSqY_def (R R_in : ℝ) (Z_T Z_TR Z_R : ℂ) :
    sisoDenomSqY R R_in Z_T Z_TR Z_R = ‖sisoDeterminant R R_in Z_T Z_TR Z_R‖ ^ 2 := by
  rfl

/-- Expanded expression for `sisoDenomSqY` in terms of the port impedances and terminations. -/
theorem sisoDenomSqY_eq (R R_in : ℝ) (Z_T Z_TR Z_R : ℂ) :
    sisoDenomSqY R R_in Z_T Z_TR Z_R =
      ‖((R_in : ℂ) + Z_R) * ((R : ℂ) + Z_T) - Z_TR ^ 2‖ ^ 2 := by
  rw [sisoDenomSqY_def, sisoDeterminant_def]

/-- `sisoDenomSqY` is always non-negative. -/
theorem sisoDenomSqY_nonneg (R R_in : ℝ) (Z_T Z_TR Z_R : ℂ) :
    0 ≤ sisoDenomSqY R R_in Z_T Z_TR Z_R := by
  unfold sisoDenomSqY; exact sq_nonneg _

/-- `sisoDenomSqY` is strictly positive whenever the circuit determinant `sisoDeterminant` is
nonzero. -/
theorem sisoDenomSqY_pos {R R_in : ℝ} {Z_T Z_TR Z_R : ℂ}
    (hDet : sisoDeterminant R R_in Z_T Z_TR Z_R ≠ 0) :
    0 < sisoDenomSqY R R_in Z_T Z_TR Z_R := by
  unfold sisoDenomSqY; exact sq_pos_of_pos (norm_pos_iff.mpr hDet)

/-- Sufficient condition for the SISO circuit determinant to be nonzero: if
$R + \Re[Z_{\mathrm{T}}] > 0$, $R_{\mathrm{in}} + \Re[Z_{\mathrm{R}}] > 0$, and
$\|Z_{\mathrm{TR}}\|^2 < (R_{\mathrm{in}} + \Re[Z_{\mathrm{R}}])(R + \Re[Z_{\mathrm{T}}])$, then
`sisoDeterminant R R_in Z_T Z_TR Z_R ≠ 0`. -/
theorem sisoDeterminant_ne_zero_of_norm_sq_lt {R R_in : ℝ} {Z_T Z_TR Z_R : ℂ}
    (hRT : 0 < R + Z_T.re) (hRR : 0 < R_in + Z_R.re)
    (hTR : ‖Z_TR‖ ^ 2 < (R_in + Z_R.re) * (R + Z_T.re)) :
    sisoDeterminant R R_in Z_T Z_TR Z_R ≠ 0 := by
  rw [sisoDeterminant_def]
  intro h0
  have heq : ((R_in : ℂ) + Z_R) * ((R : ℂ) + Z_T) = Z_TR ^ 2 := sub_eq_zero.mp h0
  have hnorm_eq : ‖((R_in : ℂ) + Z_R) * ((R : ℂ) + Z_T)‖ = ‖Z_TR ^ 2‖ :=
    congr_arg norm heq
  rw [norm_mul, norm_pow] at hnorm_eq
  have hle1 : R_in + Z_R.re ≤ ‖(R_in : ℂ) + Z_R‖ := by
    have hre : ((R_in : ℂ) + Z_R).re = R_in + Z_R.re := by simp
    rw [← hre]
    exact Complex.re_le_norm _
  have hle2 : R + Z_T.re ≤ ‖(R : ℂ) + Z_T‖ := by
    have hre : ((R : ℂ) + Z_T).re = R + Z_T.re := by simp
    rw [← hre]
    exact Complex.re_le_norm _
  have hprod :
      (R_in + Z_R.re) * (R + Z_T.re) ≤ ‖(R_in : ℂ) + Z_R‖ * ‖(R : ℂ) + Z_T‖ :=
    mul_le_mul hle1 hle2 hRT.le (le_trans hRR.le hle1)
  linarith

/-- In the unilateral far-field regime $Z_{\mathrm{TR}} = 0$, the SISO circuit determinant is
nonzero whenever $R + \Re[Z_{\mathrm{T}}] > 0$ and $R_{\mathrm{in}} + \Re[Z_{\mathrm{R}}] > 0$. -/
theorem sisoDeterminant_unilateral_ne_zero {R R_in : ℝ} {Z_T Z_R : ℂ}
    (hRT : 0 < R + Z_T.re) (hRR : 0 < R_in + Z_R.re) :
    sisoDeterminant R R_in Z_T 0 Z_R ≠ 0 := by
  refine sisoDeterminant_ne_zero_of_norm_sq_lt hRT hRR ?_
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact mul_pos hRR hRT

/-- SISO wireless channel power gain
$$|H(f)|^2 = \frac{\beta^2 R_{\mathrm{in}}^2 |Z_{\mathrm{RT}}(f)|^2}{Y(f)}.$$ -/
noncomputable def sisoChannelPower (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) : ℝ :=
  β ^ 2 * R_in ^ 2 * ‖Z_RT‖ ^ 2 / sisoDenomSqY R R_in Z_T Z_TR Z_R

/-- Unfolding lemma for `sisoChannelPower`. -/
theorem sisoChannelPower_def (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    sisoChannelPower β R R_in Z_T Z_TR Z_RT Z_R =
      β ^ 2 * R_in ^ 2 * ‖Z_RT‖ ^ 2 / sisoDenomSqY R R_in Z_T Z_TR Z_R := by
  rfl

/-- The squared magnitude `‖sisoChannelTransfer ...‖ ^ 2` of the SISO channel transfer function
$H(f)$ equals `sisoChannelPower`. -/
theorem norm_sq_sisoChannelTransfer_eq_sisoChannelPower
    (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    ‖sisoChannelTransfer β R R_in Z_T Z_TR Z_RT Z_R‖ ^ 2 =
      sisoChannelPower β R R_in Z_T Z_TR Z_RT Z_R := by
  rw [sisoChannelTransfer_def, sisoChannelPower_def, sisoDenomSqY_def]
  rw [norm_div, div_pow, norm_mul, mul_pow, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow]

/-- `sisoChannelPower` is always non-negative. -/
theorem sisoChannelPower_nonneg (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    0 ≤ sisoChannelPower β R R_in Z_T Z_TR Z_RT Z_R := by
  rw [← norm_sq_sisoChannelTransfer_eq_sisoChannelPower]
  exact sq_nonneg _

/-- `sisoChannelPower` is strictly positive whenever $\beta \neq 0$, $R_{\mathrm{in}} \neq 0$,
$Z_{\mathrm{RT}} \neq 0$, and the circuit determinant is nonzero. -/
theorem sisoChannelPower_pos {β R R_in : ℝ} {Z_T Z_TR Z_RT Z_R : ℂ}
    (hβ : β ≠ 0) (hRin : R_in ≠ 0) (hZRT : Z_RT ≠ 0)
    (hDet : sisoDeterminant R R_in Z_T Z_TR Z_R ≠ 0) :
    0 < sisoChannelPower β R R_in Z_T Z_TR Z_RT Z_R := by
  unfold sisoChannelPower
  have hY : 0 < sisoDenomSqY R R_in Z_T Z_TR Z_R := sisoDenomSqY_pos hDet
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hRin2 : 0 < R_in ^ 2 := sq_pos_of_ne_zero hRin
  have hZRT2 : 0 < ‖Z_RT‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hZRT)
  positivity

/-- Effective SISO noise power spectral density
$$N(f) = k_{\mathrm{b}} T \frac{R_{\mathrm{in}}}{R}
\left[(N_{\mathrm{f}} - 1) + \beta^2 R_{\mathrm{in}} \frac{X(f)}{Y(f)}\right].$$ -/
noncomputable def sisoEffectiveNoisePSD
    (k_b T R R_in N_f β : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) : ℝ :=
  k_b * T * (R_in / R) *
    ((N_f - 1) +
      β ^ 2 * R_in *
        (sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R / sisoDenomSqY R R_in Z_T Z_TR Z_R))

/-- Unfolding lemma for `sisoEffectiveNoisePSD`. -/
theorem sisoEffectiveNoisePSD_def
    (k_b T R R_in N_f β : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    sisoEffectiveNoisePSD k_b T R R_in N_f β Z_T Z_TR Z_RT Z_R =
      k_b * T * (R_in / R) *
        ((N_f - 1) +
          β ^ 2 * R_in *
            (sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R / sisoDenomSqY R R_in Z_T Z_TR Z_R)) := by
  rfl

/-- Total output noise voltage power spectral density $\mathbb{E}[|W(f)|^2]$ formed from the
LNA intrinsic noise PSD `lnaIntrinsicNoisePSD` and the port Nyquist thermal noise auto/cross-PSDs
`thermalNoisePSD`. -/
noncomputable def sisoOutputNoiseVoltagePSD
    (k_b T R R_in N_f β : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) : ℝ :=
  lnaIntrinsicNoisePSD k_b T R_in N_f +
    β ^ 2 * R_in ^ 2 *
      ((‖Z_RT‖ ^ 2 * thermalNoisePSD k_b T Z_T +
          (((R : ℂ) + star Z_T) * Z_TR * (thermalNoisePSD k_b T Z_RT : ℂ) +
            ((R : ℂ) + Z_T) * star Z_TR * (thermalNoisePSD k_b T Z_TR : ℂ)).re +
          ‖(R : ℂ) + Z_T‖ ^ 2 * thermalNoisePSD k_b T Z_R) /
        sisoDenomSqY R R_in Z_T Z_TR Z_R)

/-- Unfolding lemma for `sisoOutputNoiseVoltagePSD`. -/
theorem sisoOutputNoiseVoltagePSD_def
    (k_b T R R_in N_f β : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    sisoOutputNoiseVoltagePSD k_b T R R_in N_f β Z_T Z_TR Z_RT Z_R =
      lnaIntrinsicNoisePSD k_b T R_in N_f +
        β ^ 2 * R_in ^ 2 *
          ((‖Z_RT‖ ^ 2 * thermalNoisePSD k_b T Z_T +
              (((R : ℂ) + star Z_T) * Z_TR * (thermalNoisePSD k_b T Z_RT : ℂ) +
                ((R : ℂ) + Z_T) * star Z_TR * (thermalNoisePSD k_b T Z_TR : ℂ)).re +
              ‖(R : ℂ) + Z_T‖ ^ 2 * thermalNoisePSD k_b T Z_R) /
            sisoDenomSqY R R_in Z_T Z_TR Z_R) := by
  rfl

/-- Derivation of the effective noise power spectral density $N(f)$ from the output noise voltage
PSD: normalizing `sisoOutputNoiseVoltagePSD` by the generator resistance factor $4 R$ yields
`sisoEffectiveNoisePSD`. -/
theorem sisoEffectiveNoisePSD_eq_div_four_mul_R
    {R : ℝ} (hR : R ≠ 0) (k_b T R_in N_f β : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    (1 / (4 * R)) * sisoOutputNoiseVoltagePSD k_b T R R_in N_f β Z_T Z_TR Z_RT Z_R =
      sisoEffectiveNoisePSD k_b T R R_in N_f β Z_T Z_TR Z_RT Z_R := by
  rw [sisoOutputNoiseVoltagePSD_def, sisoEffectiveNoisePSD_def, sisoNoiseNumeratorX_def,
    lnaIntrinsicNoisePSD_def, thermalNoisePSD_def, thermalNoisePSD_def, thermalNoisePSD_def,
    thermalNoisePSD_def]
  have hre :
      (((R : ℂ) + star Z_T) * Z_TR * ((4 * k_b * T * Z_RT.re : ℝ) : ℂ) +
          ((R : ℂ) + Z_T) * star Z_TR * ((4 * k_b * T * Z_TR.re : ℝ) : ℂ)).re =
        4 * k_b * T *
          (((R : ℂ) + star Z_T) * Z_TR * (Z_RT.re : ℂ) +
            ((R : ℂ) + Z_T) * star Z_TR * (Z_TR.re : ℂ)).re := by
    have hfactor :
        ((R : ℂ) + star Z_T) * Z_TR * ((4 * k_b * T * Z_RT.re : ℝ) : ℂ) +
            ((R : ℂ) + Z_T) * star Z_TR * ((4 * k_b * T * Z_TR.re : ℝ) : ℂ) =
          ((4 * k_b * T : ℝ) : ℂ) *
            (((R : ℂ) + star Z_T) * Z_TR * (Z_RT.re : ℂ) +
              ((R : ℂ) + Z_T) * star Z_TR * (Z_TR.re : ℂ)) := by
      push_cast
      ring
    rw [hfactor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  field_simp [hR]

private theorem norm_sq_add_mul_linear_comb (a c z₁ z₂ x y : ℂ) :
    ‖a + c * (z₁ * x + z₂ * y)‖ ^ 2 =
      ‖a‖ ^ 2 +
        2 * ((star c * star z₁) * (a * star x) + (star c * star z₂) * (a * star y)).re +
        ‖c‖ ^ 2 *
          (‖z₁‖ ^ 2 * ‖x‖ ^ 2 +
            (z₁ * star z₂ * (x * star y) + star z₁ * z₂ * (y * star x)).re +
            ‖z₂‖ ^ 2 * ‖y‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem norm_ofReal_sq (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Second-moment Bochner integral derivation of `sisoOutputNoiseVoltagePSD` from the random
output noise voltage `sisoOutputNoise`: over any measure space $(\Omega, \mu)$, if the complex
noise signals $V_{\mathrm{N,T}}, V_{\mathrm{N,R}}, V_{\mathrm{N,LNA}} \in L^2(\Omega, \mu)$ have
uncorrelated LNA intrinsic noise, LNA auto-PSD `lnaIntrinsicNoisePSD`, port thermal auto-PSDs
`thermalNoisePSD`, and port cross-correlation matching either the reciprocal regime
$Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$ or the unilateral regime $Z_{\mathrm{TR}} = 0$, then
$\int \|W(\omega)\|^2\,\mathrm{d}\mu(\omega)$ equals `sisoOutputNoiseVoltagePSD`. -/
theorem integral_norm_sq_sisoOutputNoise_eq_sisoOutputNoiseVoltagePSD
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k_b T R R_in N_f β : ℝ} {Z_T Z_TR Z_RT Z_R : ℂ}
    {V_NT V_NR V_NLNA : Ω → ℂ}
    (hNT : MemLp V_NT 2 μ) (hNR : MemLp V_NR 2 μ) (hNLNA : MemLp V_NLNA 2 μ)
    (hLNA_NT : ∫ ω, V_NLNA ω * star (V_NT ω) ∂μ = 0)
    (hLNA_NR : ∫ ω, V_NLNA ω * star (V_NR ω) ∂μ = 0)
    (hPSD_LNA : ∫ ω, ‖V_NLNA ω‖ ^ 2 ∂μ = lnaIntrinsicNoisePSD k_b T R_in N_f)
    (hPSD_T : ∫ ω, ‖V_NT ω‖ ^ 2 ∂μ = thermalNoisePSD k_b T Z_T)
    (hPSD_R : ∫ ω, ‖V_NR ω‖ ^ 2 ∂μ = thermalNoisePSD k_b T Z_R)
    (hCross :
      (Z_TR = Z_RT ∧ ∫ ω, V_NT ω * star (V_NR ω) ∂μ = (thermalNoisePSD k_b T Z_TR : ℂ)) ∨
        (Z_TR = 0 ∧ ∫ ω, V_NT ω * star (V_NR ω) ∂μ = 0)) :
    ∫ ω, ‖sisoOutputNoise β R R_in Z_T Z_TR Z_RT Z_R (V_NT ω) (V_NR ω) (V_NLNA ω)‖ ^ 2 ∂μ =
      sisoOutputNoiseVoltagePSD k_b T R R_in N_f β Z_T Z_TR Z_RT Z_R := by
  let c : ℂ := (β * R_in : ℂ) / sisoDeterminant R R_in Z_T Z_TR Z_R
  let z₂ : ℂ := (R : ℂ) + Z_T
  let g₂ : Ω → ℂ := fun ω ↦
    (star c * star Z_RT) * (V_NLNA ω * star (V_NT ω)) +
      (star c * star z₂) * (V_NLNA ω * star (V_NR ω))
  let g₃ : Ω → ℂ := fun ω ↦
    Z_RT * star z₂ * (V_NT ω * star (V_NR ω)) + star Z_RT * z₂ * (V_NR ω * star (V_NT ω))
  let h₃ : Ω → ℝ := fun ω ↦ ‖Z_RT‖ ^ 2 * ‖V_NT ω‖ ^ 2 + (g₃ ω).re + ‖z₂‖ ^ 2 * ‖V_NR ω‖ ^ 2
  have hILNA_sq : Integrable (fun ω ↦ ‖V_NLNA ω‖ ^ 2) μ := hNLNA.integrable_norm_pow (by decide)
  have hIT_sq : Integrable (fun ω ↦ ‖V_NT ω‖ ^ 2) μ := hNT.integrable_norm_pow (by decide)
  have hIR_sq : Integrable (fun ω ↦ ‖V_NR ω‖ ^ 2) μ := hNR.integrable_norm_pow (by decide)
  have hILNA_T : Integrable (fun ω ↦ V_NLNA ω * star (V_NT ω)) μ := hNLNA.integrable_mul hNT.star
  have hILNA_R : Integrable (fun ω ↦ V_NLNA ω * star (V_NR ω)) μ := hNLNA.integrable_mul hNR.star
  have hIT_R : Integrable (fun ω ↦ V_NT ω * star (V_NR ω)) μ := hNT.integrable_mul hNR.star
  have hIR_T : Integrable (fun ω ↦ V_NR ω * star (V_NT ω)) μ := hNR.integrable_mul hNT.star
  have hg₂_1 : Integrable (fun ω ↦ (star c * star Z_RT) * (V_NLNA ω * star (V_NT ω))) μ :=
    hILNA_T.const_mul _
  have hg₂_2 : Integrable (fun ω ↦ (star c * star z₂) * (V_NLNA ω * star (V_NR ω))) μ :=
    hILNA_R.const_mul _
  have hg₂ : Integrable g₂ μ := hg₂_1.add hg₂_2
  have hg₃_1 : Integrable (fun ω ↦ Z_RT * star z₂ * (V_NT ω * star (V_NR ω))) μ :=
    hIT_R.const_mul _
  have hg₃_2 : Integrable (fun ω ↦ star Z_RT * z₂ * (V_NR ω * star (V_NT ω))) μ :=
    hIR_T.const_mul _
  have hg₃ : Integrable g₃ μ := hg₃_1.add hg₃_2
  have hg₃_re : Integrable (fun ω ↦ (g₃ ω).re) μ := hg₃.re
  have hg₂_re2 : Integrable (fun ω ↦ 2 * (g₂ ω).re) μ := hg₂.re.const_mul 2
  have hInt_12 : Integrable (fun ω ↦ ‖V_NLNA ω‖ ^ 2 + 2 * (g₂ ω).re) μ := hILNA_sq.add hg₂_re2
  have hIT_term : Integrable (fun ω ↦ ‖Z_RT‖ ^ 2 * ‖V_NT ω‖ ^ 2) μ := hIT_sq.const_mul _
  have hIR_term : Integrable (fun ω ↦ ‖z₂‖ ^ 2 * ‖V_NR ω‖ ^ 2) μ := hIR_sq.const_mul _
  have hh₃_12 : Integrable (fun ω ↦ ‖Z_RT‖ ^ 2 * ‖V_NT ω‖ ^ 2 + (g₃ ω).re) μ :=
    hIT_term.add hg₃_re
  have hh₃_c : Integrable (fun ω ↦ ‖c‖ ^ 2 * h₃ ω) μ := (hh₃_12.add hIR_term).const_mul (‖c‖ ^ 2)
  have hpointwise :
      (fun ω ↦
        ‖sisoOutputNoise β R R_in Z_T Z_TR Z_RT Z_R (V_NT ω) (V_NR ω) (V_NLNA ω)‖ ^ 2) =
      fun ω ↦ ‖V_NLNA ω‖ ^ 2 + 2 * (g₂ ω).re + ‖c‖ ^ 2 * h₃ ω := by
    ext ω
    rw [sisoOutputNoise_def, ← div_mul_eq_mul_div]
    exact norm_sq_add_mul_linear_comb (V_NLNA ω) c Z_RT z₂ (V_NT ω) (V_NR ω)
  rw [hpointwise, integral_add hInt_12 hh₃_c, integral_add hILNA_sq hg₂_re2,
    integral_const_mul, integral_const_mul]
  have hint_g₂_re : ∫ ω, (g₂ ω).re ∂μ = (∫ ω, g₂ ω ∂μ).re := integral_re hg₂
  have hint_g₂ : ∫ ω, g₂ ω ∂μ = 0 := by
    dsimp only [g₂]
    rw [integral_add hg₂_1 hg₂_2, integral_const_mul, integral_const_mul, hLNA_NT, hLNA_NR,
      mul_zero, mul_zero, add_zero]
  rw [hint_g₂_re, hint_g₂, Complex.zero_re, mul_zero, add_zero]
  have hint_h₃ :
      ∫ ω, h₃ ω ∂μ =
        ‖Z_RT‖ ^ 2 * (∫ ω, ‖V_NT ω‖ ^ 2 ∂μ) + (∫ ω, g₃ ω ∂μ).re +
          ‖z₂‖ ^ 2 * (∫ ω, ‖V_NR ω‖ ^ 2 ∂μ) := by
    dsimp only [h₃]
    rw [integral_add hh₃_12 hIR_term, integral_add hIT_term hg₃_re,
      integral_const_mul, integral_const_mul]
    have hre₃ : ∫ ω, (g₃ ω).re ∂μ = (∫ ω, g₃ ω ∂μ).re := integral_re hg₃
    rw [hre₃]
  have hNR_NT : ∫ ω, V_NR ω * star (V_NT ω) ∂μ = star (∫ ω, V_NT ω * star (V_NR ω) ∂μ) := by
    have hfn : (fun ω ↦ V_NR ω * star (V_NT ω)) =
        fun ω ↦ (starRingEnd ℂ) (V_NT ω * star (V_NR ω)) := by ext ω; simp [mul_comm]
    rw [hfn, integral_conj, ← Complex.star_def]
  have hint_g₃ :
      (∫ ω, g₃ ω ∂μ).re =
        (((R : ℂ) + star Z_T) * Z_TR * (thermalNoisePSD k_b T Z_RT : ℂ) +
          ((R : ℂ) + Z_T) * star Z_TR * (thermalNoisePSD k_b T Z_TR : ℂ)).re := by
    rw [show ∫ ω, g₃ ω ∂μ = Z_RT * star z₂ * (∫ ω, V_NT ω * star (V_NR ω) ∂μ) +
        star Z_RT * z₂ * (∫ ω, V_NR ω * star (V_NT ω) ∂μ) by
      dsimp only [g₃]; rw [integral_add hg₃_1 hg₃_2, integral_const_mul, integral_const_mul]]
    rw [hNR_NT]
    dsimp only [z₂]
    rcases hCross with ⟨hRecip, hCrossInt⟩ | ⟨hZTR, hCrossInt⟩
    · rw [hCrossInt, ← hRecip]
      congr 1; simp only [star_add, Complex.star_def, Complex.conj_ofReal]; ring
    · rw [hCrossInt, hZTR]; simp
  have hc_norm : ‖c‖ ^ 2 = β ^ 2 * R_in ^ 2 / sisoDenomSqY R R_in Z_T Z_TR Z_R := by
    dsimp only [c]
    rw [sisoDenomSqY_def, norm_div, div_pow, ← Complex.ofReal_mul, norm_ofReal_sq, mul_pow]
  rw [hint_h₃, hPSD_LNA, hPSD_T, hPSD_R, hint_g₃, hc_norm, sisoOutputNoiseVoltagePSD_def,
    div_mul_eq_mul_div, ← mul_div_assoc]

/-- Stochastic Bochner expectation derivation of `sisoEffectiveNoisePSD` directly from the second
moment of `sisoOutputNoise`: for $R \neq 0$ and $L^2(\Omega, \mu)$ noise signals satisfying the
uncorrelated LNA and reciprocal or unilateral Nyquist thermal correlation conditions, normalizing
$\int \|W(\omega)\|^2\,\mathrm{d}\mu(\omega)$ by $4 R$ yields `sisoEffectiveNoisePSD`. -/
theorem integral_norm_sq_sisoOutputNoise_div_four_mul_R
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k_b T R R_in N_f β : ℝ} {Z_T Z_TR Z_RT Z_R : ℂ}
    {V_NT V_NR V_NLNA : Ω → ℂ}
    (hR : R ≠ 0)
    (hNT : MemLp V_NT 2 μ) (hNR : MemLp V_NR 2 μ) (hNLNA : MemLp V_NLNA 2 μ)
    (hLNA_NT : ∫ ω, V_NLNA ω * star (V_NT ω) ∂μ = 0)
    (hLNA_NR : ∫ ω, V_NLNA ω * star (V_NR ω) ∂μ = 0)
    (hPSD_LNA : ∫ ω, ‖V_NLNA ω‖ ^ 2 ∂μ = lnaIntrinsicNoisePSD k_b T R_in N_f)
    (hPSD_T : ∫ ω, ‖V_NT ω‖ ^ 2 ∂μ = thermalNoisePSD k_b T Z_T)
    (hPSD_R : ∫ ω, ‖V_NR ω‖ ^ 2 ∂μ = thermalNoisePSD k_b T Z_R)
    (hCross :
      (Z_TR = Z_RT ∧ ∫ ω, V_NT ω * star (V_NR ω) ∂μ = (thermalNoisePSD k_b T Z_TR : ℂ)) ∨
        (Z_TR = 0 ∧ ∫ ω, V_NT ω * star (V_NR ω) ∂μ = 0)) :
    (1 / (4 * R)) *
        ∫ ω, ‖sisoOutputNoise β R R_in Z_T Z_TR Z_RT Z_R (V_NT ω) (V_NR ω) (V_NLNA ω)‖ ^ 2 ∂μ =
      sisoEffectiveNoisePSD k_b T R R_in N_f β Z_T Z_TR Z_RT Z_R := by
  rw [integral_norm_sq_sisoOutputNoise_eq_sisoOutputNoiseVoltagePSD μ hNT hNR hNLNA hLNA_NT
    hLNA_NR hPSD_LNA hPSD_T hPSD_R hCross]
  exact sisoEffectiveNoisePSD_eq_div_four_mul_R hR k_b T R_in N_f β Z_T Z_TR Z_RT Z_R

/-- Concrete intended-domain non-vacuity on $\Omega = \mathrm{Fin}\,3$ equipped with counting
measure: for any passive reciprocal or unilateral parameters ($k_{\mathrm{b}} > 0$, $T > 0$,
$R_{\mathrm{in}} \ge 0$, $N_{\mathrm{f}} \ge 1$, $\Re[Z_{\mathrm{T}}] > 0$,
$\Re[Z_{\mathrm{R}}] \ge 0$, and either $Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$ with
$(\Re[Z_{\mathrm{RT}}])^2 \le \Re[Z_{\mathrm{T}}] \Re[Z_{\mathrm{R}}]$ or
$Z_{\mathrm{TR}} = 0$), there exist $L^2$ complex random noise variables simultaneously
satisfying all correlation and auto-PSD hypotheses of
`integral_norm_sq_sisoOutputNoise_div_four_mul_R`. -/
theorem exists_noise_signals_memLp_two
    {k_b T R_in N_f : ℝ} {Z_T Z_TR Z_RT Z_R : ℂ}
    (hkb : 0 < k_b) (hT : 0 < T) (hRin : 0 ≤ R_in) (hNf : 1 ≤ N_f)
    (hZT : 0 < Z_T.re) (hZR : 0 ≤ Z_R.re)
    (hRegime : (Z_TR = Z_RT ∧ Z_RT.re ^ 2 ≤ Z_T.re * Z_R.re) ∨ Z_TR = 0) :
    ∃ V_NT V_NR V_NLNA : Fin 3 → ℂ,
      MemLp V_NT 2 (Measure.count : Measure (Fin 3)) ∧
      MemLp V_NR 2 (Measure.count : Measure (Fin 3)) ∧
      MemLp V_NLNA 2 (Measure.count : Measure (Fin 3)) ∧
      ∫ i, V_NLNA i * star (V_NT i) ∂(Measure.count : Measure (Fin 3)) = 0 ∧
      ∫ i, V_NLNA i * star (V_NR i) ∂(Measure.count : Measure (Fin 3)) = 0 ∧
      ∫ i, ‖V_NLNA i‖ ^ 2 ∂(Measure.count : Measure (Fin 3)) =
        lnaIntrinsicNoisePSD k_b T R_in N_f ∧
      ∫ i, ‖V_NT i‖ ^ 2 ∂(Measure.count : Measure (Fin 3)) =
        thermalNoisePSD k_b T Z_T ∧
      ∫ i, ‖V_NR i‖ ^ 2 ∂(Measure.count : Measure (Fin 3)) =
        thermalNoisePSD k_b T Z_R ∧
      ((Z_TR = Z_RT ∧
          ∫ i, V_NT i * star (V_NR i) ∂(Measure.count : Measure (Fin 3)) =
            (thermalNoisePSD k_b T Z_TR : ℂ)) ∨
        (Z_TR = 0 ∧
          ∫ i, V_NT i * star (V_NR i) ∂(Measure.count : Measure (Fin 3)) = 0)) := by
  let S_LNA : ℝ := lnaIntrinsicNoisePSD k_b T R_in N_f
  let S_T : ℝ := thermalNoisePSD k_b T Z_T
  let S_R : ℝ := thermalNoisePSD k_b T Z_R
  let S_TR : ℝ := thermalNoisePSD k_b T Z_TR
  have hS_LNA : 0 ≤ S_LNA := by
    dsimp only [S_LNA]; rw [lnaIntrinsicNoisePSD_def]
    have : 0 ≤ N_f - 1 := sub_nonneg.mpr hNf; positivity
  have hS_T_pos : 0 < S_T := by dsimp only [S_T]; rw [thermalNoisePSD_def]; positivity
  have hDiff : 0 ≤ S_R - S_TR ^ 2 / S_T := by
    rcases hRegime with ⟨hRecip, hPass⟩ | hZTR
    · refine sub_nonneg.mpr ((div_le_iff₀ hS_T_pos).mpr ?_)
      dsimp only [S_TR, S_R, S_T]
      rw [thermalNoisePSD_def, thermalNoisePSD_def, thermalNoisePSD_def, hRecip]
      nlinarith [sq_nonneg (4 * k_b * T)]
    · have hS_R : 0 ≤ S_R := by dsimp only [S_R]; rw [thermalNoisePSD_def]; positivity
      have h0 : S_TR = 0 := by dsimp only [S_TR]; rw [thermalNoisePSD_def, hZTR]; simp
      rw [h0]; simpa using hS_R
  let V_NT : Fin 3 → ℂ := ![0, (Real.sqrt S_T : ℂ), 0]
  let V_NR : Fin 3 → ℂ :=
    ![0, ((S_TR / Real.sqrt S_T : ℝ) : ℂ), (Real.sqrt (S_R - S_TR ^ 2 / S_T) : ℂ)]
  let V_NLNA : Fin 3 → ℂ := ![(Real.sqrt S_LNA : ℂ), 0, 0]
  refine ⟨V_NT, V_NR, V_NLNA, MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [integral_count, Fin.sum_univ_three, V_NLNA, V_NT]
  · simp [integral_count, Fin.sum_univ_three, V_NLNA, V_NR]
  · simp [integral_count, Fin.sum_univ_three, V_NLNA, Real.sq_sqrt hS_LNA]; rfl
  · simp [integral_count, Fin.sum_univ_three, V_NT, Real.sq_sqrt hS_T_pos.le]; rfl
  · rw [integral_count, Fin.sum_univ_three]
    simp only [V_NR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, norm_ofReal_sq, div_pow,
      Real.sq_sqrt hS_T_pos.le, Real.sq_sqrt hDiff]
    ring
  · have hCrossInt :
        ∫ i, V_NT i * star (V_NR i) ∂(Measure.count : Measure (Fin 3)) = (S_TR : ℂ) := by
      rw [integral_count, Fin.sum_univ_three]
      simp only [V_NT, V_NR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact congr_arg _ (mul_div_cancel₀ S_TR (Real.sqrt_pos.mpr hS_T_pos).ne')
    rcases hRegime with ⟨hRecip, _⟩ | hZTR
    · exact Or.inl ⟨hRecip, hCrossInt⟩
    · refine Or.inr ⟨hZTR, ?_⟩
      rw [hCrossInt]; dsimp only [S_TR]
      rw [thermalNoisePSD_def, hZTR, Complex.zero_re, mul_zero, Complex.ofReal_zero]

/-- `sisoEffectiveNoisePSD` is strictly positive whenever $k_{\mathrm{b}} > 0$, $T > 0$, $R > 0$,
$R_{\mathrm{in}} > 0$, $N_{\mathrm{f}} \ge 1$, $X(f) \ge 0$, the circuit determinant is nonzero
($Y(f) > 0$), and either $N_{\mathrm{f}} > 1$ or $\beta \neq 0 \land X(f) > 0$. -/
theorem sisoEffectiveNoisePSD_pos_of_N_f_gt_one
    {k_b T R R_in N_f β : ℝ} {Z_T Z_TR Z_RT Z_R : ℂ}
    (hkb : 0 < k_b) (hT : 0 < T) (hR : 0 < R) (hRin : 0 < R_in)
    (hNf : 1 ≤ N_f) (hX : 0 ≤ sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R)
    (hDet : sisoDeterminant R R_in Z_T Z_TR Z_R ≠ 0)
    (hPos : 1 < N_f ∨ (β ≠ 0 ∧ 0 < sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R)) :
    0 < sisoEffectiveNoisePSD k_b T R R_in N_f β Z_T Z_TR Z_RT Z_R := by
  unfold sisoEffectiveNoisePSD
  have hY : 0 < sisoDenomSqY R R_in Z_T Z_TR Z_R := sisoDenomSqY_pos hDet
  have hNf_sub : 0 ≤ N_f - 1 := sub_nonneg.mpr hNf
  have hterm :
      0 ≤ β ^ 2 * R_in *
        (sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R / sisoDenomSqY R R_in Z_T Z_TR Z_R) := by
    positivity
  have hbracket :
      0 < (N_f - 1) +
        β ^ 2 * R_in *
          (sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R / sisoDenomSqY R R_in Z_T Z_TR Z_R) := by
    rcases hPos with hNf_gt | ⟨hβ, hX_pos⟩
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hNf_gt) hterm
    · have hterm_pos :
          0 < β ^ 2 * R_in *
            (sisoNoiseNumeratorX R Z_T Z_TR Z_RT Z_R / sisoDenomSqY R R_in Z_T Z_TR Z_R) := by
        have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
        positivity
      exact add_pos_of_nonneg_of_pos hNf_sub hterm_pos
  positivity

/-- Specialization of `sisoChannelPower` to Chu's $\mathrm{TM}_1$ antennas in the near-field
regime ($Z_{\mathrm{TR}} = Z_{\mathrm{RT}} = Z_{\mathrm{RT}}^{\mathrm{Chu,NF}}$). -/
noncomputable def chuNearFieldChannelPower
    (β R R_in a_T a_R c R₁ R₂ d θ_β θ_γ f : ℝ) : ℝ :=
  let Z_T := chuImpedance a_T c R₁ f
  let Z_R := chuImpedance a_R c R₂ f
  let Z_RT := chuNearFieldMutualImpedance (wavenumber c f) c f Z_T.re Z_R.re d θ_β θ_γ
  sisoChannelPower β R R_in Z_T Z_RT Z_RT Z_R

/-- Unfolding lemma for `chuNearFieldChannelPower`. -/
theorem chuNearFieldChannelPower_def (β R R_in a_T a_R c R₁ R₂ d θ_β θ_γ f : ℝ) :
    chuNearFieldChannelPower β R R_in a_T a_R c R₁ R₂ d θ_β θ_γ f =
      let Z_T := chuImpedance a_T c R₁ f
      let Z_R := chuImpedance a_R c R₂ f
      let Z_RT := chuNearFieldMutualImpedance (wavenumber c f) c f Z_T.re Z_R.re d θ_β θ_γ
      sisoChannelPower β R R_in Z_T Z_RT Z_RT Z_R := by rfl

/-- Specialization of `sisoEffectiveNoisePSD` to Chu's $\mathrm{TM}_1$ antennas in the near-field
regime ($Z_{\mathrm{TR}} = Z_{\mathrm{RT}} = Z_{\mathrm{RT}}^{\mathrm{Chu,NF}}$). -/
noncomputable def chuNearFieldNoisePSD
    (k_b T R R_in N_f β a_T a_R c R₁ R₂ d θ_β θ_γ f : ℝ) : ℝ :=
  let Z_T := chuImpedance a_T c R₁ f
  let Z_R := chuImpedance a_R c R₂ f
  let Z_RT := chuNearFieldMutualImpedance (wavenumber c f) c f Z_T.re Z_R.re d θ_β θ_γ
  sisoEffectiveNoisePSD k_b T R R_in N_f β Z_T Z_RT Z_RT Z_R

/-- Unfolding lemma for `chuNearFieldNoisePSD`. -/
theorem chuNearFieldNoisePSD_def (k_b T R R_in N_f β a_T a_R c R₁ R₂ d θ_β θ_γ f : ℝ) :
    chuNearFieldNoisePSD k_b T R R_in N_f β a_T a_R c R₁ R₂ d θ_β θ_γ f =
      let Z_T := chuImpedance a_T c R₁ f
      let Z_R := chuImpedance a_R c R₂ f
      let Z_RT := chuNearFieldMutualImpedance (wavenumber c f) c f Z_T.re Z_R.re d θ_β θ_γ
      sisoEffectiveNoisePSD k_b T R R_in N_f β Z_T Z_RT Z_RT Z_R := by rfl

/-- Specialization of `sisoChannelPower` to Chu's $\mathrm{TM}_1$ antennas in the unilateral
far-field regime ($Z_{\mathrm{TR}} = 0$, $Z_{\mathrm{RT}} = Z_{\mathrm{RT}}^{\mathrm{Chu,FF}}$). -/
noncomputable def chuFarFieldChannelPower
    (β R R_in a_T a_R c d G_T G_R R₁ R₂ f : ℝ) : ℝ :=
  let Z_T := chuImpedance a_T c R₁ f
  let Z_R := chuImpedance a_R c R₂ f
  let Z_RT := chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f
  sisoChannelPower β R R_in Z_T 0 Z_RT Z_R

/-- Unfolding lemma for `chuFarFieldChannelPower`. -/
theorem chuFarFieldChannelPower_def (β R R_in a_T a_R c d G_T G_R R₁ R₂ f : ℝ) :
    chuFarFieldChannelPower β R R_in a_T a_R c d G_T G_R R₁ R₂ f =
      let Z_T := chuImpedance a_T c R₁ f
      let Z_R := chuImpedance a_R c R₂ f
      let Z_RT := chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f
      sisoChannelPower β R R_in Z_T 0 Z_RT Z_R := by rfl

/-- Specialization of `sisoEffectiveNoisePSD` to Chu's $\mathrm{TM}_1$ antennas in the unilateral
far-field regime ($Z_{\mathrm{TR}} = 0$, $Z_{\mathrm{RT}} = Z_{\mathrm{RT}}^{\mathrm{Chu,FF}}$). -/
noncomputable def chuFarFieldNoisePSD
    (k_b T R R_in N_f β a_T a_R c d G_T G_R R₁ R₂ f : ℝ) : ℝ :=
  let Z_T := chuImpedance a_T c R₁ f
  let Z_R := chuImpedance a_R c R₂ f
  let Z_RT := chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f
  sisoEffectiveNoisePSD k_b T R R_in N_f β Z_T 0 Z_RT Z_R

/-- Unfolding lemma for `chuFarFieldNoisePSD`. -/
theorem chuFarFieldNoisePSD_def (k_b T R R_in N_f β a_T a_R c d G_T G_R R₁ R₂ f : ℝ) :
    chuFarFieldNoisePSD k_b T R R_in N_f β a_T a_R c d G_T G_R R₁ R₂ f =
      let Z_T := chuImpedance a_T c R₁ f
      let Z_R := chuImpedance a_R c R₂ f
      let Z_RT := chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f
      sisoEffectiveNoisePSD k_b T R R_in N_f β Z_T 0 Z_RT Z_R := by rfl

/-! ### Section V.B: Water-Filling Optimal Transmit Power Allocation -/

/-- Normalized channel-to-noise power ratio $\gamma(f) = |H(f)|^2 / N(f)$. -/
noncomputable def sisoChannelToNoiseRatio (H : ℝ → ℂ) (N : ℝ → ℝ) (f : ℝ) : ℝ :=
  ‖H f‖ ^ 2 / N f

/-- Unfolding lemma for `sisoChannelToNoiseRatio`. -/
theorem sisoChannelToNoiseRatio_def (H : ℝ → ℂ) (N : ℝ → ℝ) (f : ℝ) :
    sisoChannelToNoiseRatio H N f = ‖H f‖ ^ 2 / N f := by rfl

/-- The spectral signal-to-noise ratio equals $P_{\mathrm{t}}(f) \gamma(f)$. -/
theorem sisoSpectralSNR_eq_mul_sisoChannelToNoiseRatio
    (P_t : ℝ → ℝ) (H : ℝ → ℂ) (N : ℝ → ℝ) (f : ℝ) :
    sisoSpectralSNR P_t H N f = P_t f * sisoChannelToNoiseRatio H N f := by
  rw [sisoSpectralSNR_def, sisoChannelToNoiseRatio_def, mul_div_assoc]

/-- Standard frequency-domain water-filling transmit power spectral density
$$P_{\mathrm{t}}^{\star}(f) = \max\!\left(0, \frac{1}{\gamma_0} - \frac{1}{\gamma(f)}\right)$$
with cutoff threshold $\gamma_0$. -/
noncomputable def waterFillingPSD (γ : ℝ → ℝ) (γ₀ : ℝ) (f : ℝ) : ℝ :=
  max 0 (1 / γ₀ - 1 / γ f)

/-- Unfolding lemma for `waterFillingPSD`. -/
theorem waterFillingPSD_def (γ : ℝ → ℝ) (γ₀ : ℝ) (f : ℝ) :
    waterFillingPSD γ γ₀ f = max 0 (1 / γ₀ - 1 / γ f) := by rfl

/-- Literal printed water-filling transmit power spectral density carrying an extra multiplicative
factor $P_{\max}$:
$$P_{\mathrm{t}}^{\mathrm{lit}}(f) = P_{\max} \max\!\left(0, \frac{1}{\gamma_0} -
\frac{1}{\gamma(f)}\right).$$ -/
noncomputable def waterFillingPSDLiteral (P_max : ℝ) (γ : ℝ → ℝ) (γ₀ : ℝ) (f : ℝ) : ℝ :=
  P_max * max 0 (1 / γ₀ - 1 / γ f)

/-- Unfolding lemma for `waterFillingPSDLiteral`. -/
theorem waterFillingPSDLiteral_def (P_max : ℝ) (γ : ℝ → ℝ) (γ₀ : ℝ) (f : ℝ) :
    waterFillingPSDLiteral P_max γ γ₀ f = P_max * max 0 (1 / γ₀ - 1 / γ f) := by rfl

/-- `waterFillingPSDLiteral` equals $P_{\max}$ times `waterFillingPSD`. -/
theorem waterFillingPSDLiteral_eq_mul_waterFillingPSD
    (P_max : ℝ) (γ : ℝ → ℝ) (γ₀ : ℝ) (f : ℝ) :
    waterFillingPSDLiteral P_max γ γ₀ f = P_max * waterFillingPSD γ γ₀ f := by rfl

/-- When $P_{\max} = 1$, `waterFillingPSDLiteral` coincides with `waterFillingPSD`. -/
@[simp, grind =]
theorem waterFillingPSDLiteral_one (γ : ℝ → ℝ) (γ₀ : ℝ) (f : ℝ) :
    waterFillingPSDLiteral 1 γ γ₀ f = waterFillingPSD γ γ₀ f := by
  unfold waterFillingPSDLiteral waterFillingPSD; exact one_mul _

/-- `waterFillingPSD` is non-negative at every frequency. -/
theorem waterFillingPSD_nonneg (γ : ℝ → ℝ) (γ₀ : ℝ) (f : ℝ) :
    0 ≤ waterFillingPSD γ γ₀ f := by
  unfold waterFillingPSD; exact le_max_left 0 _

/-- `waterFillingPSD` is bounded above by $1 / \gamma_0$ whenever $\gamma_0 > 0$ and
$\gamma(f) > 0$. -/
theorem waterFillingPSD_le_inv {γ : ℝ → ℝ} {γ₀ f : ℝ} (hγ₀ : 0 < γ₀) (hγ : 0 < γ f) :
    waterFillingPSD γ γ₀ f ≤ 1 / γ₀ := by
  unfold waterFillingPSD
  refine max_le (one_div_nonneg.mpr hγ₀.le) ?_
  have : 0 ≤ 1 / γ f := one_div_nonneg.mpr hγ.le
  linarith

/-- On the active frequency set where $\gamma_0 \le \gamma(f)$ (with $\gamma_0 > 0$),
`waterFillingPSD` equals $1 / \gamma_0 - 1 / \gamma(f)$. -/
theorem waterFillingPSD_eq_sub_of_le {γ : ℝ → ℝ} {γ₀ f : ℝ}
    (hγ₀ : 0 < γ₀) (hle : γ₀ ≤ γ f) :
    waterFillingPSD γ γ₀ f = 1 / γ₀ - 1 / γ f := by
  unfold waterFillingPSD
  exact max_eq_right (by linarith [one_div_le_one_div_of_le hγ₀ hle])

/-- On the inactive frequency set where $0 < \gamma(f) \le \gamma_0$, `waterFillingPSD` vanishes. -/
theorem waterFillingPSD_eq_zero_of_le {γ : ℝ → ℝ} {γ₀ f : ℝ}
    (hγ : 0 < γ f) (hle : γ f ≤ γ₀) :
    waterFillingPSD γ γ₀ f = 0 := by
  unfold waterFillingPSD
  exact max_eq_left (by linarith [one_div_le_one_div_of_le hγ hle])

/-- Water-filling achievable rate
$$C_{\mathrm{PA}} = \int_0^\infty \max\!\left(0, \log_2\!\left(\frac{\gamma(f)}{\gamma_0}\right)
\right) \mathrm{d}f$$
over positive frequencies $(0, \infty)$. -/
noncomputable def waterFillingAchievableRate (γ : ℝ → ℝ) (γ₀ : ℝ) : ℝ :=
  ∫ f in Set.Ioi (0 : ℝ), max 0 (Real.logb 2 (γ f / γ₀))

/-- Unfolding lemma for `waterFillingAchievableRate`. -/
theorem waterFillingAchievableRate_def (γ : ℝ → ℝ) (γ₀ : ℝ) :
    waterFillingAchievableRate γ γ₀ =
      ∫ f in Set.Ioi (0 : ℝ), max 0 (Real.logb 2 (γ f / γ₀)) := by rfl

/-- Band-limited water-filling achievable rate over the passband
$[f_{\mathrm{c}} - W / 2, f_{\mathrm{c}} + W / 2]$. -/
noncomputable def waterFillingBandAchievableRate (f_c W : ℝ) (γ : ℝ → ℝ) (γ₀ : ℝ) : ℝ :=
  ∫ f in passband f_c W, max 0 (Real.logb 2 (γ f / γ₀))

/-- Unfolding lemma for `waterFillingBandAchievableRate`. -/
theorem waterFillingBandAchievableRate_def (f_c W : ℝ) (γ : ℝ → ℝ) (γ₀ : ℝ) :
    waterFillingBandAchievableRate f_c W γ γ₀ =
      ∫ f in passband f_c W, max 0 (Real.logb 2 (γ f / γ₀)) := by rfl

/-- Pointwise water-filling rate integrand identity: for $\gamma_0 > 0$ and $\gamma(f) > 0$,
$$\log_2(1 + P_{\mathrm{t}}^{\star}(f) \gamma(f)) =
\max\!\left(0, \log_2\!\left(\frac{\gamma(f)}{\gamma_0}\right)\right).$$ -/
theorem logb_one_add_waterFillingPSD_mul {γ : ℝ → ℝ} {γ₀ f : ℝ}
    (hγ₀ : 0 < γ₀) (hγ : 0 < γ f) :
    Real.logb 2 (1 + waterFillingPSD γ γ₀ f * γ f) =
      max 0 (Real.logb 2 (γ f / γ₀)) := by
  by_cases hle : γ₀ ≤ γ f
  · rw [waterFillingPSD_eq_sub_of_le hγ₀ hle]
    have hsimp : 1 + (1 / γ₀ - 1 / γ f) * γ f = γ f / γ₀ := by
      field_simp [hγ₀.ne', hγ.ne']; ring
    rw [hsimp]
    have hlog : 0 ≤ Real.logb 2 (γ f / γ₀) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ((one_le_div hγ₀).mpr hle)
    exact (max_eq_right hlog).symm
  · push Not at hle
    rw [waterFillingPSD_eq_zero_of_le hγ hle.le, zero_mul, add_zero, Real.logb_one]
    have hlog : Real.logb 2 (γ f / γ₀) ≤ 0 := by
      rw [Real.logb]
      exact div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (div_pos hγ hγ₀).le ((div_le_one hγ₀).mpr hle.le))
        (Real.log_nonneg (by norm_num))
    exact (max_eq_left hlog).symm

/-- Substituting `waterFillingPSD` into `sisoAchievableRate` yields `waterFillingAchievableRate`
whenever $\gamma_0 > 0$ and $\gamma(f) = |H(f)|^2 / N(f) > 0$ on $(0, \infty)$. -/
theorem sisoAchievableRate_waterFillingPSD {H : ℝ → ℂ} {N : ℝ → ℝ} {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀)
    (hγ : ∀ f ∈ Set.Ioi (0 : ℝ), 0 < sisoChannelToNoiseRatio H N f) :
    sisoAchievableRate (waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀) H N =
      waterFillingAchievableRate (sisoChannelToNoiseRatio H N) γ₀ := by
  rw [sisoAchievableRate_def, waterFillingAchievableRate_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun f hf ↦ ?_
  rw [sisoSpectralSNR_eq_mul_sisoChannelToNoiseRatio,
    logb_one_add_waterFillingPSD_mul hγ₀ (hγ f hf)]

/-- Substituting `waterFillingPSD` into `sisoBandAchievableRate` yields
`waterFillingBandAchievableRate` whenever $\gamma_0 > 0$ and $\gamma(f) = |H(f)|^2 / N(f) > 0$ on
`passband f_c W`. -/
theorem sisoBandAchievableRate_waterFillingPSD {f_c W : ℝ} {H : ℝ → ℂ} {N : ℝ → ℝ} {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀)
    (hγ : ∀ f ∈ passband f_c W, 0 < sisoChannelToNoiseRatio H N f) :
    sisoBandAchievableRate f_c W (waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀) H N =
      waterFillingBandAchievableRate f_c W (sisoChannelToNoiseRatio H N) γ₀ := by
  rw [sisoBandAchievableRate_def, waterFillingBandAchievableRate_def, passband_def]
  refine setIntegral_congr_fun measurableSet_Icc fun f hf ↦ ?_
  rw [← passband_def] at hf
  rw [sisoSpectralSNR_eq_mul_sisoChannelToNoiseRatio,
    logb_one_add_waterFillingPSD_mul hγ₀ (hγ f hf)]

/-- Counterexample when $P_{\max} = 2 \neq 1$, $\gamma(f) = 2$, and
$\gamma_0 = 1$, substituting the literal printed expression `waterFillingPSDLiteral` into the rate
integrand $\log_2(1 + P_{\mathrm{t}}(f)\gamma(f))$ gives $\log_2(3) \neq 1 =
\max(0, \log_2(\gamma(f)/\gamma_0))$. -/
theorem waterFillingPSDLiteral_rate_integrand_ne_of_P_max_ne_one (f : ℝ) :
    Real.logb 2 (1 + waterFillingPSDLiteral 2 (fun _ ↦ 2) 1 f * 2) ≠
      max 0 (Real.logb 2 ((fun _ ↦ (2 : ℝ)) f / 1)) := by
  unfold waterFillingPSDLiteral
  have hmax1 : max (0 : ℝ) (1 / 1 - 1 / 2) = 1 / 2 := by norm_num
  have h1 : 1 + 2 * max (0 : ℝ) (1 / 1 - 1 / 2) * 2 = 3 := by rw [hmax1]; norm_num
  have hlog2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  have h2 : max (0 : ℝ) (Real.logb 2 ((2 : ℝ) / 1)) = 1 := by rw [div_one, hlog2]; norm_num
  dsimp only
  rw [h1, h2]
  intro h
  have hlog : Real.logb 2 3 = Real.logb 2 2 := by rw [h, hlog2]
  have hinj := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn
    (by norm_num : (3 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) hlog
  norm_num at hinj

/-- On any measurable frequency domain $S$ where $\gamma(f) \ge \gamma_0 > 0$ everywhere on $S$,
the integral of `waterFillingPSD` equals the untruncated integral
$\int_{f \in S} (1 / \gamma_0 - 1 / \gamma(f))\,\mathrm{d}f$.
-/
theorem setIntegral_waterFillingPSD_eq_of_ge {S : Set ℝ} (hS : MeasurableSet S)
    {γ : ℝ → ℝ} {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hge : ∀ f ∈ S, γ₀ ≤ γ f) :
    ∫ f in S, waterFillingPSD γ γ₀ f = ∫ f in S, (1 / γ₀ - 1 / γ f) := by
  exact setIntegral_congr_fun hS fun f hf ↦ waterFillingPSD_eq_sub_of_le hγ₀ (hge f hf)

/-- Counterexample on $S = [0, 1]$ with constant channel-to-noise ratio
$\gamma(f) = 1 / 2 < \gamma_0 = 1$, the integral of `waterFillingPSD` is $0$ whereas the
untruncated integral $\int_0^1 (1/\gamma_0 - 1/\gamma(f))\,\mathrm{d}f$ is $-1 \neq 0$. -/
theorem setIntegral_waterFillingPSD_ne_untruncated :
    (∫ f in Set.Icc (0 : ℝ) 1, waterFillingPSD (fun _ ↦ (1 / 2 : ℝ)) 1 f) = 0 ∧
    (∫ _f in Set.Icc (0 : ℝ) 1, ((1 : ℝ) / 1 - 1 / (1 / 2 : ℝ))) = -1 ∧
    (∫ f in Set.Icc (0 : ℝ) 1, waterFillingPSD (fun _ ↦ (1 / 2 : ℝ)) 1 f) ≠
      (∫ _f in Set.Icc (0 : ℝ) 1, ((1 : ℝ) / 1 - 1 / (1 / 2 : ℝ))) := by
  have hwf :
      (∫ f in Set.Icc (0 : ℝ) 1, waterFillingPSD (fun _ ↦ (1 / 2 : ℝ)) 1 f) = 0 := by
    have hzero : (fun f : ℝ ↦ waterFillingPSD (fun _ ↦ (1 / 2 : ℝ)) 1 f) = fun _ ↦ 0 := by
      ext f; unfold waterFillingPSD; norm_num
    rw [hzero, integral_zero]
  have huntrunc :
      (∫ _f in Set.Icc (0 : ℝ) 1, ((1 : ℝ) / 1 - 1 / (1 / 2 : ℝ))) = -1 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]; norm_num
  refine ⟨hwf, huntrunc, ?_⟩
  rw [hwf, huntrunc]; norm_num

/-- Pointwise Karush--Kuhn--Tucker (KKT) concavity bound for water-filling: for any threshold
$\gamma_0 > 0$, any positive channel-to-noise ratio $\gamma(f) > 0$, and any non-negative transmit
power $P_{\mathrm{t}}(f) \ge 0$,
$$\log_2(1 + P_{\mathrm{t}}(f) \gamma(f)) \le
\max\!\left(0, \log_2\!\left(\frac{\gamma(f)}{\gamma_0}\right)\right) +
\frac{\gamma_0}{\ln 2} \left(P_{\mathrm{t}}(f) - P_{\mathrm{t}}^{\star}(f)\right).$$ -/
theorem logb_one_add_le_waterFilling_add_lagrangian
    {γ : ℝ → ℝ} {γ₀ f p : ℝ} (hγ₀ : 0 < γ₀) (hγ : 0 < γ f) (hp : 0 ≤ p) :
    Real.logb 2 (1 + p * γ f) ≤
      max 0 (Real.logb 2 (γ f / γ₀)) +
        (γ₀ / Real.log 2) * (p - waterFillingPSD γ γ₀ f) := by
  rw [← logb_one_add_waterFillingPSD_mul hγ₀ hγ]
  set p_star := waterFillingPSD γ γ₀ f
  have hp_star_nonneg : 0 ≤ p_star := waterFillingPSD_nonneg γ γ₀ f
  have h1p : 0 < 1 + p * γ f := by positivity
  have h1p_star : 0 < 1 + p_star * γ f := by positivity
  have hlog_ineq :
      Real.log (1 + p * γ f) - Real.log (1 + p_star * γ f) ≤
        (p - p_star) * γ f / (1 + p_star * γ f) := by
    rw [← Real.log_div h1p.ne' h1p_star.ne']
    have hbound := Real.log_le_sub_one_of_pos (div_pos h1p h1p_star)
    have halg : (1 + p * γ f) / (1 + p_star * γ f) - 1 =
        (p - p_star) * γ f / (1 + p_star * γ f) := by field_simp [h1p_star.ne']; ring
    linarith
  have hkkt : (p - p_star) * γ f / (1 + p_star * γ f) ≤ γ₀ * (p - p_star) := by
    by_cases hle : γ₀ ≤ γ f
    · have hp_eq : p_star = 1 / γ₀ - 1 / γ f := waterFillingPSD_eq_sub_of_le hγ₀ hle
      have hdenom : 1 + p_star * γ f = γ f / γ₀ := by
        rw [hp_eq]; field_simp [hγ₀.ne', hγ.ne']; ring
      rw [hdenom]
      have hId : (p - p_star) * γ f / (γ f / γ₀) = γ₀ * (p - p_star) := by
        field_simp [hγ₀.ne', hγ.ne']
      linarith
    · push Not at hle
      have hp_eq : p_star = 0 := waterFillingPSD_eq_zero_of_le hγ hle.le
      rw [hp_eq]
      simp only [sub_zero, zero_mul, add_zero, div_one]
      nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb]
  calc Real.log (1 + p * γ f) / Real.log 2
      ≤ (Real.log (1 + p_star * γ f) + γ₀ * (p - p_star)) / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith) hlog2.le
    _ = Real.log (1 + p_star * γ f) / Real.log 2 + (γ₀ / Real.log 2) * (p - p_star) := by ring

/-- **Global Lagrangian water-filling optimality theorem**: over any measurable frequency band $S$,
for any threshold $\gamma_0 > 0$, any positive channel-to-noise profile $\gamma(f) > 0$ on $S$, and
any non-negative transmit power spectral density $P_{\mathrm{t}}(f) \ge 0$ on $S$ whose total power
on $S$ does not exceed that of `waterFillingPSD γ γ₀`, the achievable rate of $P_{\mathrm{t}}$ on
$S$ is bounded above by the water-filling achievable rate on $S$. -/
theorem waterFilling_rate_le_of_power_le
    {S : Set ℝ} (hS : MeasurableSet S) {γ P_t : ℝ → ℝ} {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ : ∀ f ∈ S, 0 < γ f) (hP_nonneg : ∀ f ∈ S, 0 ≤ P_t f)
    (hInt_rate : IntegrableOn (fun f ↦ Real.logb 2 (1 + P_t f * γ f)) S)
    (hInt_wf_rate : IntegrableOn (fun f ↦ max 0 (Real.logb 2 (γ f / γ₀))) S)
    (hInt_P : IntegrableOn P_t S)
    (hInt_wf_P : IntegrableOn (waterFillingPSD γ γ₀) S)
    (hPower : (∫ f in S, P_t f) ≤ ∫ f in S, waterFillingPSD γ γ₀ f) :
    (∫ f in S, Real.logb 2 (1 + P_t f * γ f)) ≤
      ∫ f in S, max 0 (Real.logb 2 (γ f / γ₀)) := by
  have hInt_lag :
      IntegrableOn (fun f ↦ (γ₀ / Real.log 2) * (P_t f - waterFillingPSD γ γ₀ f)) S :=
    (hInt_P.sub hInt_wf_P).const_mul (γ₀ / Real.log 2)
  have hmono :
      (∫ f in S, Real.logb 2 (1 + P_t f * γ f)) ≤
        ∫ f in S,
          (max 0 (Real.logb 2 (γ f / γ₀)) +
            (γ₀ / Real.log 2) * (P_t f - waterFillingPSD γ γ₀ f)) :=
    setIntegral_mono_on hInt_rate (hInt_wf_rate.add hInt_lag) hS fun f hf ↦
      logb_one_add_le_waterFilling_add_lagrangian hγ₀ (hγ f hf) (hP_nonneg f hf)
  rw [integral_add hInt_wf_rate hInt_lag, integral_const_mul,
    integral_sub hInt_P hInt_wf_P] at hmono
  have hcoeff : 0 ≤ γ₀ / Real.log 2 := div_nonneg hγ₀.le (Real.log_pos (by norm_num)).le
  have hterm_nonpos :
      (γ₀ / Real.log 2) * ((∫ f in S, P_t f) - (∫ f in S, waterFillingPSD γ γ₀ f)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff (sub_nonpos.mpr hPower)
  linarith

/-- Existence of the water-filling cutoff threshold $\gamma_0 > 0$ solving the total passband
power budget equality $\int_{f_{\mathrm{c}} - W/2}^{f_{\mathrm{c}} + W/2}
P_{\mathrm{t}}^{\star}(f)\,\mathrm{d}f = P_{\max}$ for any positive bandwidth $W > 0$, positive
power budget $P_{\max} > 0$, and continuous strictly positive channel-to-noise profile $\gamma$ on
`passband f_c W`. -/
theorem exists_waterFilling_threshold {f_c W P_max : ℝ} {γ : ℝ → ℝ}
    (hW : 0 < W) (hPmax : 0 < P_max) (hγ_cont : ContinuousOn γ (passband f_c W))
    (hγ_pos : ∀ f ∈ passband f_c W, 0 < γ f) :
    ∃ γ₀ > 0, (∫ f in passband f_c W, waterFillingPSD γ γ₀ f) = P_max := by
  have hMeas : MeasurableSet (passband f_c W) := by rw [passband_def]; exact measurableSet_Icc
  have hPass_eq : passband f_c W = Set.Icc (f_c - W / 2) (f_c + W / 2) := passband_def f_c W
  have hComp : IsCompact (passband f_c W) := by rw [hPass_eq]; exact isCompact_Icc
  have hNe : (passband f_c W).Nonempty := by
    rw [hPass_eq]; exact Set.nonempty_Icc.mpr (by linarith)
  have hInv_cont : ContinuousOn (fun f ↦ 1 / γ f) (passband f_c W) :=
    continuousOn_const.div hγ_cont fun f hf ↦ (hγ_pos f hf).ne'
  obtain ⟨f_M, hfM_mem, hfM_max⟩ := hComp.exists_isMaxOn hNe hInv_cont
  set M : ℝ := 1 / γ f_M
  have hM_nonneg : 0 ≤ M := one_div_nonneg.mpr (hγ_pos f_M hfM_mem).le
  set ν_hi : ℝ := M + P_max / W
  have hν_hi_pos : 0 < ν_hi := add_pos_of_nonneg_of_pos hM_nonneg (div_pos hPmax hW)
  let g : ℝ → ℝ := fun ν ↦ ∫ f in passband f_c W, max 0 (ν - 1 / γ f)
  have hInt_nu : ∀ ν : ℝ, IntegrableOn (fun f ↦ max 0 (ν - 1 / γ f)) (passband f_c W) := by
    intro ν
    have hcont : ContinuousOn (fun f ↦ max 0 (ν - 1 / γ f)) (passband f_c W) :=
      continuousOn_const.sup (continuousOn_const.sub hInv_cont)
    rw [hPass_eq] at hcont ⊢
    exact hcont.integrableOn_Icc
  have hg_lip : ∀ ν₁ ν₂ : ℝ, |g ν₁ - g ν₂| ≤ W * |ν₁ - ν₂| := by
    intro ν₁ ν₂
    dsimp [g]
    rw [← integral_sub (hInt_nu ν₁) (hInt_nu ν₂)]
    have hbd :
        ∀ f ∈ passband f_c W,
          ‖max (0 : ℝ) (ν₁ - 1 / γ f) - max (0 : ℝ) (ν₂ - 1 / γ f)‖ ≤ |ν₁ - ν₂| := by
      intro f _
      rw [Real.norm_eq_abs, abs_le]
      have h12 : max (0 : ℝ) (ν₁ - 1 / γ f) - max (0 : ℝ) (ν₂ - 1 / γ f) ≤ |ν₁ - ν₂| := by
        have hstep : max (0 : ℝ) (ν₁ - 1 / γ f) ≤ |ν₁ - ν₂| + max (0 : ℝ) (ν₂ - 1 / γ f) := by
          refine max_le (by linarith [abs_nonneg (ν₁ - ν₂), le_max_left (0 : ℝ) (ν₂ - 1 / γ f)])
            ?_
          linarith [le_abs_self (ν₁ - ν₂), le_max_right (0 : ℝ) (ν₂ - 1 / γ f)]
        linarith
      have h21 : max (0 : ℝ) (ν₂ - 1 / γ f) - max (0 : ℝ) (ν₁ - 1 / γ f) ≤ |ν₁ - ν₂| := by
        have hstep : max (0 : ℝ) (ν₂ - 1 / γ f) ≤ |ν₁ - ν₂| + max (0 : ℝ) (ν₁ - 1 / γ f) := by
          refine max_le (by linarith [abs_nonneg (ν₁ - ν₂), le_max_left (0 : ℝ) (ν₁ - 1 / γ f)])
            ?_
          linarith [neg_abs_le (ν₁ - ν₂), le_max_right (0 : ℝ) (ν₁ - 1 / γ f)]
        linarith
      exact ⟨by linarith, h12⟩
    have hnorm :
        |∫ f in passband f_c W, (max (0 : ℝ) (ν₁ - 1 / γ f) - max (0 : ℝ) (ν₂ - 1 / γ f))| ≤
          W * |ν₁ - ν₂| := by
      have hInt_c : IntegrableOn (fun _ : ℝ ↦ |ν₁ - ν₂|) (passband f_c W) := by
        rw [hPass_eq]; exact integrableOn_const (by simp)
      have hle_pos :
          (∫ f in passband f_c W, (max (0 : ℝ) (ν₁ - 1 / γ f) - max (0 : ℝ) (ν₂ - 1 / γ f))) ≤
            ∫ _f in passband f_c W, |ν₁ - ν₂| := by
        refine setIntegral_mono_on ((hInt_nu ν₁).sub (hInt_nu ν₂)) hInt_c hMeas fun f hf ↦ ?_
        have := hbd f hf
        rw [Real.norm_eq_abs, abs_le] at this
        exact this.2
      have hle_neg :
          -(∫ _f in passband f_c W, |ν₁ - ν₂|) ≤
            ∫ f in passband f_c W, (max (0 : ℝ) (ν₁ - 1 / γ f) - max (0 : ℝ) (ν₂ - 1 / γ f)) := by
        have h1 :
            (∫ _f in passband f_c W, -|ν₁ - ν₂|) ≤
              ∫ f in passband f_c W, (max (0 : ℝ) (ν₁ - 1 / γ f) - max (0 : ℝ) (ν₂ - 1 / γ f)) := by
          refine setIntegral_mono_on hInt_c.neg ((hInt_nu ν₁).sub (hInt_nu ν₂)) hMeas fun f hf ↦ ?_
          have := hbd f hf
          rw [Real.norm_eq_abs, abs_le] at this
          exact this.1
        rwa [integral_neg] at h1
      have hconst_eval : (∫ _f in passband f_c W, |ν₁ - ν₂|) = W * |ν₁ - ν₂| := by
        rw [hPass_eq, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
        have hsub : f_c + W / 2 - (f_c - W / 2) = W := by ring
        rw [hsub, ENNReal.toReal_ofReal hW.le]
      rw [hconst_eval] at hle_pos hle_neg
      exact abs_le.mpr ⟨hle_neg, hle_pos⟩
    exact hnorm
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro ν ε hε
    refine ⟨ε / (W + 1), by positivity, fun ν' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlip := hg_lip ν' ν
    calc |g ν' - g ν|
        ≤ W * |ν' - ν| := hlip
      _ ≤ (W + 1) * |ν' - ν| := by nlinarith [abs_nonneg (ν' - ν)]
      _ < (W + 1) * (ε / (W + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hg_zero : g 0 = 0 := by
    dsimp [g]
    have hcongr :
        (∫ f in passband f_c W, max 0 (0 - 1 / γ f)) =
          ∫ _f in passband f_c W, (0 : ℝ) := by
      refine setIntegral_congr_fun hMeas fun f hf ↦ ?_
      have hinv_pos : 0 < 1 / γ f := one_div_pos.mpr (hγ_pos f hf)
      exact max_eq_left (by linarith)
    rw [hcongr, integral_zero]
  have hg_hi : P_max ≤ g ν_hi := by
    dsimp [g]
    have hInt_const : IntegrableOn (fun _ : ℝ ↦ P_max / W) (passband f_c W) := by
      rw [hPass_eq]; exact integrableOn_const (by simp)
    have hmono :
        (∫ _f in passband f_c W, P_max / W) ≤
          ∫ f in passband f_c W, max 0 (ν_hi - 1 / γ f) := by
      refine setIntegral_mono_on hInt_const (hInt_nu ν_hi) hMeas fun f hf ↦ ?_
      have hle_M : 1 / γ f ≤ M := hfM_max hf
      have hdiff : P_max / W ≤ ν_hi - 1 / γ f := by dsimp [ν_hi]; linarith
      exact le_trans hdiff (le_max_right 0 _)
    have hconst_eval : (∫ _f in passband f_c W, P_max / W) = P_max := by
      rw [hPass_eq, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
      have hsub : f_c + W / 2 - (f_c - W / 2) = W := by ring
      rw [hsub, ENNReal.toReal_ofReal hW.le, mul_div_cancel₀ _ hW.ne']
    linarith
  have hivt := intermediate_value_Icc hν_hi_pos.le hg_cont.continuousOn
  have hmem : P_max ∈ Set.Icc (g 0) (g ν_hi) := by rw [hg_zero]; exact ⟨hPmax.le, hg_hi⟩
  obtain ⟨ν, hν_mem, hν_eq⟩ := hivt hmem
  have hν_pos : 0 < ν := by
    by_contra hle
    push Not at hle
    have hν0 : ν = 0 := le_antisymm hle hν_mem.1
    rw [hν0, hg_zero] at hν_eq
    linarith
  refine ⟨1 / ν, one_div_pos.mpr hν_pos, ?_⟩
  have heq_fn :
      (fun f ↦ waterFillingPSD γ (1 / ν) f) = fun f ↦ max 0 (ν - 1 / γ f) := by
    ext f; rw [waterFillingPSD_def, one_div_one_div]
  rw [heq_fn]
  exact hν_eq

/-- Existence and constrained-maximum attainment for the passband power allocation problem
(Eq. (27)) with water-filling threshold equality (Eq. (30)): for $W > 0$, $P_{\max} > 0$, and
continuous positive channel-to-noise ratio $\gamma = |H|^2 / N$ on `passband f_c W`, there
exists $\gamma_0 > 0$ such that `waterFillingPSD γ γ₀` satisfies the exact passband power budget
$\int_{\mathrm{passband}} P_{\mathrm{t}}^{\star} = P_{\max}$, achieves the closed-form rate
`waterFillingBandAchievableRate`, and maximizes `sisoBandAchievableRate f_c W P_t H N` over all
feasible non-negative integrable allocations `P_t` satisfying $\int_{\mathrm{passband}} P_t \le
P_{\max}$. -/
theorem exists_waterFilling_optimal_allocation {f_c W P_max : ℝ} {H : ℝ → ℂ} {N : ℝ → ℝ}
    (hW : 0 < W) (hPmax : 0 < P_max)
    (hγ_cont : ContinuousOn (sisoChannelToNoiseRatio H N) (passband f_c W))
    (hγ_pos : ∀ f ∈ passband f_c W, 0 < sisoChannelToNoiseRatio H N f) :
    ∃ γ₀ > 0,
      (∫ f in passband f_c W, waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀ f) = P_max ∧
      sisoBandAchievableRate f_c W (waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀) H N =
        waterFillingBandAchievableRate f_c W (sisoChannelToNoiseRatio H N) γ₀ ∧
      ∀ (P_t : ℝ → ℝ),
        (∀ f ∈ passband f_c W, 0 ≤ P_t f) →
        IntegrableOn (fun f ↦ Real.logb 2 (1 + sisoSpectralSNR P_t H N f)) (passband f_c W) →
        IntegrableOn P_t (passband f_c W) →
        (∫ f in passband f_c W, P_t f) ≤ P_max →
        sisoBandAchievableRate f_c W P_t H N ≤
          sisoBandAchievableRate f_c W (waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀) H N := by
  obtain ⟨γ₀, hγ₀, hBudget⟩ := exists_waterFilling_threshold hW hPmax hγ_cont hγ_pos
  have hMeas : MeasurableSet (passband f_c W) := by rw [passband_def]; exact measurableSet_Icc
  have hPass_eq : passband f_c W = Set.Icc (f_c - W / 2) (f_c + W / 2) := passband_def f_c W
  have hInt_wf_rate :
      IntegrableOn (fun f ↦ max 0 (Real.logb 2 (sisoChannelToNoiseRatio H N f / γ₀)))
        (passband f_c W) := by
    have hcont :
        ContinuousOn (fun f ↦ max 0 (Real.logb 2 (sisoChannelToNoiseRatio H N f / γ₀)))
          (passband f_c W) :=
      continuousOn_const.sup
        ((hγ_cont.div_const γ₀).logb fun f hf ↦ (div_pos (hγ_pos f hf) hγ₀).ne')
    rw [hPass_eq] at hcont ⊢
    exact hcont.integrableOn_Icc
  have hInt_wf_P :
      IntegrableOn (waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀) (passband f_c W) := by
    have hInv_cont : ContinuousOn (fun f ↦ 1 / sisoChannelToNoiseRatio H N f) (passband f_c W) :=
      continuousOn_const.div hγ_cont fun f hf ↦ (hγ_pos f hf).ne'
    have hcont :
        ContinuousOn (waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀) (passband f_c W) :=
      continuousOn_const.sup (continuousOn_const.sub hInv_cont)
    rw [hPass_eq] at hcont ⊢
    exact hcont.integrableOn_Icc
  refine ⟨γ₀, hγ₀, hBudget, sisoBandAchievableRate_waterFillingPSD hγ₀ hγ_pos, ?_⟩
  intro P_t hP_nonneg hInt_P_rate hInt_P hP_budget
  rw [sisoBandAchievableRate_waterFillingPSD hγ₀ hγ_pos,
    sisoBandAchievableRate_def, waterFillingBandAchievableRate_def]
  have hcongr :
      (∫ f in passband f_c W, Real.logb 2 (1 + sisoSpectralSNR P_t H N f)) =
        ∫ f in passband f_c W, Real.logb 2 (1 + P_t f * sisoChannelToNoiseRatio H N f) := by
    refine setIntegral_congr_fun hMeas fun f _ ↦ ?_
    rw [sisoSpectralSNR_eq_mul_sisoChannelToNoiseRatio]
  have hInt_P_rate' :
      IntegrableOn (fun f ↦ Real.logb 2 (1 + P_t f * sisoChannelToNoiseRatio H N f))
        (passband f_c W) := by
    refine hInt_P_rate.congr_fun (fun f _ ↦ ?_) hMeas
    dsimp only
    rw [sisoSpectralSNR_eq_mul_sisoChannelToNoiseRatio]
  rw [hcongr]
  refine waterFilling_rate_le_of_power_le hMeas hγ₀ hγ_pos hP_nonneg hInt_P_rate' hInt_wf_rate
    hInt_P hInt_wf_P ?_
  linarith

/-- Uniform passband transmit power spectral density $P_{\mathrm{t}}(f) = P_{\max} / W$ across a
passband of bandwidth $W$. -/
noncomputable def uniformPassbandPSD (P_max W : ℝ) : ℝ := P_max / W

/-- Unfolding lemma for `uniformPassbandPSD`. -/
theorem uniformPassbandPSD_def (P_max W : ℝ) : uniformPassbandPSD P_max W = P_max / W := by rfl

/-- Integrating the uniform passband PSD $P_{\max} / W$ over `passband f_c W` (for $W > 0$) yields
total transmit power $P_{\max}$. -/
theorem setIntegral_uniformPassbandPSD {f_c W : ℝ} (hW : 0 < W) (P_max : ℝ) :
    (∫ _f in passband f_c W, uniformPassbandPSD P_max W) = P_max := by
  rw [passband_def, uniformPassbandPSD_def, setIntegral_const, smul_eq_mul, Measure.real_def,
    Real.volume_Icc]
  have hsub : f_c + W / 2 - (f_c - W / 2) = W := by ring
  rw [hsub, ENNReal.toReal_ofReal hW.le, mul_div_cancel₀ _ hW.ne']

/-- Optimal water-filling power allocation with exact passband power budget $P_{\max}$ achieves a
band-limited rate at least as large as uniform power allocation $P_{\mathrm{t}}(f) = P_{\max} / W$.
-/
theorem sisoBandAchievableRate_uniform_le_waterFilling
    {f_c W P_max γ₀ : ℝ} {H : ℝ → ℂ} {N : ℝ → ℝ}
    (hW : 0 < W) (hPmax : 0 ≤ P_max) (hγ₀ : 0 < γ₀)
    (hγ : ∀ f ∈ passband f_c W, 0 < sisoChannelToNoiseRatio H N f)
    (hInt_unif :
      IntegrableOn
        (fun f ↦ Real.logb 2 (1 + uniformPassbandPSD P_max W * sisoChannelToNoiseRatio H N f))
        (passband f_c W))
    (hInt_wf_rate :
      IntegrableOn (fun f ↦ max 0 (Real.logb 2 (sisoChannelToNoiseRatio H N f / γ₀)))
        (passband f_c W))
    (hInt_wf_P :
      IntegrableOn (waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀) (passband f_c W))
    (hPower :
      (∫ f in passband f_c W, waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀ f) = P_max) :
    sisoBandAchievableRate f_c W (fun _ ↦ uniformPassbandPSD P_max W) H N ≤
      waterFillingBandAchievableRate f_c W (sisoChannelToNoiseRatio H N) γ₀ := by
  rw [sisoBandAchievableRate_def, waterFillingBandAchievableRate_def]
  have hcongr :
      (∫ f in passband f_c W,
        Real.logb 2 (1 + sisoSpectralSNR (fun _ ↦ uniformPassbandPSD P_max W) H N f)) =
      (∫ f in passband f_c W,
        Real.logb 2 (1 + uniformPassbandPSD P_max W * sisoChannelToNoiseRatio H N f)) := by
    rw [passband_def]
    refine setIntegral_congr_fun measurableSet_Icc fun f _ ↦ ?_
    rw [sisoSpectralSNR_eq_mul_sisoChannelToNoiseRatio]
  rw [hcongr]
  have hMeas : MeasurableSet (passband f_c W) := by rw [passband_def]; exact measurableSet_Icc
  have hInt_const :
      IntegrableOn (fun _ : ℝ ↦ uniformPassbandPSD P_max W) (passband f_c W) := by
    rw [passband_def]; exact integrableOn_const (by simp)
  refine waterFilling_rate_le_of_power_le hMeas hγ₀ hγ
    (fun _ _ ↦ div_nonneg hPmax hW.le) hInt_unif hInt_wf_rate hInt_const hInt_wf_P ?_
  rw [setIntegral_uniformPassbandPSD hW P_max, hPower]

/-- Unconditional passband water-filling dominance over uniform allocation: for $W > 0$,
$P_{\max} > 0$, and continuous strictly positive `sisoChannelToNoiseRatio H N` on `passband f_c W`,
there exists $\gamma_0 > 0$ attaining exact passband budget $P_{\max}$ whose water-filling rate
dominates `uniformPassbandPSD P_max W`. -/
theorem exists_waterFilling_ge_uniformPassband
    {f_c W P_max : ℝ} {H : ℝ → ℂ} {N : ℝ → ℝ}
    (hW : 0 < W) (hPmax : 0 < P_max)
    (hγ_cont : ContinuousOn (sisoChannelToNoiseRatio H N) (passband f_c W))
    (hγ_pos : ∀ f ∈ passband f_c W, 0 < sisoChannelToNoiseRatio H N f) :
    ∃ γ₀ > 0,
      (∫ f in passband f_c W, waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀ f) = P_max ∧
      sisoBandAchievableRate f_c W (fun _ ↦ uniformPassbandPSD P_max W) H N ≤
        waterFillingBandAchievableRate f_c W (sisoChannelToNoiseRatio H N) γ₀ := by
  obtain ⟨γ₀, hγ₀, hBudget, hEq, hMax⟩ :=
    exists_waterFilling_optimal_allocation hW hPmax hγ_cont hγ_pos
  have hPass_eq : passband f_c W = Set.Icc (f_c - W / 2) (f_c + W / 2) := passband_def f_c W
  have hInt_unif_rate :
      IntegrableOn
        (fun f ↦ Real.logb 2 (1 + sisoSpectralSNR (fun _ ↦ uniformPassbandPSD P_max W) H N f))
        (passband f_c W) := by
    have hcont :
        ContinuousOn
          (fun f ↦ Real.logb 2 (1 + sisoSpectralSNR (fun _ ↦ uniformPassbandPSD P_max W) H N f))
          (passband f_c W) := by
      have hcongr :
          ContinuousOn
            (fun f ↦ Real.logb 2 (1 + uniformPassbandPSD P_max W * sisoChannelToNoiseRatio H N f))
            (passband f_c W) := by
        refine ((continuousOn_const.add (continuousOn_const.mul hγ_cont)).logb fun f hf ↦ ?_).congr
          fun f _ ↦ by rfl
        have hsn : 0 ≤ uniformPassbandPSD P_max W * sisoChannelToNoiseRatio H N f :=
          mul_nonneg (div_pos hPmax hW).le (hγ_pos f hf).le
        exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos hsn)
      refine hcongr.congr fun f _ ↦ ?_
      rw [sisoSpectralSNR_eq_mul_sisoChannelToNoiseRatio]
    rw [hPass_eq] at hcont ⊢
    exact hcont.integrableOn_Icc
  have hInt_unif_P : IntegrableOn (fun _ : ℝ ↦ uniformPassbandPSD P_max W) (passband f_c W) := by
    rw [hPass_eq]; exact integrableOn_const (by simp)
  have hUnif_budget : (∫ _f in passband f_c W, uniformPassbandPSD P_max W) ≤ P_max := by
    rw [setIntegral_uniformPassbandPSD hW P_max]
  refine ⟨γ₀, hγ₀, hBudget, ?_⟩
  rw [← hEq]
  exact hMax (fun _ ↦ uniformPassbandPSD P_max W) (fun _ _ ↦ (div_pos hPmax hW).le)
    hInt_unif_rate hInt_unif_P hUnif_budget

end Papers.arxiv_2111_08928
