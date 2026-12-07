module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Linglong Dai, "Near-Field
   Wideband Beamforming for Extremely Large Antenna Arrays", arXiv:2109.10054 (v4),
   https://arxiv.org/abs/2109.10054. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2109_10054.PhaseDelayFocusing

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective Rayleigh Distance, Sub-Array Sizing, and Wideband Rate

This module formalizes the phase-error derivation of the classical Rayleigh distance, the
beamforming-loss derivation of the effective Rayleigh distance via the Fresnel integral, the
three-criterion sub-array size design procedure for phase-delay focusing (PDF), the multi-carrier
average achievable rate and ideal rate upper bound, and a concrete non-vacuity verification on
the paper's Table I terahertz (THz) extremely large antenna array (ELAA) configuration under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_10054.farFieldChannel`, `antennaPhaseError`, `taylorAntennaDist`,
  `approxPhaseError`, `maxPhaseError`:
  Planar-wave far-field channel at the center frequency, exact and second-order Taylor phase
  errors, maximum phase error $E(r) = \frac{D^2 \pi}{4 r \lambda_c}$ across antennas and angles
  (`approxPhaseError_le_maxPhaseError`, `approxPhaseError_zero_eq_maxPhaseError`), and the
  classical $\frac{\pi}{8}$ threshold equivalence `maxPhaseError_le_pi_div_eight_iff`.
* `Papers.arxiv_2109_10054.channelCoherence`, `coherenceZeta`, `approxCoherence`,
  `integralCoherence`, `fresnelGain`, `fresnelBeta`:
  Normalized coherence $\mu(r, \theta)$ between the near-field channel and far-field
  approximation (`channelCoherence_eq`, `channelCoherence_le_one`), second-order Taylor coherence
  sum (`approxCoherence_eq_coherenceZeta`), continuous integral coherence and even-symmetry
  folding (`integralCoherence_eq_two_mul`), Fresnel integral function
  $G(\beta) = \frac{1}{\beta} \left|\int_0^\beta e^{-j \frac{1}{2} \pi t^2} \, dt\right|$, and
  the change-of-variables identity `integralCoherence_eq_fresnelGain`.
* `Papers.arxiv_2109_10054.effectiveRayleighCoeff`, `effectiveRayleighDistance`,
  `fresnelBeta_effectiveRayleighDistance`, `le_fresnelBeta_iff_le_effectiveRayleighDistance`,
  `lemma3_effectiveRayleighDistance`:
  Effective Rayleigh distance $R_{\mathrm{eff}} = C_\Delta \cos^2\theta \frac{2 D^2}{\lambda_c}$
  with $C_\Delta = \frac{1}{4 \beta_\Delta^2}$, exact boundary evaluation
  $\beta(R_{\mathrm{eff}}, \theta) = \beta_\Delta$, near-field range equivalence
  $\beta_\Delta \le \beta(r, \theta) \leftrightarrow r \le R_{\mathrm{eff}}$, and the beamforming
  gain loss guarantee $1 - G(\beta(r, \theta)) \ge \Delta$ for $0 < r \le R_{\mathrm{eff}}$ under
  $G(\beta_\Delta) = 1 - \Delta$.
* `Papers.arxiv_2109_10054.errata_lemma3_literal_boundary_loss`,
  `errata_lemma3_benchmark_beta_ne_delta`:
  Counterexample theorems on the genuine Fresnel integral carrier verifying that the printed
  equation $G(\beta_\Delta) = \Delta$ in the statement of Lemma 3 yields boundary gain loss
  $1 - \Delta \ne \Delta$ (for $\Delta \ne \frac{1}{2}$) and is incompatible with the paper's
  benchmark root $\beta_\Delta = 0.8257$ at $\Delta = 0.05$ since
  $G(0.8257) \ge \frac{1}{2} > 0.05$.
* `Papers.arxiv_2109_10054.subarray_req1_main_lobe`, `subarray_req2_far_field`,
  `subarray_req3_gain_threshold_iff`, `subarray_req3_gain_threshold`,
  `subarray_size_design_bound`:
  The three sub-array antenna count design criteria $P \le \frac{4 f_c}{B}$,
  $P \le \sqrt{\frac{2 \rho_l}{C_\Delta \lambda_c}}$, and $P \le P_\delta$, together with their
  combined design guarantee.
* `Papers.arxiv_2109_10054.achievableRate`, `idealRate`, `achievableRate_eq_channel`,
  `achievableRate_le_idealRate`, `achievableRate_eq_idealRate`:
  Multi-carrier average achievable rate, channel-to-response normalization identity, and the
  ideal rate upper bound achieved under unit normalized array gain.
* `Papers.arxiv_2109_10054.table1_thz_elaa_nonvacuity`:
  Joint non-vacuity and parameter consistency theorem for the Table I THz ELAA configuration
  ($N = 256, K = 8, P = 32, M = 256, f_c = 100\text{ GHz}, B = 5\text{ GHz}$).

## Source correspondence

* `THz_NF_BF_maintext_single.tex`, Section IV (lines 1259–1306):
  `farFieldChannel`, `antennaPhaseError` (Eq. (28)), `taylorAntennaDist` (Eq. (29)),
  `approxPhaseError`, `maxPhaseError` (Eq. (30)), `approxPhaseError_le_maxPhaseError`,
  `maxPhaseError_le_pi_div_eight_iff` (Eq. (31)).
* `THz_NF_BF_maintext_single.tex`, Section IV (lines 1308–1444):
  `channelCoherence` ($\mu(r, \theta)$, Eq. (32)), `coherenceZeta` ($\zeta$), `approxCoherence`
  (Eq. (34)), `integralCoherence` (Eq. (35)), `integralCoherence_eq_two_mul`, `fresnelGain`
  ($G(\beta)$, Eq. (36)), `fresnelBeta` ($\beta$), `integralCoherence_eq_fresnelGain`,
  `effectiveRayleighCoeff` ($C_\Delta$), `effectiveRayleighDistance` ($R_{\mathrm{eff}}$,
  Eq. (33)), Lemma 3 (`lemma3_effectiveRayleighDistance`, `errata_lemma3_literal_boundary_loss`,
  `errata_lemma3_benchmark_beta_ne_delta`).
* `THz_NF_BF_maintext_single.tex`, Section IV-A (lines 1446–1528):
  `subarray_req1_main_lobe`, `subarray_req2_far_field`, `subarray_req3_gain_threshold_iff`
  (Eq. (37)), `subarray_req3_gain_threshold`, `subarray_size_design_bound` (Eq. (38)).
* `THz_NF_BF_maintext_single.tex`, Section V & V-B
  (lines 1531–1558, 1673–1696):
  `achievableRate` (Eq. (39)), `idealRate`, `achievableRate_eq_channel`,
  `achievableRate_le_idealRate`, `table1_thz_elaa_nonvacuity` (Table I).

## Formalization Notes

In `arXiv:2109.10054v4`, Section IV, Lemma 3 (line 1347) and the benchmark example immediately
following the proof (lines 1429–1432), the threshold equation defining $\beta_\Delta$ is written
as $\frac{1}{\beta_\Delta} \left|\int_0^{\beta_\Delta} e^{-j \frac{1}{2} \pi t^2} \, dt\right| =
\Delta$ (i.e. $G(\beta_\Delta) = \Delta$), whereas the proof of Lemma 3 (line 1407) derives the
correct threshold equation $G(\beta_\Delta) = 1 - \Delta$ corresponding to beamforming gain loss
$1 - \mu(r, \theta) = 1 - G(\beta) \ge \Delta$. Moreover, because $G(\beta)$ exhibits Cornu-spiral
oscillations (e.g. $G(2) < G(\sqrt{5})$), the tail-dominance condition
$\forall \beta \ge \beta_\Delta,\, G(\beta) \le G(\beta_\Delta)$ is required for an arbitrary root
$\beta_\Delta$ and is unconditionally satisfied by the largest root for every $\Delta \in (0, 1)$,
as proved in `Papers.arxiv_2109_10054.FresnelBounds`. See `README.md#formalization-notes` for
full details and counterexamples.
-/

public section

namespace Papers.arxiv_2109_10054

open scoped BigOperators
open MeasureTheory Set

/-! ### Section IV: Classical Rayleigh Distance via Phase Error -/

/-- Planar-wave far-field channel vector $\mathbf{h}_{\mathrm{far}}(r, \theta, f_c) \in
\mathbb{C}^N$ at the center frequency $f_c$, with $n$-th entry
$g_c e^{-j k_c (r - \delta_N^{(n)} d \sin\theta)}$. -/
noncomputable def farFieldChannel (N : ℕ) (g_c : ℂ) (r θ d k_c : ℝ) : Fin N → ℂ :=
  fun n ↦ g_c * Complex.exp (-Complex.I * ((k_c * farFieldDist r θ d N n : ℝ) : ℂ))

theorem farFieldChannel_def (N : ℕ) (g_c : ℂ) (r θ d k_c : ℝ) :
    farFieldChannel N g_c r θ d k_c =
      fun (n : Fin N) ↦
        g_c * Complex.exp (-Complex.I * ((k_c * farFieldDist r θ d N n : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem farFieldChannel_apply (N : ℕ) (g_c : ℂ) (r θ d k_c : ℝ) (n : Fin N) :
    farFieldChannel N g_c r θ d k_c n =
      g_c * Complex.exp (-Complex.I * ((k_c * farFieldDist r θ d N n : ℝ) : ℂ)) := by rfl

/-- Exact phase error $E_n(r, \theta) = |k_c r^{(n)} - k_c (r - \delta_N^{(n)} d \sin\theta)|$
between the spherical-wave near-field channel and its planar-wave far-field approximation on the
$n$-th antenna. -/
noncomputable def antennaPhaseError (r θ d k_c : ℝ) (N n : ℕ) : ℝ :=
  |k_c * antennaDist r θ d N n - k_c * farFieldDist r θ d N n|

theorem antennaPhaseError_def (r θ d k_c : ℝ) (N n : ℕ) :
    antennaPhaseError r θ d k_c N n =
      |k_c * antennaDist r θ d N n - k_c * farFieldDist r θ d N n| := by rfl

theorem antennaPhaseError_nonneg (r θ d k_c : ℝ) (N n : ℕ) :
    0 ≤ antennaPhaseError r θ d k_c N n :=
  abs_nonneg _

/-- Second-order Taylor expansion of the $n$-th antenna distance:
$r^{(n)} \approx r - \delta_N^{(n)} d \sin\theta +
\frac{(\delta_N^{(n)} d)^2 \cos^2\theta}{2 r}$. -/
noncomputable def taylorAntennaDist (r θ d : ℝ) (N n : ℕ) : ℝ :=
  r - delta N n * d * Real.sin θ + (delta N n * d) ^ 2 * Real.cos θ ^ 2 / (2 * r)

theorem taylorAntennaDist_def (r θ d : ℝ) (N n : ℕ) :
    taylorAntennaDist r θ d N n =
      r - delta N n * d * Real.sin θ + (delta N n * d) ^ 2 * Real.cos θ ^ 2 / (2 * r) := by rfl

/-- The difference between the second-order Taylor distance approximation and the first-order
far-field distance is the quadratic Fresnel term
$\frac{(\delta_N^{(n)} d)^2 \cos^2\theta}{2 r}$. -/
@[simp, grind =]
theorem taylorAntennaDist_sub_farFieldDist (r θ d : ℝ) (N n : ℕ) :
    taylorAntennaDist r θ d N n - farFieldDist r θ d N n =
      (delta N n * d) ^ 2 * Real.cos θ ^ 2 / (2 * r) := by
  unfold taylorAntennaDist
  rw [farFieldDist_def]
  ring

/-- Second-order Taylor phase error approximation
$E_n(r, \theta) \approx k_c \frac{(\delta_N^{(n)} d)^2 \cos^2\theta}{2 r}$. -/
noncomputable def approxPhaseError (r θ d k_c : ℝ) (N n : ℕ) : ℝ :=
  k_c * ((delta N n * d) ^ 2 * Real.cos θ ^ 2 / (2 * r))

theorem approxPhaseError_def (r θ d k_c : ℝ) (N n : ℕ) :
    approxPhaseError r θ d k_c N n =
      k_c * ((delta N n * d) ^ 2 * Real.cos θ ^ 2 / (2 * r)) := by rfl

theorem approxPhaseError_nonneg {r θ d k_c : ℝ} (N n : ℕ) (hk : 0 ≤ k_c) (hr : 0 < r) :
    0 ≤ approxPhaseError r θ d k_c N n := by
  unfold approxPhaseError
  positivity

/-- Replacing the exact distance $r^{(n)}$ by `taylorAntennaDist` in the phase error expression
$|k_c r^{(n)} - k_c r_{\mathrm{far}}^{(n)}|$ yields `approxPhaseError` whenever $0 \le k_c$ and
$0 < r$. -/
theorem approxPhaseError_eq_abs_taylor {r θ d k_c : ℝ} (N n : ℕ) (hk : 0 ≤ k_c) (hr : 0 < r) :
    |k_c * taylorAntennaDist r θ d N n - k_c * farFieldDist r θ d N n| =
      approxPhaseError r θ d k_c N n := by
  have hsub :
      k_c * taylorAntennaDist r θ d N n - k_c * farFieldDist r θ d N n =
        approxPhaseError r θ d k_c N n := by
    rw [← mul_sub, taylorAntennaDist_sub_farFieldDist, approxPhaseError_def]
  rw [hsub, abs_of_nonneg (approxPhaseError_nonneg N n hk hr)]

/-- Maximum approximated phase error $E(r) = \frac{D^2 \pi}{4 r \lambda_c}$ across all array
elements and directions for an array of aperture $D$ at wavelength $\lambda_c$. -/
noncomputable def maxPhaseError (D lam_c r : ℝ) : ℝ :=
  D ^ 2 * Real.pi / (4 * r * lam_c)

theorem maxPhaseError_def (D lam_c r : ℝ) :
    maxPhaseError D lam_c r = D ^ 2 * Real.pi / (4 * r * lam_c) := by rfl

/-- Equivalence of the edge-antenna phase error expression
$k_c \frac{(\frac{1}{2}(N - 1) d)^2}{2 r}$ at $k_c = \frac{2\pi}{\lambda_c}$ with
`maxPhaseError (arrayAperture N d) lam_c r`. -/
theorem maxPhaseError_arrayAperture (N : ℕ) (d lam_c r : ℝ) :
    (2 * Real.pi / lam_c) * ((((N : ℝ) - 1) / 2 * d) ^ 2 / (2 * r)) =
      maxPhaseError (arrayAperture N d) lam_c r := by
  unfold maxPhaseError
  rw [arrayAperture_def]
  ring

/-- For every antenna index $n < N$ and angle $\theta$, the approximated phase error at
$k_c = \frac{2\pi}{\lambda_c}$ is bounded above by `maxPhaseError (arrayAperture N d) lam_c r`. -/
theorem approxPhaseError_le_maxPhaseError {N n : ℕ} (hn : n < N) {r θ d lam_c : ℝ}
    (hd : 0 ≤ d) (hr : 0 < r) (hlam : 0 < lam_c) :
    approxPhaseError r θ d (2 * Real.pi / lam_c) N n ≤
      maxPhaseError (arrayAperture N d) lam_c r := by
  rw [← maxPhaseError_arrayAperture]
  unfold approxPhaseError
  have hdelta_d : |delta N n * d| ≤ ((N : ℝ) - 1) / 2 * d := by
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (abs_delta_le hn) hd
  have hd_sq : (delta N n * d) ^ 2 ≤ (((N : ℝ) - 1) / 2 * d) ^ 2 := by
    rw [← sq_abs (delta N n * d)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdelta_d 2
  have hcos_sq : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hnum : (delta N n * d) ^ 2 * Real.cos θ ^ 2 ≤ (((N : ℝ) - 1) / 2 * d) ^ 2 := by
    calc (delta N n * d) ^ 2 * Real.cos θ ^ 2
        ≤ (delta N n * d) ^ 2 * 1 := mul_le_mul_of_nonneg_left hcos_sq (sq_nonneg _)
      _ = (delta N n * d) ^ 2 := mul_one _
      _ ≤ (((N : ℝ) - 1) / 2 * d) ^ 2 := hd_sq
  have hdiv :
      (delta N n * d) ^ 2 * Real.cos θ ^ 2 / (2 * r) ≤
        (((N : ℝ) - 1) / 2 * d) ^ 2 / (2 * r) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have hkc : 0 ≤ 2 * Real.pi / lam_c := by positivity
  exact mul_le_mul_of_nonneg_left hdiv hkc

/-- The maximum approximated phase error is attained at the edge antenna $n = 0$ and broadside
direction $\theta = 0$. -/
@[simp, grind =]
theorem approxPhaseError_zero_eq_maxPhaseError (N : ℕ) (r d lam_c : ℝ) :
    approxPhaseError r 0 d (2 * Real.pi / lam_c) N 0 =
      maxPhaseError (arrayAperture N d) lam_c r := by
  rw [← maxPhaseError_arrayAperture]
  unfold approxPhaseError
  rw [delta_zero, Real.cos_zero]
  ring

/-- The maximum approximated phase error is also attained at the opposite edge antenna $n = N - 1$
and broadside direction $\theta = 0$ whenever $0 < N$. -/
theorem approxPhaseError_last_eq_maxPhaseError {N : ℕ} (hN : 0 < N) (r d lam_c : ℝ) :
    approxPhaseError r 0 d (2 * Real.pi / lam_c) N (N - 1) =
      maxPhaseError (arrayAperture N d) lam_c r := by
  rw [← maxPhaseError_arrayAperture]
  unfold approxPhaseError
  rw [delta_last hN, Real.cos_zero]
  ring

/-- Classical Rayleigh distance phase-error criterion: for $0 < r$ and $0 < \lambda_c$, the
maximum phase error satisfies $E(r) \le \frac{\pi}{8}$ if and only if the distance $r$ is at
least the Rayleigh distance $R = \frac{2 D^2}{\lambda_c}$. -/
theorem maxPhaseError_le_pi_div_eight_iff {D lam_c r : ℝ} (hr : 0 < r) (hlam : 0 < lam_c) :
    maxPhaseError D lam_c r ≤ Real.pi / 8 ↔ rayleighDistance D lam_c ≤ r := by
  unfold maxPhaseError
  rw [rayleighDistance_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdenom : 0 < 4 * r * lam_c := by positivity
  rw [div_le_iff₀ hdenom, div_le_iff₀ hlam]
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-! ### Section IV: Normalized Channel Coherence and Fresnel Integral -/

/-- Normalized coherence
$\mu(r, \theta) = \frac{1}{|g_c|^2 N} |\mathbf{h}(r, \theta, f_c)
\mathbf{h}_{\mathrm{far}}(r, \theta, f_c)^H|$
between the near-field channel and its far-field approximation at the center frequency. -/
noncomputable def channelCoherence (N : ℕ) (g_c : ℂ) (r θ d k_c : ℝ) : ℝ :=
  (‖g_c‖ ^ 2 * (N : ℝ))⁻¹ *
    ‖∑ n : Fin N, nearFieldChannel N g_c r θ d k_c n * star (farFieldChannel N g_c r θ d k_c n)‖

theorem channelCoherence_def (N : ℕ) (g_c : ℂ) (r θ d k_c : ℝ) :
    channelCoherence N g_c r θ d k_c =
      (‖g_c‖ ^ 2 * (N : ℝ))⁻¹ *
        ‖∑ n : Fin N,
          nearFieldChannel N g_c r θ d k_c n * star (farFieldChannel N g_c r θ d k_c n)‖ := by
  rfl

theorem channelCoherence_nonneg (N : ℕ) (g_c : ℂ) (r θ d k_c : ℝ) :
    0 ≤ channelCoherence N g_c r θ d k_c := by
  unfold channelCoherence
  positivity

private theorem norm_cexp_neg_I_mul_real (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Phased-sum formula for the normalized coherence when $0 < N$ and $g_c \ne 0$:
$\mu(r, \theta) = \frac{1}{N} \left|\sum_{n=0}^{N-1}
e^{-j k_c (r^{(n)} - r_{\mathrm{far}}^{(n)})}\right|$. -/
theorem channelCoherence_eq {N : ℕ} (hN : 0 < N) {g_c : ℂ} (hg : g_c ≠ 0) (r θ d k_c : ℝ) :
    channelCoherence N g_c r θ d k_c =
      (N : ℝ)⁻¹ *
        ‖∑ n : Fin N,
          Complex.exp
            (-Complex.I * ((k_c * (antennaDist r θ d N n - farFieldDist r θ d N n) : ℝ) : ℂ))‖ := by
  unfold channelCoherence
  have hgc_sq_ne : ‖g_c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hterm :
      ∀ n : Fin N,
        nearFieldChannel N g_c r θ d k_c n * star (farFieldChannel N g_c r θ d k_c n) =
          (g_c * star g_c) *
            Complex.exp
              (-Complex.I *
                ((k_c * (antennaDist r θ d N n - farFieldDist r θ d N n) : ℝ) : ℂ)) := by
    intro n
    have hstar_exp :
        star (Complex.exp (-Complex.I * ((k_c * farFieldDist r θ d N n : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((k_c * farFieldDist r θ d N n : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [map_mul, map_neg]
    rw [nearFieldChannel_apply hN, farFieldChannel_apply, star_mul', hstar_exp]
    have hmul :
        g_c * Complex.exp (-Complex.I * ((k_c * antennaDist r θ d N n : ℝ) : ℂ)) *
          (star g_c * Complex.exp (Complex.I * ((k_c * farFieldDist r θ d N n : ℝ) : ℂ))) =
        (g_c * star g_c) *
          (Complex.exp (-Complex.I * ((k_c * antennaDist r θ d N n : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((k_c * farFieldDist r θ d N n : ℝ) : ℂ))) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.mul_sum, norm_mul, norm_mul, norm_star,
    ← sq, mul_inv]
  have hcancel :
      (‖g_c‖ ^ 2)⁻¹ * (N : ℝ)⁻¹ * (‖g_c‖ ^ 2) = (N : ℝ)⁻¹ := by
    calc (‖g_c‖ ^ 2)⁻¹ * (N : ℝ)⁻¹ * (‖g_c‖ ^ 2)
        = ((‖g_c‖ ^ 2)⁻¹ * (‖g_c‖ ^ 2)) * (N : ℝ)⁻¹ := by ring
      _ = (N : ℝ)⁻¹ := by rw [inv_mul_cancel₀ hgc_sq_ne, one_mul]
  rw [← mul_assoc, hcancel]

/-- The normalized channel coherence never exceeds $1$: $\mu(r, \theta) \le 1$ when $0 < N$ and
$g_c \ne 0$. -/
theorem channelCoherence_le_one {N : ℕ} (hN : 0 < N) {g_c : ℂ} (hg : g_c ≠ 0) (r θ d k_c : ℝ) :
    channelCoherence N g_c r θ d k_c ≤ 1 := by
  rw [channelCoherence_eq hN hg]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum :
      ‖∑ n : Fin N,
        Complex.exp
          (-Complex.I *
            ((k_c * (antennaDist r θ d N n - farFieldDist r θ d N n) : ℝ) : ℂ))‖ ≤ (N : ℝ) := by
    calc ‖∑ n : Fin N,
          Complex.exp
            (-Complex.I *
              ((k_c * (antennaDist r θ d N n - farFieldDist r θ d N n) : ℝ) : ℂ))‖
        ≤ ∑ n : Fin N,
            ‖Complex.exp
              (-Complex.I *
                ((k_c * (antennaDist r θ d N n - farFieldDist r θ d N n) : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _n : Fin N, (1 : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ norm_cexp_neg_I_mul_real _
      _ = (N : ℝ) := by simp
  calc (N : ℝ)⁻¹ *
        ‖∑ n : Fin N,
          Complex.exp
            (-Complex.I * ((k_c * (antennaDist r θ d N n - farFieldDist r θ d N n) : ℝ) : ℂ))‖
      ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hN_pos))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hN_pos)

/-- Normalized Fresnel curvature parameter $\zeta = \frac{D^2 \cos^2\theta}{\lambda_c r}$. -/
noncomputable def coherenceZeta (D θ lam_c r : ℝ) : ℝ :=
  D ^ 2 * Real.cos θ ^ 2 / (lam_c * r)

theorem coherenceZeta_def (D θ lam_c r : ℝ) :
    coherenceZeta D θ lam_c r = D ^ 2 * Real.cos θ ^ 2 / (lam_c * r) := by rfl

theorem coherenceZeta_nonneg {D θ lam_c r : ℝ} (hlam : 0 ≤ lam_c) (hr : 0 ≤ r) :
    0 ≤ coherenceZeta D θ lam_c r := by
  unfold coherenceZeta
  positivity

/-- Discrete second-order Taylor approximation of the normalized channel coherence:
$\mu(r, \theta) \approx \frac{1}{N} \left|\sum_{n=0}^{N-1}
e^{-j \pi \frac{(\delta_N^{(n)} d)^2 \cos^2\theta}{\lambda_c r}}\right|$. -/
noncomputable def approxCoherence (N : ℕ) (r θ d lam_c : ℝ) : ℝ :=
  (N : ℝ)⁻¹ *
    ‖∑ n : Fin N,
      Complex.exp
        (-Complex.I *
          ((Real.pi * (delta N n * d) ^ 2 * Real.cos θ ^ 2 / (lam_c * r) : ℝ) : ℂ))‖

theorem approxCoherence_def (N : ℕ) (r θ d lam_c : ℝ) :
    approxCoherence N r θ d lam_c =
      (N : ℝ)⁻¹ *
        ‖∑ n : Fin N,
          Complex.exp
            (-Complex.I *
              ((Real.pi * (delta N n * d) ^ 2 * Real.cos θ ^ 2 / (lam_c * r) : ℝ) : ℂ))‖ := by
  rfl

/-- Normalized-index representation of `approxCoherence` in terms of $m = \frac{\delta_N^{(n)}}{N}$
and $\zeta = \frac{(N d)^2 \cos^2\theta}{\lambda_c r}$ for $0 < N$. -/
theorem approxCoherence_eq_coherenceZeta {N : ℕ} (hN : 0 < N) (r θ d lam_c : ℝ) :
    approxCoherence N r θ d lam_c =
      (N : ℝ)⁻¹ *
        ‖∑ n : Fin N,
          Complex.exp
            (-Complex.I *
              ((Real.pi * (delta N n / (N : ℝ)) ^ 2 *
                coherenceZeta (approxAperture N d) θ lam_c r : ℝ) : ℂ))‖ := by
  unfold approxCoherence coherenceZeta
  rw [approxAperture_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 3
  field_simp

/-- Continuous integral coherence
$\left|\int_{-1/2}^{1/2} e^{-j \pi m^2 \zeta} \, dm\right|$
for large array size $N$. -/
noncomputable def integralCoherence (ζ : ℝ) : ℝ :=
  ‖∫ m in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    Complex.exp (-Complex.I * ((Real.pi * m ^ 2 * ζ : ℝ) : ℂ))‖

theorem integralCoherence_def (ζ : ℝ) :
    integralCoherence ζ =
      ‖∫ m in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-Complex.I * ((Real.pi * m ^ 2 * ζ : ℝ) : ℂ))‖ := by rfl

@[simp, grind =]
theorem integralCoherence_zero : integralCoherence 0 = 1 := by
  unfold integralCoherence
  simp
  norm_num

private theorem continuous_coherenceIntegrand (ζ : ℝ) :
    Continuous (fun m : ℝ ↦ Complex.exp (-Complex.I * ((Real.pi * m ^ 2 * ζ : ℝ) : ℂ))) := by
  fun_prop

/-- Even-symmetry folding of the continuous integral coherence:
$\left|\int_{-1/2}^{1/2} e^{-j \pi m^2 \zeta} \, dm\right| =
2 \left|\int_0^{1/2} e^{-j \pi m^2 \zeta} \, dm\right|$. -/
theorem integralCoherence_eq_two_mul (ζ : ℝ) :
    integralCoherence ζ =
      2 *
        ‖∫ m in (0 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-Complex.I * ((Real.pi * m ^ 2 * ζ : ℝ) : ℂ))‖ := by
  unfold integralCoherence
  set f : ℝ → ℂ := fun m ↦ Complex.exp (-Complex.I * ((Real.pi * m ^ 2 * ζ : ℝ) : ℂ))
  have hcont : Continuous f := continuous_coherenceIntegrand ζ
  have hint1 : IntervalIntegrable f volume (-1 / 2 : ℝ) 0 :=
    hcont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable f volume 0 (1 / 2 : ℝ) :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : ∫ m in (-1 / 2 : ℝ)..(0 : ℝ), f m = ∫ m in (0 : ℝ)..(1 / 2 : ℝ), f m := by
    have heven : ∀ m : ℝ, f (-m) = f m := by
      intro m
      dsimp [f]
      rw [neg_sq]
    have hcomp :=
      intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (0 : ℝ)) f
    have hlim : -(-1 / 2 : ℝ) = (1 / 2 : ℝ) := by ring
    simp only [heven, neg_zero, hlim] at hcomp
    exact hcomp
  rw [hneg, ← two_smul ℝ (∫ m in (0 : ℝ)..(1 / 2 : ℝ), f m), norm_smul, Real.norm_of_nonneg]
  norm_num

/-- Parameter-free Fresnel integral function
$G(\beta) = \frac{1}{\beta} \left|\int_0^\beta e^{-j \frac{1}{2} \pi t^2} \, dt\right|$
for $\beta \ne 0$, extended continuously by $G(0) = 1$. -/
noncomputable def fresnelGain (β : ℝ) : ℝ :=
  if β = 0 then 1
  else
    ‖∫ t in (0 : ℝ)..β,
      Complex.exp (-Complex.I * (((1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ))‖ / β

theorem fresnelGain_def (β : ℝ) :
    fresnelGain β =
      if β = 0 then 1
      else
        ‖∫ t in (0 : ℝ)..β,
          Complex.exp (-Complex.I * (((1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ))‖ / β := by rfl

@[simp, grind =]
theorem fresnelGain_zero : fresnelGain 0 = 1 := by
  simp [fresnelGain]

theorem fresnelGain_of_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    fresnelGain β =
      ‖∫ t in (0 : ℝ)..β,
        Complex.exp (-Complex.I * (((1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ))‖ / β := by
  unfold fresnelGain
  exact ite_eq_right_iff.mpr fun h0 ↦ False.elim (hβ h0)

/-- Non-negativity of the Fresnel integral function $G(\beta) \ge 0$ for $\beta \ge 0$. -/
theorem fresnelGain_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ fresnelGain β := by
  unfold fresnelGain
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (norm_nonneg _) hβ

/-- Upper bound $G(\beta) \le 1$ on the Fresnel integral function for all $\beta \ge 0$. -/
theorem fresnelGain_le_one {β : ℝ} (hβ : 0 ≤ β) : fresnelGain β ≤ 1 := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [fresnelGain_zero]
  · rw [fresnelGain_of_ne_zero (ne_of_gt hβ_pos), div_le_iff₀ hβ_pos, one_mul]
    calc ‖∫ t in (0 : ℝ)..β,
          Complex.exp (-Complex.I * (((1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ))‖
        ≤ ∫ t in (0 : ℝ)..β,
            ‖Complex.exp (-Complex.I * (((1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (le_of_lt hβ_pos)
      _ = ∫ _t in (0 : ℝ)..β, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          exact norm_cexp_neg_I_mul_real _
      _ = β := by simp

/-- Normalized Fresnel argument
$\beta(r, \theta) = \sqrt{\frac{D^2 \cos^2\theta}{2 \lambda_c r}}$. -/
noncomputable def fresnelBeta (D θ lam_c r : ℝ) : ℝ :=
  Real.sqrt (D ^ 2 * Real.cos θ ^ 2 / (2 * lam_c * r))

theorem fresnelBeta_def (D θ lam_c r : ℝ) :
    fresnelBeta D θ lam_c r = Real.sqrt (D ^ 2 * Real.cos θ ^ 2 / (2 * lam_c * r)) := by rfl

theorem fresnelBeta_nonneg (D θ lam_c r : ℝ) : 0 ≤ fresnelBeta D θ lam_c r :=
  Real.sqrt_nonneg _

/-- Strict positivity of `fresnelBeta` when $D > 0$, $\cos\theta > 0$, $\lambda_c > 0$, and
$r > 0$. -/
theorem fresnelBeta_pos {D θ lam_c r : ℝ} (hD : 0 < D) (hcos : 0 < Real.cos θ)
    (hlam : 0 < lam_c) (hr : 0 < r) :
    0 < fresnelBeta D θ lam_c r := by
  unfold fresnelBeta
  apply Real.sqrt_pos_of_pos
  positivity

/-- Relation $\beta = \frac{\sqrt{2 \zeta}}{2}$ connecting `fresnelBeta` and `coherenceZeta`. -/
theorem fresnelBeta_eq_sqrt_zeta (D θ lam_c r : ℝ) :
    fresnelBeta D θ lam_c r = Real.sqrt (2 * coherenceZeta D θ lam_c r) / 2 := by
  unfold fresnelBeta coherenceZeta
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrew :
      D ^ 2 * Real.cos θ ^ 2 / (2 * lam_c * r) =
        2 * (D ^ 2 * Real.cos θ ^ 2 / (lam_c * r)) / 4 := by ring
  rw [hrew, Real.sqrt_div' _ (by norm_num), ← h4]

/-- Change-of-variables identity $\frac{1}{2} t^2 = m^2 \zeta$ expressing the continuous integral
coherence in terms of the Fresnel integral function: for $\zeta \ge 0$,
$\left|\int_{-1/2}^{1/2} e^{-j \pi m^2 \zeta} \, dm\right| =
G\left(\frac{\sqrt{2\zeta}}{2}\right)$. -/
theorem integralCoherence_eq_fresnelGain {ζ : ℝ} (hζ : 0 ≤ ζ) :
    integralCoherence ζ = fresnelGain (Real.sqrt (2 * ζ) / 2) := by
  rcases eq_or_lt_of_le hζ with rfl | hζ_pos
  · simp
  · rw [integralCoherence_eq_two_mul]
    set c := Real.sqrt (2 * ζ)
    have hc_pos : 0 < c := Real.sqrt_pos_of_pos (by positivity)
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hbeta_ne : c / 2 ≠ 0 := div_ne_zero hc_ne two_ne_zero
    rw [fresnelGain_of_ne_zero hbeta_ne]
    set g : ℝ → ℂ :=
      fun t ↦ Complex.exp (-Complex.I * (((1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ))
    have hcomp :=
      intervalIntegral.integral_comp_mul_right g hc_ne (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    have h0 : (0 : ℝ) * c = 0 := zero_mul c
    have h1 : (1 / 2 : ℝ) * c = c / 2 := by ring
    rw [h0, h1] at hcomp
    have hfun :
        ∀ m : ℝ,
          g (m * c) = Complex.exp (-Complex.I * ((Real.pi * m ^ 2 * ζ : ℝ) : ℂ)) := by
      intro m
      dsimp [g, c]
      congr 3
      have hsq : Real.sqrt (2 * ζ) ^ 2 = 2 * ζ := Real.sq_sqrt (by positivity)
      have halg :
          (1 / 2 : ℝ) * Real.pi * (m * Real.sqrt (2 * ζ)) ^ 2 =
            Real.pi * m ^ 2 * (Real.sqrt (2 * ζ) ^ 2) / 2 := by ring
      rw [halg, hsq]
      ring
    simp only [hfun] at hcomp
    rw [hcomp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hc_pos))]
    field_simp

/-- Continuous integral coherence at $\zeta = \frac{D^2 \cos^2\theta}{\lambda_c r}$ equals
$G(\beta(r, \theta))$ whenever $\lambda_c \ge 0$ and $r \ge 0$. -/
theorem integralCoherence_coherenceZeta_eq_fresnelGain {D θ lam_c r : ℝ}
    (hlam : 0 ≤ lam_c) (hr : 0 ≤ r) :
    integralCoherence (coherenceZeta D θ lam_c r) = fresnelGain (fresnelBeta D θ lam_c r) := by
  rw [integralCoherence_eq_fresnelGain (coherenceZeta_nonneg hlam hr), fresnelBeta_eq_sqrt_zeta]

/-! ### Section IV: Lemma 3 — Effective Rayleigh Distance and Errata Counterexamples -/

/-- Effective Rayleigh distance coefficient $C_\Delta = \frac{1}{4 \beta_\Delta^2}$. -/
noncomputable def effectiveRayleighCoeff (β_Δ : ℝ) : ℝ :=
  1 / (4 * β_Δ ^ 2)

theorem effectiveRayleighCoeff_def (β_Δ : ℝ) :
    effectiveRayleighCoeff β_Δ = 1 / (4 * β_Δ ^ 2) := by rfl

theorem effectiveRayleighCoeff_pos {β_Δ : ℝ} (hβ : β_Δ ≠ 0) :
    0 < effectiveRayleighCoeff β_Δ := by
  unfold effectiveRayleighCoeff
  have : 0 < β_Δ ^ 2 := sq_pos_of_ne_zero hβ
  positivity

/-- Effective Rayleigh distance
$R_{\mathrm{eff}} = C_\Delta \cos^2\theta \frac{2 D^2}{\lambda_c} =
C_\Delta \cos^2\theta R$. -/
noncomputable def effectiveRayleighDistance (β_Δ θ D lam_c : ℝ) : ℝ :=
  effectiveRayleighCoeff β_Δ * Real.cos θ ^ 2 * rayleighDistance D lam_c

theorem effectiveRayleighDistance_def (β_Δ θ D lam_c : ℝ) :
    effectiveRayleighDistance β_Δ θ D lam_c =
      effectiveRayleighCoeff β_Δ * Real.cos θ ^ 2 * rayleighDistance D lam_c := by rfl

/-- Explicit rational formula
$R_{\mathrm{eff}} = \frac{D^2 \cos^2\theta}{2 \beta_\Delta^2 \lambda_c}$. -/
theorem effectiveRayleighDistance_eq (β_Δ θ D lam_c : ℝ) :
    effectiveRayleighDistance β_Δ θ D lam_c =
      D ^ 2 * Real.cos θ ^ 2 / (2 * β_Δ ^ 2 * lam_c) := by
  unfold effectiveRayleighDistance effectiveRayleighCoeff
  rw [rayleighDistance_def]
  ring

theorem effectiveRayleighDistance_pos {β_Δ θ D lam_c : ℝ} (hβ : 0 < β_Δ) (hD : 0 < D)
    (hcos : 0 < Real.cos θ) (hlam : 0 < lam_c) :
    0 < effectiveRayleighDistance β_Δ θ D lam_c := by
  rw [effectiveRayleighDistance_eq]
  positivity

/-- Evaluating the Fresnel parameter $\beta(r, \theta)$ at $r = R_{\mathrm{eff}}$ recovers
$\beta_\Delta$ whenever $\beta_\Delta > 0$, $D > 0$, $\cos\theta > 0$, and $\lambda_c > 0$. -/
@[simp, grind =]
theorem fresnelBeta_effectiveRayleighDistance {β_Δ θ D lam_c : ℝ} (hβ : 0 < β_Δ) (hD : 0 < D)
    (hcos : 0 < Real.cos θ) (hlam : 0 < lam_c) :
    fresnelBeta D θ lam_c (effectiveRayleighDistance β_Δ θ D lam_c) = β_Δ := by
  unfold fresnelBeta
  rw [effectiveRayleighDistance_eq]
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hcos_ne : Real.cos θ ≠ 0 := ne_of_gt hcos
  have hlam_ne : lam_c ≠ 0 := ne_of_gt hlam
  have hβ_ne : β_Δ ≠ 0 := ne_of_gt hβ
  have hquot :
      D ^ 2 * Real.cos θ ^ 2 /
          (2 * lam_c * (D ^ 2 * Real.cos θ ^ 2 / (2 * β_Δ ^ 2 * lam_c))) =
        β_Δ ^ 2 := by
    field_simp
  rw [hquot, Real.sqrt_sq (le_of_lt hβ)]

/-- Near-field range equivalence in the proof of Lemma 3: for $\beta_\Delta > 0$, $D > 0$,
$\cos\theta > 0$, $\lambda_c > 0$, and $r > 0$, the Fresnel parameter satisfies
$\beta_\Delta \le \beta(r, \theta)$ if and only if $r \le R_{\mathrm{eff}}$. -/
theorem le_fresnelBeta_iff_le_effectiveRayleighDistance {β_Δ θ D lam_c r : ℝ}
    (hβ : 0 < β_Δ) (hD : 0 < D) (hcos : 0 < Real.cos θ) (hlam : 0 < lam_c) (hr : 0 < r) :
    β_Δ ≤ fresnelBeta D θ lam_c r ↔ r ≤ effectiveRayleighDistance β_Δ θ D lam_c := by
  unfold fresnelBeta
  rw [effectiveRayleighDistance_eq, Real.le_sqrt (le_of_lt hβ) (by positivity),
    le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have h2 : 0 < 2 * β_Δ ^ 2 * lam_c := by positivity
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-- Effective Rayleigh distance characterization (repaired threshold condition
$G(\beta_\Delta) = 1 - \Delta$ from the proof in the source): if $\beta_\Delta > 0$ satisfies
$G(\beta_\Delta) = 1 - \Delta$ and $G(\beta) \le G(\beta_\Delta)$ for all $\beta \ge \beta_\Delta$,
then at $r = R_{\mathrm{eff}}$ the beamforming gain loss $1 - G(\beta(r, \theta))$ equals $\Delta$,
and for all $0 < r \le R_{\mathrm{eff}}$ the beamforming gain loss is at least $\Delta$. -/
theorem lemma3_effectiveRayleighDistance {β_Δ Δ θ D lam_c : ℝ}
    (hβ : 0 < β_Δ) (hD : 0 < D) (hcos : 0 < Real.cos θ) (hlam : 0 < lam_c)
    (hroot : fresnelGain β_Δ = 1 - Δ)
    (hmono : ∀ β : ℝ, β_Δ ≤ β → fresnelGain β ≤ fresnelGain β_Δ) :
    1 - fresnelGain (fresnelBeta D θ lam_c (effectiveRayleighDistance β_Δ θ D lam_c)) = Δ ∧
      ∀ r : ℝ,
        0 < r →
          r ≤ effectiveRayleighDistance β_Δ θ D lam_c →
            Δ ≤ 1 - fresnelGain (fresnelBeta D θ lam_c r) := by
  refine ⟨?_, ?_⟩
  · rw [fresnelBeta_effectiveRayleighDistance hβ hD hcos hlam, hroot]
    ring
  · intro r hr hle
    have hβ_le : β_Δ ≤ fresnelBeta D θ lam_c r :=
      (le_fresnelBeta_iff_le_effectiveRayleighDistance hβ hD hcos hlam hr).mpr hle
    have hG_le : fresnelGain (fresnelBeta D θ lam_c r) ≤ 1 - Δ := by
      rw [← hroot]
      exact hmono (fresnelBeta D θ lam_c r) hβ_le
    linarith

/-- Errata counterexample to the literal equation $G(\beta_\Delta) = \Delta$ printed in the
statement of Lemma 3: if $\beta_\Delta > 0$ satisfies $G(\beta_\Delta) = \Delta$, then at the
boundary $r = R_{\mathrm{eff}}$ the beamforming gain loss equals $1 - \Delta$, which differs from
$\Delta$ whenever $\Delta \ne \frac{1}{2}$ and is strictly less than $\Delta$ whenever
$\Delta > \frac{1}{2}$ (violating $1 - \mu(r, \theta) \ge \Delta$ at $r = R_{\mathrm{eff}}$). -/
theorem errata_lemma3_literal_boundary_loss {β_Δ Δ θ D lam_c : ℝ}
    (hβ : 0 < β_Δ) (hD : 0 < D) (hcos : 0 < Real.cos θ) (hlam : 0 < lam_c)
    (hliteral : fresnelGain β_Δ = Δ) :
    1 - fresnelGain (fresnelBeta D θ lam_c (effectiveRayleighDistance β_Δ θ D lam_c)) = 1 - Δ ∧
      (Δ ≠ 1 / 2 →
        1 - fresnelGain (fresnelBeta D θ lam_c (effectiveRayleighDistance β_Δ θ D lam_c)) ≠ Δ) ∧
      (1 / 2 < Δ →
        1 - fresnelGain (fresnelBeta D θ lam_c (effectiveRayleighDistance β_Δ θ D lam_c)) <
          Δ) := by
  have hbd :
      1 - fresnelGain (fresnelBeta D θ lam_c (effectiveRayleighDistance β_Δ θ D lam_c)) =
        1 - Δ := by
    rw [fresnelBeta_effectiveRayleighDistance hβ hD hcos hlam, hliteral]
  refine ⟨hbd, fun hne ↦ ?_, fun hgt ↦ ?_⟩
  · rw [hbd]
    intro heq
    apply hne
    linarith
  · rw [hbd]
    linarith

private theorem real_cos_integral_le_norm_fresnel_integral {β : ℝ} :
    ∫ t in (0 : ℝ)..β, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤
      ‖∫ t in (0 : ℝ)..β,
        Complex.exp (-Complex.I * (((1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ))‖ := by
  set a : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.pi * t ^ 2
  have ha_cont : Continuous a := by fun_prop
  have hcos_int : IntervalIntegrable (fun t : ℝ ↦ (Real.cos (a t) : ℂ)) volume 0 β :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp ha_cont)).intervalIntegrable 0 β
  have hsin_int :
      IntervalIntegrable (fun t : ℝ ↦ (Real.sin (a t) : ℂ) * Complex.I) volume 0 β :=
    ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp ha_cont)).mul
      continuous_const).intervalIntegrable 0 β
  have hexp_eq :
      ∀ t : ℝ,
        Complex.exp (-Complex.I * ((a t : ℝ) : ℂ)) =
          (Real.cos (a t) : ℂ) - (Real.sin (a t) : ℂ) * Complex.I := by
    intro t
    have hrew : -Complex.I * ((a t : ℝ) : ℂ) = ((-a t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hrew, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    ring
  have hint_eq :
      ∫ t in (0 : ℝ)..β, Complex.exp (-Complex.I * ((a t : ℝ) : ℂ)) =
        ((∫ t in (0 : ℝ)..β, Real.cos (a t) : ℝ) : ℂ) -
          ((∫ t in (0 : ℝ)..β, Real.sin (a t) : ℝ) : ℂ) * Complex.I := by
    simp only [hexp_eq]
    rw [intervalIntegral.integral_sub hcos_int hsin_int, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hre :
      (∫ t in (0 : ℝ)..β, Complex.exp (-Complex.I * ((a t : ℝ) : ℂ))).re =
        ∫ t in (0 : ℝ)..β, Real.cos (a t) := by
    rw [hint_eq]
    simp
  rw [← hre]
  exact Complex.re_le_norm _

/-- Errata counterexample on the paper's benchmark value $\beta_\Delta = 0.8257$ at
$\Delta = 5\% = 0.05$: on the genuine Fresnel integral carrier `fresnelGain`,
$G(0.8257) \ge \frac{1}{2}$ and therefore $G(0.8257) \ne 0.05$, confirming that
$\beta_\Delta = 0.8257$ is the root of the repaired equation $G(\beta_\Delta) = 1 - \Delta = 0.95$
rather than the printed equation $G(\beta_\Delta) = \Delta = 0.05$. -/
theorem errata_lemma3_benchmark_beta_ne_delta :
    (1 / 2 : ℝ) ≤ fresnelGain (8257 / 10000 : ℝ) ∧
      fresnelGain (8257 / 10000 : ℝ) ≠ (5 / 100 : ℝ) := by
  let β : ℝ := 8257 / 10000
  have hβ_pos : 0 < β := by positivity
  have hge : (1 / 2 : ℝ) ≤ fresnelGain β := by
    rw [fresnelGain_of_ne_zero (ne_of_gt hβ_pos), le_div_iff₀ hβ_pos]
    have hcos_ge :
        ∀ t ∈ Icc (0 : ℝ) β,
          1 - t ^ 2 ≤ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := le_trans ht.2 (by change (8257 / 10000 : ℝ) ≤ 1; norm_num)
      have htsq : t ^ 2 ≤ 1 := by
        calc t ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ ht0 ht1 2
          _ = 1 := one_pow 2
      have hpi : 0 < Real.pi := Real.pi_pos
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
      have harg0 : 0 ≤ (1 / 2 : ℝ) * Real.pi * t ^ 2 := by positivity
      have harg_le : (1 / 2 : ℝ) * Real.pi * t ^ 2 ≤ Real.pi / 2 := by nlinarith
      have hjordan := Real.one_sub_mul_le_cos harg0 harg_le
      have hcancel : 1 - 2 / Real.pi * ((1 / 2 : ℝ) * Real.pi * t ^ 2) = 1 - t ^ 2 := by
        field_simp
      rwa [hcancel] at hjordan
    have hint_poly : IntervalIntegrable (fun t : ℝ ↦ 1 - t ^ 2) volume 0 β :=
      (Continuous.intervalIntegrable (by fun_prop) 0 β)
    have hint_cont :
        IntervalIntegrable (fun t : ℝ ↦ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) volume 0 β :=
      (Continuous.intervalIntegrable (by fun_prop) 0 β)
    have hderiv :
        ∀ t ∈ uIcc (0 : ℝ) β,
          HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3) (1 - t ^ 2) t := by
      intro t _
      refine ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const (3 : ℝ))).congr_deriv ?_
      ring
    have hpoly_val : ∫ t in (0 : ℝ)..β, (1 - t ^ 2) = (β - β ^ 3 / 3) - (0 - 0 ^ 3 / 3) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_poly
    have hint_ge :
        (1 / 2 : ℝ) * β ≤ ∫ t in (0 : ℝ)..β, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
      calc (1 / 2 : ℝ) * β
          ≤ (β - β ^ 3 / 3) - (0 - 0 ^ 3 / 3) := by
            change (1 / 2 : ℝ) * (8257 / 10000 : ℝ) ≤
              ((8257 / 10000 : ℝ) - (8257 / 10000 : ℝ) ^ 3 / 3) - (0 - 0 ^ 3 / 3)
            norm_num
        _ = ∫ t in (0 : ℝ)..β, (1 - t ^ 2) := hpoly_val.symm
        _ ≤ ∫ t in (0 : ℝ)..β, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) :=
          intervalIntegral.integral_mono_on (le_of_lt hβ_pos) hint_poly hint_cont hcos_ge
    exact le_trans hint_ge real_cos_integral_le_norm_fresnel_integral
  refine ⟨hge, ?_⟩
  intro heq
  linarith

/-! ### Section IV-A: Sub-Array Antenna Count $P$ Design Criterion -/

/-- First sub-array sizing requirement: if $1 < M$, $0 < B$, $0 < f_c$, $0 < P$, and
$P \le \frac{4 f_c}{B}$, then every subcarrier $m < M$ lies inside the Dirichlet-sinc main lobe
$|\epsilon_m| \le \frac{2}{P}$ required by the optimal time-delay theorem. -/
theorem subarray_req1_main_lobe {M P : ℕ} (hM : 1 < M) (hP : 0 < P) {B f_c : ℝ}
    (hB : 0 < B) (hf_c : 0 < f_c) (hreq1 : (P : ℝ) ≤ 4 * f_c / B) :
    |B / (2 * f_c)| ≤ 2 / (P : ℝ) ∧
      ∀ m < M, |relFreqOffset f_c B M m| ≤ 2 / (P : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hB_bound : B / (2 * f_c) ≤ 2 / (P : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hP_pos]
    rw [le_div_iff₀ hB] at hreq1
    linarith
  have habs_B : |B / (2 * f_c)| ≤ 2 / (P : ℝ) := by
    rwa [abs_of_pos (by positivity)]
  refine ⟨habs_B, fun m hm ↦ ?_⟩
  exact le_trans (abs_relFreqOffset_le hM hm (le_of_lt hB) hf_c) hB_bound

/-- Sub-array effective Rayleigh distance identity for a $P$-antenna half-wavelength sub-array with
approximate aperture $P d = \frac{P \lambda_c}{2}$:
$R_{\mathrm{eff}}^{\mathrm{sub}} = \frac{1}{2} C_\Delta \cos^2\theta P^2 \lambda_c$. -/
theorem effectiveRayleighDistance_subarray (P : ℕ) {β_Δ θ lam_c : ℝ} (hlam : lam_c ≠ 0) :
    effectiveRayleighDistance β_Δ θ (approxAperture P (antennaSpacing lam_c)) lam_c =
      (1 / 2 : ℝ) * effectiveRayleighCoeff β_Δ * Real.cos θ ^ 2 * (P : ℝ) ^ 2 * lam_c := by
  unfold effectiveRayleighDistance
  rw [rayleighDistance_approxAperture P hlam]
  ring

/-- Second sub-array sizing requirement: if $0 < P$, $\beta_\Delta > 0$, $\lambda_c > 0$, and
$P \le \sqrt{\frac{2 \rho_l}{C_\Delta \lambda_c}}$, then for every user at distance $r \ge \rho_l$
and angle $\theta$, the user lies in the far-field region of each $P$-antenna sub-array:
$R_{\mathrm{eff}}^{\mathrm{sub}}(\theta) \le \rho_l \le r$. -/
theorem subarray_req2_far_field {P : ℕ} (hP : 0 < P) {β_Δ lam_c ρ_l r θ : ℝ}
    (hβ : 0 < β_Δ) (hlam : 0 < lam_c)
    (hreq2 : (P : ℝ) ≤ Real.sqrt (2 * ρ_l / (effectiveRayleighCoeff β_Δ * lam_c)))
    (hr : ρ_l ≤ r) :
    effectiveRayleighDistance β_Δ θ (approxAperture P (antennaSpacing lam_c)) lam_c ≤ ρ_l ∧
      effectiveRayleighDistance β_Δ θ (approxAperture P (antennaSpacing lam_c)) lam_c ≤ r := by
  have hC_pos : 0 < effectiveRayleighCoeff β_Δ := effectiveRayleighCoeff_pos (ne_of_gt hβ)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hP_nonneg : (0 : ℝ) ≤ (P : ℝ) := le_of_lt hP_pos
  have hρ_nonneg : 0 ≤ ρ_l := by
    by_contra hneg
    push Not at hneg
    have hquot_neg : 2 * ρ_l / (effectiveRayleighCoeff β_Δ * lam_c) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hsqrt_zero :
        Real.sqrt (2 * ρ_l / (effectiveRayleighCoeff β_Δ * lam_c)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_lt hquot_neg)
    linarith
  have hP_sq : (P : ℝ) ^ 2 ≤ 2 * ρ_l / (effectiveRayleighCoeff β_Δ * lam_c) := by
    have h1 := pow_le_pow_left₀ hP_nonneg hreq2 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hbound_ρ :
      (1 / 2 : ℝ) * effectiveRayleighCoeff β_Δ * (P : ℝ) ^ 2 * lam_c ≤ ρ_l := by
    rw [le_div_iff₀ (by positivity)] at hP_sq
    linarith
  have hsub_le_ρ :
      effectiveRayleighDistance β_Δ θ (approxAperture P (antennaSpacing lam_c)) lam_c ≤ ρ_l := by
    rw [effectiveRayleighDistance_subarray P (ne_of_gt hlam)]
    have hcos_sq : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    have h1 :
        (1 / 2 : ℝ) * effectiveRayleighCoeff β_Δ * Real.cos θ ^ 2 * (P : ℝ) ^ 2 * lam_c ≤
          (1 / 2 : ℝ) * effectiveRayleighCoeff β_Δ * 1 * (P : ℝ) ^ 2 * lam_c := by
      have : 0 ≤ (1 / 2 : ℝ) * effectiveRayleighCoeff β_Δ * (P : ℝ) ^ 2 * lam_c := by positivity
      nlinarith
    linarith
  exact ⟨hsub_le_ρ, le_trans hsub_le_ρ hr⟩

/-- Algebraic equivalence for the third sub-array sizing requirement: for $\xi_{\max} > 0$,
$1 - \gamma(B, f_c, P) \xi_{\max} \ge \delta$ if and only if
$\Xi_P\left(\frac{B}{2 f_c}\right) \ge 1 - \frac{3 (1 - \delta)}{\xi_{\max}}$. -/
theorem subarray_req3_gain_threshold_iff (P : ℕ) (B f_c δ : ℝ) {xi_max : ℝ} (hxi : 0 < xi_max) :
    δ ≤ 1 - widebandLoss B f_c P * xi_max ↔
      1 - 3 * (1 - δ) / xi_max ≤ dirichletSinc P (B / (2 * f_c)) := by
  rw [widebandLoss_def]
  constructor <;> intro h
  · rw [sub_le_comm, le_div_iff₀ hxi]
    linarith
  · rw [sub_le_comm, le_div_iff₀ hxi] at h
    linarith

/-- Third sub-array sizing requirement: if $0 < P \le P_\delta$,
$\left|\frac{B}{2 f_c}\right| \le \frac{2}{P_\delta}$, $\xi_{\max} > 0$,
$\Xi_{P_\delta}\left(\frac{B}{2 f_c}\right) \ge 1 - \frac{3 (1 - \delta)}{\xi_{\max}}$, and
$\xi(r, \theta, D) \le \xi_{\max}$, then the analytical average beamforming gain satisfies
$G(r, \theta) \ge \delta$. -/
theorem subarray_req3_gain_threshold {P P_δ : ℕ} (hP : 0 < P) (hPP : P ≤ P_δ)
    {B f_c δ xi_max r θ D : ℝ}
    (hB : |B / (2 * f_c)| ≤ 2 / (P_δ : ℝ)) (hxi_pos : 0 < xi_max)
    (hthresh : 1 - 3 * (1 - δ) / xi_max ≤ dirichletSinc P_δ (B / (2 * f_c)))
    (hxi_le : geometryLoss r θ D ≤ xi_max) :
    δ ≤ analyticalAverageGain B f_c P r θ D := by
  rw [analyticalAverageGain_def]
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hP_δ_pos : (0 : ℝ) < (P_δ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hP hPP)
  have hB_P : |B / (2 * f_c)| ≤ 2 / (P : ℝ) := by
    refine le_trans hB ?_
    exact div_le_div_of_nonneg_left (by norm_num) hP_pos (by exact_mod_cast hPP)
  have hγ_nonneg : 0 ≤ widebandLoss B f_c P := widebandLoss_nonneg hP hB_P
  have hγ_mono : widebandLoss B f_c P ≤ widebandLoss B f_c P_δ :=
    widebandLoss_le_of_le hP hPP hB
  have hP_δ_gain : δ ≤ 1 - widebandLoss B f_c P_δ * xi_max :=
    (subarray_req3_gain_threshold_iff P_δ B f_c δ hxi_pos).mpr hthresh
  have hprod1 : widebandLoss B f_c P * geometryLoss r θ D ≤ widebandLoss B f_c P * xi_max :=
    mul_le_mul_of_nonneg_left hxi_le hγ_nonneg
  have hprod2 : widebandLoss B f_c P * xi_max ≤ widebandLoss B f_c P_δ * xi_max :=
    mul_le_mul_of_nonneg_right hγ_mono (le_of_lt hxi_pos)
  linarith

/-- Combined sub-array antenna count design theorem: if $0 < P$ and
$P \le \min\left\{\frac{4 f_c}{B}, \sqrt{\frac{2 \rho_l}{C_\Delta \lambda_c}}, P_\delta\right\}$,
then all three design guarantees hold simultaneously across all subcarriers $m < M$ and user
locations $(r, \theta)$ with $r \ge \rho_l$ and $\xi(r, \theta, D) \le \xi_{\max}$. -/
theorem subarray_size_design_bound {M P P_δ : ℕ} (hM : 1 < M) (hP : 0 < P)
    {B f_c β_Δ lam_c ρ_l δ xi_max r θ D : ℝ}
    (hB : 0 < B) (hf_c : 0 < f_c) (hβ : 0 < β_Δ) (hlam : 0 < lam_c)
    (hP_bound :
      (P : ℝ) ≤
        min (4 * f_c / B)
          (min (Real.sqrt (2 * ρ_l / (effectiveRayleighCoeff β_Δ * lam_c))) (P_δ : ℝ)))
    (hB_Pδ : |B / (2 * f_c)| ≤ 2 / (P_δ : ℝ)) (hxi_pos : 0 < xi_max)
    (hthresh : 1 - 3 * (1 - δ) / xi_max ≤ dirichletSinc P_δ (B / (2 * f_c)))
    (hr : ρ_l ≤ r) (hxi_le : geometryLoss r θ D ≤ xi_max) :
    (∀ m < M, |relFreqOffset f_c B M m| ≤ 2 / (P : ℝ)) ∧
      effectiveRayleighDistance β_Δ θ (approxAperture P (antennaSpacing lam_c)) lam_c ≤ r ∧
      δ ≤ analyticalAverageGain B f_c P r θ D := by
  have h1 : (P : ℝ) ≤ 4 * f_c / B := le_trans hP_bound (min_le_left _ _)
  have h23 :
      (P : ℝ) ≤ min (Real.sqrt (2 * ρ_l / (effectiveRayleighCoeff β_Δ * lam_c))) (P_δ : ℝ) :=
    le_trans hP_bound (min_le_right _ _)
  have h2 : (P : ℝ) ≤ Real.sqrt (2 * ρ_l / (effectiveRayleighCoeff β_Δ * lam_c)) :=
    le_trans h23 (min_le_left _ _)
  have h3_real : (P : ℝ) ≤ (P_δ : ℝ) := le_trans h23 (min_le_right _ _)
  have h3 : P ≤ P_δ := Nat.cast_le.mp h3_real
  exact ⟨(subarray_req1_main_lobe hM hP hB hf_c h1).2,
    (subarray_req2_far_field hP hβ hlam h2 hr).2,
    subarray_req3_gain_threshold hP h3 hB_Pδ hxi_pos hthresh hxi_le⟩

/-! ### Section V-B: Multi-Carrier Average Achievable Rate and Ideal Rate Upper Bound -/

/-- Multi-carrier average achievable rate
$R = \frac{1}{M} \sum_{m=0}^{M-1} \log_2\left(1 +
\frac{P_m |g_m|^2 N}{\sigma^2} |\mathbf{a}(f_m) \mathbf{w}_m|^2\right)$. -/
noncomputable def achievableRate (M N : ℕ) (P_tx : Fin M → ℝ) (g : Fin M → ℂ) (σ_sq : ℝ)
    (a w : Fin M → Fin N → ℂ) : ℝ :=
  (M : ℝ)⁻¹ *
    ∑ m : Fin M,
      Real.logb 2
        (1 + (P_tx m * ‖g m‖ ^ 2 * (N : ℝ) / σ_sq) * ‖∑ n : Fin N, a m n * w m n‖ ^ 2)

theorem achievableRate_def (M N : ℕ) (P_tx : Fin M → ℝ) (g : Fin M → ℂ) (σ_sq : ℝ)
    (a w : Fin M → Fin N → ℂ) :
    achievableRate M N P_tx g σ_sq a w =
      (M : ℝ)⁻¹ *
        ∑ m : Fin M,
          Real.logb 2
            (1 + (P_tx m * ‖g m‖ ^ 2 * (N : ℝ) / σ_sq) * ‖∑ n : Fin N, a m n * w m n‖ ^ 2) := by
  rfl

/-- Ideal multi-carrier average rate upper bound
$R_{\mathrm{ideal}} = \frac{1}{M} \sum_{m=0}^{M-1}
\log_2\left(1 + \frac{P_m |g_m|^2 N}{\sigma^2}\right)$
corresponding to unit normalized array gain $|\mathbf{a}(f_m) \mathbf{w}_m| = 1$ across all
subcarriers. -/
noncomputable def idealRate (M N : ℕ) (P_tx : Fin M → ℝ) (g : Fin M → ℂ) (σ_sq : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, Real.logb 2 (1 + P_tx m * ‖g m‖ ^ 2 * (N : ℝ) / σ_sq)

theorem idealRate_def (M N : ℕ) (P_tx : Fin M → ℝ) (g : Fin M → ℂ) (σ_sq : ℝ) :
    idealRate M N P_tx g σ_sq =
      (M : ℝ)⁻¹ * ∑ m : Fin M, Real.logb 2 (1 + P_tx m * ‖g m‖ ^ 2 * (N : ℝ) / σ_sq) := by rfl

/-- Channel-to-array-response inner product norm identity: for $\mathbf{h}(f_m) = g_m \sqrt{N}
\mathbf{a}(f_m)$,
$|\mathbf{h}(f_m) \mathbf{w}_m|^2 = |g_m|^2 N |\mathbf{a}(f_m) \mathbf{w}_m|^2$. -/
theorem norm_channel_inner_sq_eq (N : ℕ) (g_m : ℂ) (a_m w_m : Fin N → ℂ) :
    ‖∑ n : Fin N, (g_m * (Real.sqrt N : ℂ) * a_m n) * w_m n‖ ^ 2 =
      ‖g_m‖ ^ 2 * (N : ℝ) * ‖∑ n : Fin N, a_m n * w_m n‖ ^ 2 := by
  have hfactor :
      ∑ n : Fin N, (g_m * (Real.sqrt N : ℂ) * a_m n) * w_m n =
        g_m * (Real.sqrt N : ℂ) * ∑ n : Fin N, a_m n * w_m n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hfactor, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg (N : ℝ)), mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Equivalence of the channel-form achievable rate
$\frac{1}{M} \sum_{m=0}^{M-1} \log_2\left(1 + \frac{P_m}{\sigma^2}
|\mathbf{h}(f_m) \mathbf{w}_m|^2\right)$ with `achievableRate`. -/
theorem achievableRate_eq_channel (M N : ℕ) (P_tx : Fin M → ℝ) (g : Fin M → ℂ) (σ_sq : ℝ)
    (a w : Fin M → Fin N → ℂ) :
    (M : ℝ)⁻¹ *
        ∑ m : Fin M,
          Real.logb 2
            (1 +
              (P_tx m / σ_sq) *
                ‖∑ n : Fin N, (g m * (Real.sqrt N : ℂ) * a m n) * w m n‖ ^ 2) =
      achievableRate M N P_tx g σ_sq a w := by
  unfold achievableRate
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [norm_channel_inner_sq_eq]
  congr 1
  ring

/-- The multi-carrier achievable rate is bounded above by `idealRate` whenever $\sigma^2 \ge 0$,
$P_m \ge 0$, and the normalized beamforming gain satisfies $|\mathbf{a}(f_m) \mathbf{w}_m| \le 1$
for all $m$. -/
theorem achievableRate_le_idealRate (M N : ℕ) (P_tx : Fin M → ℝ) (g : Fin M → ℂ) (σ_sq : ℝ)
    (a w : Fin M → Fin N → ℂ) (hσ : 0 ≤ σ_sq) (hP : ∀ m : Fin M, 0 ≤ P_tx m)
    (hgain : ∀ m : Fin M, ‖∑ n : Fin N, a m n * w m n‖ ≤ 1) :
    achievableRate M N P_tx g σ_sq a w ≤ idealRate M N P_tx g σ_sq := by
  unfold achievableRate idealRate
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg M))
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hsnr_nonneg : 0 ≤ P_tx m * ‖g m‖ ^ 2 * (N : ℝ) / σ_sq := by
    have := hP m
    positivity
  have hgain_sq : ‖∑ n : Fin N, a m n * w m n‖ ^ 2 ≤ 1 := by
    calc ‖∑ n : Fin N, a m n * w m n‖ ^ 2
        ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgain m) 2
      _ = 1 := one_pow 2
  have harg_le :
      1 + (P_tx m * ‖g m‖ ^ 2 * (N : ℝ) / σ_sq) * ‖∑ n : Fin N, a m n * w m n‖ ^ 2 ≤
        1 + P_tx m * ‖g m‖ ^ 2 * (N : ℝ) / σ_sq := by
    have hmul := mul_le_mul_of_nonneg_left hgain_sq hsnr_nonneg
    linarith
  have harg_pos :
      0 < 1 + (P_tx m * ‖g m‖ ^ 2 * (N : ℝ) / σ_sq) * ‖∑ n : Fin N, a m n * w m n‖ ^ 2 := by
    have : 0 ≤ (P_tx m * ‖g m‖ ^ 2 * (N : ℝ) / σ_sq) * ‖∑ n : Fin N, a m n * w m n‖ ^ 2 := by
      positivity
    linarith
  exact Real.logb_le_logb_of_le (by norm_num) harg_pos harg_le

/-- When $|\mathbf{a}(f_m) \mathbf{w}_m| = 1$ for every subcarrier $m$, the multi-carrier
achievable rate achieves the ideal rate upper bound `idealRate`. -/
theorem achievableRate_eq_idealRate (M N : ℕ) (P_tx : Fin M → ℝ) (g : Fin M → ℂ) (σ_sq : ℝ)
    (a w : Fin M → Fin N → ℂ) (hgain : ∀ m : Fin M, ‖∑ n : Fin N, a m n * w m n‖ = 1) :
    achievableRate M N P_tx g σ_sq a w = idealRate M N P_tx g σ_sq := by
  unfold achievableRate idealRate
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hgain m, one_pow, mul_one]

/-! ### Section V, Table I: Concrete THz ELAA Non-Vacuity and Parameter Consistency Witness -/

/-- Joint non-vacuity and parameter consistency verification for the paper's Table I THz ELAA
system configuration ($N = 256, K = 8, P = 32, M = 256, f_c = 100\text{ GHz}, B = 5\text{ GHz},
c = 3 \times 10^8\text{ m/s}, \lambda_c = 3\text{ mm}, d = 1.5\text{ mm},
[\rho_l, \rho_h] = [1\text{ m}, 100\text{ m}], \theta_h = \frac{\pi}{3},
\Delta = 0.05, \beta_\Delta = 0.8257$):
1. The sub-array partition satisfies $N = K P = 256$ with $0 < K$, $0 < P$, and $1 < M$.
2. The first sub-array requirement $P = 32 \le \frac{4 f_c}{B} = 80$ holds, so every subcarrier
   $m < 256$ satisfies $|\epsilon_m| \le \frac{2}{P} = \frac{1}{16}$.
3. The second sub-array requirement $P = 32 \le \sqrt{\frac{2 \rho_l}{C_\Delta \lambda_c}}$ holds,
   so every user distance $r \in [\rho_l, \rho_h] = [1, 100]$ lies in the far-field of every
   $32$-antenna sub-array ($R_{\mathrm{eff}}^{\mathrm{sub}}(\theta) \le \rho_l = 1 \le r$).
4. For the full $256$-antenna array of approximate aperture $D = N d = 0.384\text{ m}$, the
   classical Rayleigh distance is $R = 98.304\text{ m} \in [1, 100]$, the broadside effective
   Rayleigh distance satisfies $36\text{ m} < R_{\mathrm{eff}}(0) < 37\text{ m}$, and the
   simulation user at $r = 10\text{ m}$ lies strictly in the near-field of the full array
   ($10 < R_{\mathrm{eff}}(0)$), strictly in the outer geometry-loss domain
   ($D = 0.384 < 2 r = 20$), and strictly in the far-field of every sub-array
   ($R_{\mathrm{eff}}^{\mathrm{sub}}(\theta) < 10$). -/
theorem table1_thz_elaa_nonvacuity :
    let N : ℕ := 256
    let K : ℕ := 8
    let P : ℕ := 32
    let M : ℕ := 256
    let f_c : ℝ := 100e9
    let B : ℝ := 5e9
    let lam_c : ℝ := 3e-3
    let d : ℝ := antennaSpacing lam_c
    let D : ℝ := approxAperture N d
    let ρ_l : ℝ := 1
    let ρ_h : ℝ := 100
    let β_Δ : ℝ := 8257 / 10000
    K * P = N ∧
      (P : ℝ) ≤ 4 * f_c / B ∧
      (∀ m < M, |relFreqOffset f_c B M m| ≤ 2 / (P : ℝ)) ∧
      (P : ℝ) ≤ Real.sqrt (2 * ρ_l / (effectiveRayleighCoeff β_Δ * lam_c)) ∧
      (∀ r θ : ℝ,
        ρ_l ≤ r →
          effectiveRayleighDistance β_Δ θ (approxAperture P d) lam_c ≤ r) ∧
      D = 384 / 1000 ∧
      rayleighDistance D lam_c = 98304 / 1000 ∧
      ρ_l ≤ rayleighDistance D lam_c ∧
      rayleighDistance D lam_c ≤ ρ_h ∧
      36 < effectiveRayleighDistance β_Δ 0 D lam_c ∧
      effectiveRayleighDistance β_Δ 0 D lam_c < 37 ∧
      D < 2 * (10 : ℝ) ∧
      (10 : ℝ) < effectiveRayleighDistance β_Δ 0 D lam_c ∧
      (∀ θ : ℝ,
        effectiveRayleighDistance β_Δ θ (approxAperture P d) lam_c < (10 : ℝ)) := by
  dsimp only
  have hreq1 : ((32 : ℕ) : ℝ) ≤ 4 * (100e9 : ℝ) / (5e9 : ℝ) := by norm_num
  have hmain_lobe :
      ∀ m < 256, |relFreqOffset (100e9 : ℝ) (5e9 : ℝ) 256 m| ≤ 2 / ((32 : ℕ) : ℝ) :=
    (subarray_req1_main_lobe (by decide) (by decide) (by norm_num) (by norm_num) hreq1).2
  have hreq2 :
      ((32 : ℕ) : ℝ) ≤
        Real.sqrt (2 * (1 : ℝ) / (effectiveRayleighCoeff (8257 / 10000 : ℝ) * (3e-3 : ℝ))) := by
    rw [Real.le_sqrt (by norm_num) (by unfold effectiveRayleighCoeff; positivity)]
    unfold effectiveRayleighCoeff
    norm_num
  have hfar :
      ∀ r θ : ℝ,
        (1 : ℝ) ≤ r →
          effectiveRayleighDistance (8257 / 10000 : ℝ) θ
            (approxAperture 32 (antennaSpacing (3e-3 : ℝ))) (3e-3 : ℝ) ≤ r :=
    fun r θ hr ↦
      (subarray_req2_far_field (by decide) (by norm_num) (by norm_num) hreq2 hr).2
  have hsub_lt_ten :
      ∀ θ : ℝ,
        effectiveRayleighDistance (8257 / 10000 : ℝ) θ
          (approxAperture 32 (antennaSpacing (3e-3 : ℝ))) (3e-3 : ℝ) < (10 : ℝ) := by
    intro θ
    have hle1 := hfar (1 : ℝ) θ (le_refl (1 : ℝ))
    linarith
  refine ⟨by decide, hreq1, hmain_lobe, hreq2, hfar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsub_lt_ten⟩
  · rw [approxAperture_def, antennaSpacing_def]
    norm_num
  · rw [rayleighDistance_def, approxAperture_def, antennaSpacing_def]
    norm_num
  · rw [rayleighDistance_def, approxAperture_def, antennaSpacing_def]
    norm_num
  · rw [rayleighDistance_def, approxAperture_def, antennaSpacing_def]
    norm_num
  · rw [effectiveRayleighDistance_def, effectiveRayleighCoeff_def, rayleighDistance_def,
      approxAperture_def, antennaSpacing_def, Real.cos_zero]
    norm_num
  · rw [effectiveRayleighDistance_def, effectiveRayleighCoeff_def, rayleighDistance_def,
      approxAperture_def, antennaSpacing_def, Real.cos_zero]
    norm_num
  · rw [approxAperture_def, antennaSpacing_def]
    norm_num
  · rw [effectiveRayleighDistance_def, effectiveRayleighCoeff_def, rayleighDistance_def,
      approxAperture_def, antennaSpacing_def, Real.cos_zero]
    norm_num

end Papers.arxiv_2109_10054
