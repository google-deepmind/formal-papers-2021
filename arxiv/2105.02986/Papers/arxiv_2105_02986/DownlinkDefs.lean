module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayan Al-Nahhas, Mohanad Obeed, Anas
   Chaaban, Md. Jahangir Hossain, "RIS-Aided Cell-Free Massive MIMO: Performance Analysis and
   Competitiveness", arXiv:2105.02986 (v2), https://arxiv.org/abs/2105.02986. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02986.JointChannelLaw

/-!
# Downlink Conjugate Beamforming Signal Model, Rate Functionals, and Metrics

This module defines the Section IV downlink conjugate-beamforming signal model, the
use-and-then-forget signal-plus-effective-noise decomposition, the achievable-rate functional, the
closed-form downlink rate expressions (both for the exact cascaded RIS model with cross-AP spatial
correlation and for the spatially uncorrelated / independent-channel specialization), and the
Section V large-scale fading, sum-rate, minimum-rate, per-user throughput, and coherent side-CSI
ergodic-rate functionals of `arXiv:2105.02986v2`, together with their deterministic algebraic and
RIS phase-invariance identities under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.02986».downlinkTransmitSignal`,
  `Papers.«arxiv-2105.02986».downlinkReceivedSignal`,
  `Papers.«arxiv-2105.02986».downlinkReceivedSignal_eq_doubleSum`:
  conjugate-beamforming AP transmit signal $x_m$ and user received signal $r_k$.
* `Papers.«arxiv-2105.02986».desiredSignalGain`,
  `Papers.«arxiv-2105.02986».beamformingUncertainty`,
  `Papers.«arxiv-2105.02986».multiUserInterference`,
  `Papers.«arxiv-2105.02986».effectiveNoise`,
  `Papers.«arxiv-2105.02986».effectiveNoiseVar`,
  `Papers.«arxiv-2105.02986».downlinkReceivedSignal_eq_decomp`,
  `Papers.«arxiv-2105.02986».downlinkReceivedSignal_eq_desired_add_effectiveNoise`,
  `Papers.«arxiv-2105.02986».effectiveNoise_eq_decomp`:
  deterministic signal gain $\mathcal{D}_k$, beamforming gain uncertainty $\mathcal{B}_k$,
  inter-user interference $\mathcal{U}_{kk'}$, effective noise $E_k$, centered variance
  $\mathrm{Var}(E_k)$, and exact decomposition identities.
* `Papers.«arxiv-2105.02986».achievableRate`,
  `Papers.«arxiv-2105.02986».crossApRatePenalty`,
  `Papers.«arxiv-2105.02986».closedFormRateCascaded`,
  `Papers.«arxiv-2105.02986».closedFormRateUncorrelated`,
  `Papers.«arxiv-2105.02986».closedFormRateCascaded_eq_closedFormRateUncorrelated_of_cov_eq_zero`,
  `Papers.«arxiv-2105.02986».closedFormRateCascaded_indep_of_phase`,
  `Papers.«arxiv-2105.02986».closedFormRateUncorrelated_indep_of_phase`:
  achievable rate $R_k = \log_2(1 + \|\mathcal{D}_k\|^2 / \mathrm{Var}(E_k))$, exact cascaded and
  spatially uncorrelated closed-form rate expressions, reduction when $c_{m,m',k} = 0$ ($m \ne m'$),
  and invariance under unit-amplitude RIS phase shifts.
* `Papers.«arxiv-2105.02986».largeScaleFading`, `Papers.«arxiv-2105.02986».sumRate`,
  `Papers.«arxiv-2105.02986».minUserRate`, `Papers.«arxiv-2105.02986».perUserThroughput`,
  `Papers.«arxiv-2105.02986».coherentErgodicRate`:
  Section V large-scale fading, sum-rate, minimum-rate, per-user net throughput, and coherent
  imperfect-CSI ergodic-rate metrics.

## Source correspondence

* Section IV (`ICC_B_arxiv.tex`, lines 122–168, Eqs. (9)–(12), Theorem 1):
  `downlinkTransmitSignal`, `downlinkReceivedSignal`, `desiredSignalGain`,
  `beamformingUncertainty`, `multiUserInterference`, `effectiveNoise`, `effectiveNoiseVar`,
  `achievableRate`, `crossApRatePenalty`, `closedFormRateCascaded`, `closedFormRateUncorrelated`,
  `closedFormRateCascaded_indep_of_phase`, `closedFormRateUncorrelated_indep_of_phase`.
* Section V (`ICC_B_arxiv.tex`, lines 179–251, Eqs. (14)–(15)):
  `largeScaleFading`, `sumRate`, `minUserRate`, `perUserThroughput`,
  `coherentErgodicRate`.

## Formalization notes

In Theorem 1 (Eq. (12)), shared user-to-RIS Rayleigh fading links induce cross-AP channel
covariance $c_{m,m',k}$ ($m \ne m'$), which contributes `crossApRatePenalty` in
`closedFormRateCascaded` and vanishes in `closedFormRateUncorrelated` when $c_{m,m',k} = 0$; see
`README.md#formalization-notes`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### Section IV: Downlink conjugate-beamforming signal and decomposition -/

/-- Conjugate-beamforming downlink transmit signal
$x_m(\omega) = \sqrt{p_d} \sum_{k=1}^K \eta_{m,k}^{1/2} \hat{g}_{m,k}^*(\omega) s_k(\omega)$
at access point $m$. -/
noncomputable def downlinkTransmitSignal {Ω : Type*} {M K : ℕ} (pd : ℝ)
    (η : Fin M → Fin K → ℝ) (gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (m : Fin M) (ω : Ω) : ℂ :=
  (Real.sqrt pd : ℂ) * ∑ k : Fin K, (Real.sqrt (η m k) : ℂ) * star (gHat m k ω) * s k ω

theorem downlinkTransmitSignal_def {Ω : Type*} {M K : ℕ} :
    downlinkTransmitSignal (Ω := Ω) (M := M) (K := K) =
      fun pd η gHat s m ω ↦
        (Real.sqrt pd : ℂ) * ∑ k : Fin K, (Real.sqrt (η m k) : ℂ) * star (gHat m k ω) * s k ω := by
  rfl

@[simp, grind =]
theorem downlinkTransmitSignal_apply {Ω : Type*} {M K : ℕ} (pd : ℝ)
    (η : Fin M → Fin K → ℝ) (gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (m : Fin M) (ω : Ω) :
    downlinkTransmitSignal pd η gHat s m ω =
      (Real.sqrt pd : ℂ) * ∑ k : Fin K, (Real.sqrt (η m k) : ℂ) * star (gHat m k ω) * s k ω := by
  rfl

/-- Received downlink signal $r_k(\omega) = \sum_{m=1}^M g_{m,k}(\omega) x_m(\omega) + n_k(\omega)$
at user $k$. -/
noncomputable def downlinkReceivedSignal {Ω : Type*} {M K : ℕ} (pd : ℝ)
    (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) : ℂ :=
  (∑ m : Fin M, g m k ω * downlinkTransmitSignal pd η gHat s m ω) + n k ω

theorem downlinkReceivedSignal_def {Ω : Type*} {M K : ℕ} :
    downlinkReceivedSignal (Ω := Ω) (M := M) (K := K) =
      fun pd η g gHat s n k ω ↦
        (∑ m : Fin M, g m k ω * downlinkTransmitSignal pd η gHat s m ω) + n k ω := by
  rfl

@[simp, grind =]
theorem downlinkReceivedSignal_apply {Ω : Type*} {M K : ℕ} (pd : ℝ)
    (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) :
    downlinkReceivedSignal pd η g gHat s n k ω =
      (∑ m : Fin M, g m k ω * downlinkTransmitSignal pd η gHat s m ω) + n k ω := by
  rfl

/-- Bilinear double-sum expansion
$r_k(\omega) = \sqrt{p_d} \sum_{m=1}^M \sum_{k'=1}^K \eta_{m,k'}^{1/2} g_{m,k}(\omega)
\hat{g}_{m,k'}^*(\omega) s_{k'}(\omega) + n_k(\omega)$ of `downlinkReceivedSignal`. -/
theorem downlinkReceivedSignal_eq_doubleSum {Ω : Type*} {M K : ℕ} (pd : ℝ)
    (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) :
    downlinkReceivedSignal pd η g gHat s n k ω =
      (Real.sqrt pd : ℂ) *
        (∑ m : Fin M, ∑ k' : Fin K,
          (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω) * s k' ω) + n k ω := by
  rw [downlinkReceivedSignal_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [downlinkTransmitSignal_apply, mul_left_comm (g m k ω) (Real.sqrt pd : ℂ),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k' _ ↦ by ring

/-- Deterministic desired signal strength
$\mathcal{D}_k = \sqrt{p_d}\,\mathbb{E}\!\left[\sum_{m=1}^M \eta_{m,k}^{1/2} g_{m,k}
\hat{g}_{m,k}^*\right]$ at user $k$. -/
noncomputable def desiredSignalGain {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ) (k : Fin K) : ℂ :=
  (Real.sqrt pd : ℂ) *
    ∫ ω, (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) ∂P

theorem desiredSignalGain_def {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} :
    desiredSignalGain (Ω := Ω) (M := M) (K := K) =
      fun P pd η g gHat k ↦
        (Real.sqrt pd : ℂ) *
          ∫ ω, (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) ∂P := by
  rfl

@[simp, grind =]
theorem desiredSignalGain_apply {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ) (k : Fin K) :
    desiredSignalGain P pd η g gHat k =
      (Real.sqrt pd : ℂ) *
        ∫ ω, (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) ∂P := by
  rfl

/-- Beamforming gain uncertainty
$\mathcal{B}_k(\omega) = \sqrt{p_d}\left(\sum_{m=1}^M \eta_{m,k}^{1/2} g_{m,k}(\omega)
\hat{g}_{m,k}^*(\omega) - \mathbb{E}\!\left[\sum_{m=1}^M \eta_{m,k}^{1/2} g_{m,k}
\hat{g}_{m,k}^*\right]\right)$ at user $k$. -/
noncomputable def beamformingUncertainty {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (k : Fin K) (ω : Ω) : ℂ :=
  (Real.sqrt pd : ℂ) *
    ((∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) -
      ∫ ω', (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω' * star (gHat m k ω')) ∂P)

theorem beamformingUncertainty_def {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} :
    beamformingUncertainty (Ω := Ω) (M := M) (K := K) =
      fun P pd η g gHat k ω ↦
        (Real.sqrt pd : ℂ) *
          ((∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) -
            ∫ ω', (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω' * star (gHat m k ω')) ∂P) := by
  rfl

@[simp, grind =]
theorem beamformingUncertainty_apply {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (k : Fin K) (ω : Ω) :
    beamformingUncertainty P pd η g gHat k ω =
      (Real.sqrt pd : ℂ) *
        ((∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) -
          ∫ ω', (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω' * star (gHat m k ω')) ∂P) := by
  rfl

/-- Multi-user interference coefficient
$\mathcal{U}_{kk'}(\omega) = \sqrt{p_d} \sum_{m=1}^M \eta_{m,k'}^{1/2} g_{m,k}(\omega)
\hat{g}_{m,k'}^*(\omega)$ from user $k'$'s beam at user $k$. -/
noncomputable def multiUserInterference {Ω : Type*} {M K : ℕ} (pd : ℝ)
    (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (k k' : Fin K) (ω : Ω) : ℂ :=
  (Real.sqrt pd : ℂ) * ∑ m : Fin M, (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω)

theorem multiUserInterference_def {Ω : Type*} {M K : ℕ} :
    multiUserInterference (Ω := Ω) (M := M) (K := K) =
      fun pd η g gHat k k' ω ↦
        (Real.sqrt pd : ℂ) *
          ∑ m : Fin M, (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω) := by
  rfl

@[simp, grind =]
theorem multiUserInterference_apply {Ω : Type*} {M K : ℕ} (pd : ℝ)
    (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (k k' : Fin K) (ω : Ω) :
    multiUserInterference pd η g gHat k k' ω =
      (Real.sqrt pd : ℂ) *
        ∑ m : Fin M, (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω) := by
  rfl

/-- Effective additive noise
$E_k(\omega) = \left(\sqrt{p_d} \sum_{m=1}^M \sum_{k'=1}^K \eta_{m,k'}^{1/2} g_{m,k}(\omega)
\hat{g}_{m,k'}^*(\omega) s_{k'}(\omega) + n_k(\omega)\right) - \mathcal{D}_k s_k(\omega)$
at user $k$. -/
noncomputable def effectiveNoise {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) : ℂ :=
  ((Real.sqrt pd : ℂ) *
      (∑ m : Fin M, ∑ k' : Fin K,
        (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω) * s k' ω) + n k ω) -
    desiredSignalGain P pd η g gHat k * s k ω

theorem effectiveNoise_def {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} :
    effectiveNoise (Ω := Ω) (M := M) (K := K) =
      fun P pd η g gHat s n k ω ↦
        ((Real.sqrt pd : ℂ) *
            (∑ m : Fin M, ∑ k' : Fin K,
              (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω) * s k' ω) + n k ω) -
          desiredSignalGain P pd η g gHat k * s k ω := by
  rfl

@[simp, grind =]
theorem effectiveNoise_apply {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) :
    effectiveNoise P pd η g gHat s n k ω =
      ((Real.sqrt pd : ℂ) *
          (∑ m : Fin M, ∑ k' : Fin K,
            (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω) * s k' ω) + n k ω) -
        desiredSignalGain P pd η g gHat k * s k ω := by
  rfl

/-- Centered variance $\mathrm{Var}(E_k) = \int \|E_k(\omega) - \int E_k\,dP\|^2\,dP$ of the
effective downlink noise $E_k$. -/
noncomputable def effectiveNoiseVar {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) : ℝ :=
  ∫ ω, ‖effectiveNoise P pd η g gHat s n k ω -
    ∫ ω', effectiveNoise P pd η g gHat s n k ω' ∂P‖ ^ 2 ∂P

theorem effectiveNoiseVar_def {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} :
    effectiveNoiseVar (Ω := Ω) (M := M) (K := K) =
      fun P pd η g gHat s n k ↦
        ∫ ω, ‖effectiveNoise P pd η g gHat s n k ω -
          ∫ ω', effectiveNoise P pd η g gHat s n k ω' ∂P‖ ^ 2 ∂P := by
  rfl

@[simp, grind =]
theorem effectiveNoiseVar_apply {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) :
    effectiveNoiseVar P pd η g gHat s n k =
      ∫ ω, ‖effectiveNoise P pd η g gHat s n k ω -
        ∫ ω', effectiveNoise P pd η g gHat s n k ω' ∂P‖ ^ 2 ∂P := by
  rfl

/-- Pointwise signal-plus-effective-noise identity $r_k(\omega) = \mathcal{D}_k s_k(\omega) +
E_k(\omega)$. -/
theorem downlinkReceivedSignal_eq_desired_add_effectiveNoise {Ω : Type*} [MeasurableSpace Ω]
    {M K : ℕ} (P : Measure Ω) (pd : ℝ) (η : Fin M → Fin K → ℝ)
    (g gHat : Fin M → Fin K → Ω → ℂ) (s : Fin K → Ω → ℂ)
    (n : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) :
    downlinkReceivedSignal pd η g gHat s n k ω =
      desiredSignalGain P pd η g gHat k * s k ω +
        effectiveNoise P pd η g gHat s n k ω := by
  rw [downlinkReceivedSignal_eq_doubleSum, effectiveNoise_apply]
  ring

/-- Pointwise decomposition
$E_k(\omega) = \mathcal{B}_k(\omega) s_k(\omega) + \sum_{k' \ne k} \mathcal{U}_{kk'}(\omega)
s_{k'}(\omega) + n_k(\omega)$ of `effectiveNoise`. -/
theorem effectiveNoise_eq_decomp {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) :
    effectiveNoise P pd η g gHat s n k ω =
      beamformingUncertainty P pd η g gHat k ω * s k ω +
        (∑ k' ∈ Finset.univ.erase k, multiUserInterference pd η g gHat k k' ω * s k' ω) +
        n k ω := by
  rw [effectiveNoise_apply, Finset.sum_comm]
  have hsum :
      (Real.sqrt pd : ℂ) *
        (∑ k' : Fin K, ∑ m : Fin M,
          (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω) * s k' ω) =
        ∑ k' : Fin K, multiUserInterference pd η g gHat k k' ω * s k' ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [multiUserInterference_apply, mul_assoc, Finset.sum_mul]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hdiag :
      multiUserInterference pd η g gHat k k ω * s k ω -
          desiredSignalGain P pd η g gHat k * s k ω =
        beamformingUncertainty P pd η g gHat k ω * s k ω := by
    rw [multiUserInterference_apply, desiredSignalGain_apply, beamformingUncertainty_apply]
    ring
  linear_combination hdiag

/-- Pointwise use-and-then-forget decomposition
$r_k(\omega) = \mathcal{D}_k s_k(\omega) + \mathcal{B}_k(\omega) s_k(\omega) + \sum_{k' \ne k}
\mathcal{U}_{kk'}(\omega) s_{k'}(\omega) + n_k(\omega)$ of `downlinkReceivedSignal`. -/
theorem downlinkReceivedSignal_eq_decomp {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) :
    downlinkReceivedSignal pd η g gHat s n k ω =
      desiredSignalGain P pd η g gHat k * s k ω +
        beamformingUncertainty P pd η g gHat k ω * s k ω +
        (∑ k' ∈ Finset.univ.erase k, multiUserInterference pd η g gHat k k' ω * s k' ω) +
        n k ω := by
  rw [downlinkReceivedSignal_eq_desired_add_effectiveNoise P, effectiveNoise_eq_decomp]
  ring

/-! ### Achievable rate, closed-form expressions, and Section V metrics -/

/-- Downlink achievable rate
$R_k = \log_2\!\left(1 + \frac{\|\mathcal{D}_k\|^2}{\mathrm{Var}(E_k)}\right)$ in bits per
channel use for user $k$. -/
noncomputable def achievableRate {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) : ℝ :=
  Real.logb 2
    (1 + ‖desiredSignalGain P pd η g gHat k‖ ^ 2 / effectiveNoiseVar P pd η g gHat s n k)

theorem achievableRate_def {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} :
    achievableRate (Ω := Ω) (M := M) (K := K) =
      fun P pd η g gHat s n k ↦
        Real.logb 2
          (1 + ‖desiredSignalGain P pd η g gHat k‖ ^ 2 /
            effectiveNoiseVar P pd η g gHat s n k) := by
  rfl

@[simp, grind =]
theorem achievableRate_apply {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (s : Fin K → Ω → ℂ) (n : Fin K → Ω → ℂ) (k : Fin K) :
    achievableRate P pd η g gHat s n k =
      Real.logb 2
        (1 + ‖desiredSignalGain P pd η g gHat k‖ ^ 2 /
          effectiveNoiseVar P pd η g gHat s n k) := by
  rfl

/-- Cross-AP RIS spatial-correlation variance contribution
$p_d \sum_{k'=1}^K \sum_{m=1}^M \sum_{m' \ne m} \tau_c p_c \eta_{m,k'}^{1/2} \eta_{m',k'}^{1/2}
w_{m,k'} w_{m',k'} \mathrm{Re}(c_{m,m',k} \overline{c_{m,m',k'}})$ in $\mathrm{Var}(E_k)$ for the
exact cascaded RIS channel model. -/
noncomputable def crossApRatePenalty {M K S N : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (k : Fin K) : ℝ :=
  let ρ : Fin M → Fin K → ℝ := fun m k' ↦ totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')
  let c : Fin M → Fin M → Fin K → ℂ := totalChannelCov β₂ h₁ Θ βd
  pd * ∑ k' : Fin K, ∑ m : Fin M, ∑ m' ∈ Finset.univ.erase m,
    (τc : ℝ) * pc * Real.sqrt (η m k') * Real.sqrt (η m' k') *
      mmseWeight τc pc (ρ m k') * mmseWeight τc pc (ρ m' k') *
      (c m m' k * star (c m m' k')).re

theorem crossApRatePenalty_def {M K S N : ℕ} :
    crossApRatePenalty (M := M) (K := K) (S := S) (N := N) =
      fun (τc : ℕ) (pc pd : ℝ) η β₂ h₁ Θ βd k ↦
        let ρ : Fin M → Fin K → ℝ :=
          fun m k' ↦ totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')
        let c : Fin M → Fin M → Fin K → ℂ := totalChannelCov β₂ h₁ Θ βd
        pd * ∑ k' : Fin K, ∑ m : Fin M, ∑ m' ∈ Finset.univ.erase m,
          (τc : ℝ) * pc * Real.sqrt (η m k') * Real.sqrt (η m' k') *
            mmseWeight τc pc (ρ m k') * mmseWeight τc pc (ρ m' k') *
            (c m m' k * star (c m m' k')).re := by
  rfl

@[simp, grind =]
theorem crossApRatePenalty_apply {M K S N : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (k : Fin K) :
    crossApRatePenalty τc pc pd η β₂ h₁ Θ βd k =
      pd * ∑ k' : Fin K, ∑ m : Fin M, ∑ m' ∈ Finset.univ.erase m,
        (τc : ℝ) * pc * Real.sqrt (η m k') * Real.sqrt (η m' k') *
          mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) *
          mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m') Θ (βd m' k')) *
          (totalChannelCov β₂ h₁ Θ βd m m' k *
            star (totalChannelCov β₂ h₁ Θ βd m m' k')).re := by
  rfl

/-- Exact closed-form achievable rate of user $k$ in the Section II cascaded RIS-CF-mMIMO channel
model, accounting for both diagonal variance terms and cross-AP RIS spatial correlation. -/
noncomputable def closedFormRateCascaded {M K S N : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (k : Fin K) : ℝ :=
  let ρ : Fin M → Fin K → ℝ := fun m k' ↦ totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')
  let γ : Fin M → Fin K → ℝ := fun m k' ↦ mmseEstimateVar τc pc (ρ m k')
  Real.logb 2
    (1 + pd * (∑ m : Fin M, Real.sqrt (η m k) * γ m k) ^ 2 /
      (pd * (∑ k' : Fin K, ∑ m : Fin M, η m k' * γ m k' * ρ m k) +
        crossApRatePenalty τc pc pd η β₂ h₁ Θ βd k + 1))

theorem closedFormRateCascaded_def {M K S N : ℕ} :
    closedFormRateCascaded (M := M) (K := K) (S := S) (N := N) =
      fun (τc : ℕ) (pc pd : ℝ) η β₂ h₁ Θ βd k ↦
        let ρ : Fin M → Fin K → ℝ :=
          fun m k' ↦ totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')
        let γ : Fin M → Fin K → ℝ := fun m k' ↦ mmseEstimateVar τc pc (ρ m k')
        Real.logb 2
          (1 + pd * (∑ m : Fin M, Real.sqrt (η m k) * γ m k) ^ 2 /
            (pd * (∑ k' : Fin K, ∑ m : Fin M, η m k' * γ m k' * ρ m k) +
              crossApRatePenalty τc pc pd η β₂ h₁ Θ βd k + 1)) := by
  rfl

@[simp, grind =]
theorem closedFormRateCascaded_apply {M K S N : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (k : Fin K) :
    closedFormRateCascaded τc pc pd η β₂ h₁ Θ βd k =
      Real.logb 2
        (1 + pd *
          (∑ m : Fin M, Real.sqrt (η m k) *
            mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k))) ^ 2 /
          (pd * (∑ k' : Fin K, ∑ m : Fin M,
            η m k' *
              mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) *
              totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) +
            crossApRatePenalty τc pc pd η β₂ h₁ Θ βd k + 1)) := by
  rfl

/-- Closed-form achievable rate expression
$\log_2\!\left(1 + \frac{p_d (\sum_{m=1}^M \eta_{m,k}^{1/2} \gamma_{m,k})^2}
{p_d \sum_{k'=1}^K \sum_{m=1}^M \eta_{m,k'} \gamma_{m,k'} \rho_{m,k} + 1}\right)$
for channels with vanishing cross-AP covariance ($c_{m,m',k} = 0$ for $m \ne m'$). -/
noncomputable def closedFormRateUncorrelated {M K : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η ρ : Fin M → Fin K → ℝ) (k : Fin K) : ℝ :=
  let γ : Fin M → Fin K → ℝ := fun m k' ↦ mmseEstimateVar τc pc (ρ m k')
  Real.logb 2
    (1 + pd * (∑ m : Fin M, Real.sqrt (η m k) * γ m k) ^ 2 /
      (pd * (∑ k' : Fin K, ∑ m : Fin M, η m k' * γ m k' * ρ m k) + 1))

theorem closedFormRateUncorrelated_def {M K : ℕ} :
    closedFormRateUncorrelated (M := M) (K := K) =
      fun (τc : ℕ) (pc pd : ℝ) η ρ k ↦
        let γ : Fin M → Fin K → ℝ := fun m k' ↦ mmseEstimateVar τc pc (ρ m k')
        Real.logb 2
          (1 + pd * (∑ m : Fin M, Real.sqrt (η m k) * γ m k) ^ 2 /
            (pd * (∑ k' : Fin K, ∑ m : Fin M, η m k' * γ m k' * ρ m k) + 1)) := by
  rfl

@[simp, grind =]
theorem closedFormRateUncorrelated_apply {M K : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η ρ : Fin M → Fin K → ℝ) (k : Fin K) :
    closedFormRateUncorrelated τc pc pd η ρ k =
      Real.logb 2
        (1 + pd * (∑ m : Fin M, Real.sqrt (η m k) * mmseEstimateVar τc pc (ρ m k)) ^ 2 /
          (pd * (∑ k' : Fin K, ∑ m : Fin M,
            η m k' * mmseEstimateVar τc pc (ρ m k') * ρ m k) + 1)) := by
  rfl

/-- When all distinct-AP channel covariances $c_{m,m',k}$ vanish ($m \ne m'$),
`crossApRatePenalty` vanishes identically. -/
theorem crossApRatePenalty_eq_zero_of_cov_eq_zero {M K S N : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (k : Fin K)
    (hcov0 : ∀ m m', m ≠ m' → totalChannelCov β₂ h₁ Θ βd m m' k = 0) :
    crossApRatePenalty τc pc pd η β₂ h₁ Θ βd k = 0 := by
  rw [crossApRatePenalty_apply]
  rw [Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun m _ ↦
    Finset.sum_eq_zero fun m' hm' ↦ ?_, mul_zero]
  rw [hcov0 m m' (Finset.ne_of_mem_erase hm').symm, zero_mul, Complex.zero_re, mul_zero]

/-- When all distinct-AP channel covariances $c_{m,m',k}$ vanish ($m \ne m'$),
`closedFormRateCascaded` reduces identically to `closedFormRateUncorrelated`. -/
theorem closedFormRateCascaded_eq_closedFormRateUncorrelated_of_cov_eq_zero
    {M K S N : ℕ} (τc : ℕ) (pc pd : ℝ) (η : Fin M → Fin K → ℝ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) (k : Fin K)
    (hcov0 : ∀ m m', m ≠ m' → totalChannelCov β₂ h₁ Θ βd m m' k = 0) :
    closedFormRateCascaded τc pc pd η β₂ h₁ Θ βd k =
      closedFormRateUncorrelated τc pc pd η
        (fun m k' ↦ totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) k := by
  rw [closedFormRateCascaded_apply, closedFormRateUncorrelated_apply,
    crossApRatePenalty_eq_zero_of_cov_eq_zero τc pc pd η β₂ h₁ Θ βd k hcov0, add_zero]

/-- Under unit RIS reflection amplitudes $\alpha_n = 1$, `crossApRatePenalty` is completely
independent of the RIS phase shifts $\theta$. -/
theorem crossApRatePenalty_indep_of_phase {M K S N : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    (θ : Fin N → ℝ) (βd : Fin M → Fin K → ℝ) (k : Fin K) :
    crossApRatePenalty τc pc pd η β₂ h₁ (risPhaseShiftMatrix α θ) βd k =
      crossApRatePenalty τc pc pd η β₂ h₁ 1 βd k := by
  simp only [crossApRatePenalty_apply, totalChannelVar_indep_of_phase _ _ hα θ,
    totalChannelCov_indep_of_phase _ _ hα θ]

/-- Under unit RIS reflection amplitudes $\alpha_n = 1$, the exact cascaded closed-form rate
`closedFormRateCascaded` is completely independent of the RIS phase shifts $\theta$. -/
theorem closedFormRateCascaded_indep_of_phase {M K S N : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    (θ : Fin N → ℝ) (βd : Fin M → Fin K → ℝ) (k : Fin K) :
    closedFormRateCascaded τc pc pd η β₂ h₁ (risPhaseShiftMatrix α θ) βd k =
      closedFormRateCascaded τc pc pd η β₂ h₁ 1 βd k := by
  simp only [closedFormRateCascaded_apply, totalChannelVar_indep_of_phase _ _ hα θ,
    crossApRatePenalty_indep_of_phase _ _ _ _ _ _ hα θ]

/-- Under unit RIS reflection amplitudes $\alpha_n = 1$, the uncorrelated closed-form rate
`closedFormRateUncorrelated` evaluated on `totalChannelVar` is completely independent of the RIS
phase shifts $\theta$. -/
theorem closedFormRateUncorrelated_indep_of_phase {M K S N : ℕ} (τc : ℕ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    (θ : Fin N → ℝ) (βd : Fin M → Fin K → ℝ) (k : Fin K) :
    closedFormRateUncorrelated τc pc pd η
        (fun m k' ↦ totalChannelVar (fun s ↦ β₂ s k') (h₁ m) (risPhaseShiftMatrix α θ) (βd m k'))
        k =
      closedFormRateUncorrelated τc pc pd η
        (fun m k' ↦ totalChannelVar (fun s ↦ β₂ s k') (h₁ m) 1 (βd m k')) k := by
  simp only [closedFormRateUncorrelated_apply, totalChannelVar_indep_of_phase _ _ hα θ]

/-- Section V large-scale fading attenuation $\beta = \mathcal{P} \cdot 10^{\sigma_{\mathrm{sh}}
z / 10}$ combining pathloss $\mathcal{P}$ and log-normal shadow fading. -/
noncomputable def largeScaleFading (pathLoss σSh z : ℝ) : ℝ :=
  pathLoss * (10 : ℝ) ^ (σSh * z / 10)

theorem largeScaleFading_def :
    largeScaleFading = fun pathLoss σSh z : ℝ ↦ pathLoss * (10 : ℝ) ^ (σSh * z / 10) := by rfl

@[simp, grind =]
theorem largeScaleFading_apply (pathLoss σSh z : ℝ) :
    largeScaleFading pathLoss σSh z = pathLoss * (10 : ℝ) ^ (σSh * z / 10) := by rfl

/-- Downlink achievable sum rate $R_{\mathrm{sum}} = \frac{1 - \tau_c / \tau}{2} \sum_{k=1}^K R_k$
accounting for uplink pilot overhead and half-duplex downlink fraction. -/
noncomputable def sumRate {K : ℕ} (τc τ : ℕ) (R : Fin K → ℝ) : ℝ :=
  ((1 - (τc : ℝ) / (τ : ℝ)) / 2) * ∑ k : Fin K, R k

theorem sumRate_def {K : ℕ} :
    sumRate (K := K) = fun (τc τ : ℕ) R ↦ ((1 - (τc : ℝ) / (τ : ℝ)) / 2) * ∑ k : Fin K, R k := by
  rfl

@[simp, grind =]
theorem sumRate_apply {K : ℕ} (τc τ : ℕ) (R : Fin K → ℝ) :
    sumRate τc τ R = ((1 - (τc : ℝ) / (τ : ℝ)) / 2) * ∑ k : Fin K, R k := by rfl

/-- Minimum per-user rate $\min_{k} R_k$ over a nonempty user set `Fin K`. -/
def minUserRate {K : ℕ} (hK : (Finset.univ : Finset (Fin K)).Nonempty) (R : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' hK R

theorem minUserRate_def {K : ℕ} (hK : (Finset.univ : Finset (Fin K)).Nonempty) :
    minUserRate hK = fun R ↦ Finset.univ.inf' hK R := by rfl

@[simp, grind =]
theorem minUserRate_apply {K : ℕ} (hK : (Finset.univ : Finset (Fin K)).Nonempty) (R : Fin K → ℝ) :
    minUserRate hK R = Finset.univ.inf' hK R := by rfl

/-- Per-user net downlink throughput $S_k = B\,\frac{1 - \tau_c / \tau}{2}\,R_k$ for bandwidth
$B$. -/
noncomputable def perUserThroughput (B : ℝ) (τc τ : ℕ) (Rk : ℝ) : ℝ :=
  B * ((1 - (τc : ℝ) / (τ : ℝ)) / 2) * Rk

theorem perUserThroughput_def :
    perUserThroughput =
      fun (B : ℝ) (τc τ : ℕ) (Rk : ℝ) ↦ B * ((1 - (τc : ℝ) / (τ : ℝ)) / 2) * Rk := by rfl

@[simp, grind =]
theorem perUserThroughput_apply (B : ℝ) (τc τ : ℕ) (Rk : ℝ) :
    perUserThroughput B τc τ Rk = B * ((1 - (τc : ℝ) / (τ : ℝ)) / 2) * Rk := by rfl

/-- Sum of per-user net throughputs across all $K$ users equals $B \cdot R_{\mathrm{sum}}$. -/
theorem sum_perUserThroughput_eq_bandwidth_mul_sumRate {K : ℕ} (B : ℝ) (τc τ : ℕ)
    (R : Fin K → ℝ) :
    (∑ k : Fin K, perUserThroughput B τc τ (R k)) = B * sumRate τc τ R := by
  simp only [perUserThroughput_apply, sumRate_apply, ← Finset.mul_sum, mul_assoc]

/-- Coherent side-information ergodic rate
$\tilde{R}_k = \mathbb{E}\!\left[\log_2\!\left(1 + \frac{p_d |\sum_{m=1}^M \eta_{m,k}^{1/2}
g_{m,k} \hat{g}_{m,k}^*|^2}{p_d \sum_{k' \ne k} |\sum_{m=1}^M \eta_{m,k'}^{1/2} g_{m,k}
\hat{g}_{m,k'}^*|^2 + 1}\right)\right]$ when channel realizations are known at user $k$. -/
noncomputable def coherentErgodicRate {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ) (k : Fin K) : ℝ :=
  ∫ ω, Real.logb 2
    (1 + ‖multiUserInterference pd η g gHat k k ω‖ ^ 2 /
      ((∑ k' ∈ Finset.univ.erase k, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2) + 1)) ∂P

theorem coherentErgodicRate_def {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} :
    coherentErgodicRate (Ω := Ω) (M := M) (K := K) =
      fun P pd η g gHat k ↦
        ∫ ω, Real.logb 2
          (1 + ‖multiUserInterference pd η g gHat k k ω‖ ^ 2 /
            ((∑ k' ∈ Finset.univ.erase k,
              ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2) + 1)) ∂P := by
  rfl

@[simp, grind =]
theorem coherentErgodicRate_apply {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ} (P : Measure Ω)
    (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ) (k : Fin K) :
    coherentErgodicRate P pd η g gHat k =
      ∫ ω, Real.logb 2
        (1 + ‖multiUserInterference pd η g gHat k k ω‖ ^ 2 /
          ((∑ k' ∈ Finset.univ.erase k,
            ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2) + 1)) ∂P := by
  rfl

end Papers.arxiv_2105_02986
