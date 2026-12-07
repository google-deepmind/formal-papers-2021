module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Rezaei Aghdam, Ehsan Amid, Marija
   Furdek, Alexandre Graell i Amat, "Privacy-Preserving Wireless Federated Learning Exploiting
   Inherent Hardware Impairments", arXiv:2102.10639 (v2), https://arxiv.org/abs/2102.10639.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10639.GradientRecovery

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Distortion-Aware Privacy-Preserving Power Allocation and Section V Regimes

This module formalizes the constrained power optimization of Section IV and the numerical parameter
regimes of Section V in Sina Rezaei Aghdam, Ehsan Amid, Marija Furdek, and Alexandre Graell i Amat
(`arXiv:2102.10639v2`), establishing strict monotonicity of the aligned privacy profile, the
concrete privacy-constrained MSE-optimal amplitude $\breve{\lambda}^{(t)}$, both peak-power-limited
and privacy-limited characterizations, and concrete $K = 50, T = 10$ `FadingUplinkChannel`
witnesses for Section V's $\kappa = 0.01$ and $\kappa = 0.1$ regimes (converting
$\rho_{\max} = 10\text{ dBm} = 10\text{ mW}$ and $N_0 = -20\text{ dBm} = 10^{-2}\text{ mW}$ to
linear milliwatt scale).

## Main declarations

- `Papers.«arxiv-2102.10639».alignedRoundPrivacySNR`, `roundPrivacySNR_eq_aligned`,
  `unbiasedMSE_eq_four_mul_div_alignedRoundPrivacySNR`, `alignedRoundPrivacySNR_strictMono`,
  `alignedPrivacyProfile_strictMono`, `alignedRoundPrivacyProfile`: roundwise privacy SNR under
  channel-inversion alignment, MSE-to-SNR identity, and strict monotonicity of the Gaussian
  privacy violation profile in $\lambda > 0$.
- `Papers.«arxiv-2102.10639».privacyTailBounded_implies_s_pos`,
  `privacyTailBoundedLe_implies_s_pos`: Eq. (22) positivity condition $s = \varepsilon - \nu/2 > 0$
  forced by Eq. (23) when $\nu > 0$ and $\delta \le 1$ (resp. $\delta < 1$).
- `Papers.«arxiv-2102.10639».optimalAlignedAmplitude`, `optimalAlignedAmplitude_optimal`,
  `optimalAlignedAmplitude_eq_peak_of_feasible`, `exists_privacyThreshold_and_eq_min`,
  `strict_privacy_open_feasible_no_max`, `optimalAlignedChannel_isFLDifferentiallyPrivate`:
  concrete privacy-constrained optimal aligned amplitude $\breve{\lambda}^{(t)}$, peak-saturated
  and root-clipped
  ($\breve{\lambda}^{(t)} = \min\{\tilde{\lambda}^{(t)}, \lambda_{\mathrm{p}}^{(t)}\}$)
  characterizations, open-constraint non-attainment under $< \delta$, and end-to-end multi-round
  SGD $(\varepsilon, \delta)$-DP.
- `Papers.«arxiv-2102.10639».hardware_impairment_relaxes_privacy_snr`,
  `sectionV_lowImpairment_channel_witness`, `sectionV_highImpairment_peakLimited_witness`,
  `sectionV_highImpairment_no_finite_privacyRoot`,
  `sectionV_lowImpairment_beats_ideal_tail_witness`: hardware-impairment privacy SNR relaxation,
  no-finite-root witness at $\kappa = 0.1$, and concrete $K = 50, T = 10$ `FadingUplinkChannel`
  witnesses for Section V's $\kappa = 0.01$ and $\kappa = 0.1$ regimes (including $\lambda = 1/10$,
  where $\kappa = 0.01$ beats $\kappa = 0$ on the Eq. (23) tail constraint).

## Source correspondence

From `CAMAD_v1.tex` (`arXiv:2102.10639v2`, Sections III, IV, and V,
compiled Eqs. (22), (27), and (32)–(33)):

- Eq. (22) (`\label{eq:s}`, line 393): `privacyTailBounded_implies_s_pos`,
  `privacyTailBoundedLe_implies_s_pos`.
- Eqs. (27), (32)–(33) (`\label{eq:Optimization}`, `\label{eq:Optim_Pow}`, line 461,
  lines 424–427, 450–465): `alignedRoundPrivacySNR`, `roundPrivacySNR_eq_aligned`,
  `unbiasedMSE_eq_four_mul_div_alignedRoundPrivacySNR`, `alignedRoundPrivacySNR_strictMono`,
  `alignedPrivacyProfile_strictMono`, `alignedRoundPrivacyProfile`, `optimalAlignedAmplitude`,
  `optimalAlignedAmplitude_optimal`, `optimalAlignedAmplitude_eq_peak_of_feasible`,
  `exists_privacyThreshold_and_eq_min`, `strict_privacy_open_feasible_no_max`,
  `optimalAlignedChannel_isFLDifferentiallyPrivate`.
- Section V (lines 496–535): `hardware_impairment_relaxes_privacy_snr`,
  `sectionV_lowImpairment_channel_witness`, `sectionV_highImpairment_peakLimited_witness`,
  `sectionV_highImpairment_no_finite_privacyRoot`,
  `sectionV_lowImpairment_beats_ideal_tail_witness`.

## Formalization notes

- **Eqs. (27), (32)–(33) (`\label{eq:Optimization}`, `\label{eq:Optim_Pow}`, line 462)**:
  strict `< δ` in Eq. (23) has no maximum on an open sublevel set
  (`strict_privacy_open_feasible_no_max`) and, when $\sum_k \kappa_k > 0$ saturates asymptotic
  privacy SNR below the $(\varepsilon, \delta)$ budget (as in Section V's $\kappa = 0.1$ regime),
  every $a \ge 0$ is privacy-feasible so no finite root $\lambda_{\mathrm{p}}$ exists
  (`optimalAlignedAmplitude_eq_peak_of_feasible`, `sectionV_highImpairment_peakLimited_witness`,
  `sectionV_highImpairment_no_finite_privacyRoot`). Defining `optimalAlignedAmplitude` on the
  compact $\le \delta$ feasible set handles both regimes uniformly
  (`optimalAlignedAmplitude_optimal`, `exists_privacyThreshold_and_eq_min`).
-/

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_10639

public section

/-! ### Privacy SNR monotonicity, concrete $\breve{\lambda}^{(t)}$, and constrained optimality -/

section OptimalPowerAllocation

/-- Aligned roundwise privacy SNR $(\Delta^{(t)} / \sigma^{(t)})^2 =
\frac{4 \lambda^2}{N_0 + (\sum_{k=1}^K \kappa_k) \lambda^2}$ when
$\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert = \lambda \ge 0$ and $K \ge 1$. -/
@[expose] noncomputable def alignedRoundPrivacySNR {K : ℕ} (N₀ : ℝ) (κ : Fin K → ℝ) (lam : ℝ) : ℝ :=
  4 * lam ^ 2 / (N₀ + (∑ k : Fin K, κ k) * lam ^ 2)

/-- Unfolding formula for `alignedRoundPrivacySNR`. -/
lemma alignedRoundPrivacySNR_def {K : ℕ} (N₀ : ℝ) (κ : Fin K → ℝ) (lam : ℝ) :
    alignedRoundPrivacySNR N₀ κ lam =
      4 * lam ^ 2 / (N₀ + (∑ k : Fin K, κ k) * lam ^ 2) := rfl

/-- For $K \ge 1$ and $\lambda \ge 0$, if every device has
$\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert = \lambda$, then
`(roundSensitivity C t / effectiveNoiseStd C t) ^ 2 = alignedRoundPrivacySNR C.N₀ C.κ lam`. -/
theorem roundPrivacySNR_eq_aligned {K T : ℕ} (hK : 0 < K) (C : FadingUplinkChannel K T) (t : Fin T)
    {lam : ℝ} (hlam : 0 ≤ lam) (hAlign : IsGradientAligned (C.ρ t) (C.hAbs t) lam) :
    (roundSensitivity C t / effectiveNoiseStd C t) ^ 2 = alignedRoundPrivacySNR C.N₀ C.κ lam := by
  have hfold :
      Finset.fold max 0 (fun k : Fin K ↦ Real.sqrt (C.ρ t k) * C.hAbs t k) Finset.univ = lam := by
    have hconst :
        Finset.fold max 0 (fun k : Fin K ↦ Real.sqrt (C.ρ t k) * C.hAbs t k) Finset.univ =
          Finset.fold max 0 (fun _ : Fin K ↦ lam) Finset.univ := by
      refine Finset.fold_congr fun k _ ↦ hAlign k
    rw [hconst]
    have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
    obtain ⟨k₀, _⟩ := hne
    have hle1 : lam ≤ Finset.fold max 0 (fun _ : Fin K ↦ lam) Finset.univ := by
      have h2 := two_mul_sqrt_mul_hAbs_le_roundSensitivity C t k₀
      rw [hAlign k₀, roundSensitivity_def, hconst] at h2
      linarith
    have hle2 : Finset.fold max 0 (fun _ : Fin K ↦ lam) Finset.univ ≤ lam := by
      induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
      | empty => simpa using hlam
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact max_le le_rfl ih
    exact le_antisymm hle2 hle1
  have hDelta : roundSensitivity C t = 2 * lam := by
    rw [roundSensitivity_def, hfold]
  rw [div_pow, hDelta, effectiveNoiseStd_sq, alignedRoundPrivacySNR]
  have hsum : (∑ k : Fin K, C.κ k * C.ρ t k * (C.hAbs t k) ^ 2) =
      (∑ k : Fin K, C.κ k) * lam ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : C.ρ t k * (C.hAbs t k) ^ 2 = lam ^ 2 := by
      calc
        C.ρ t k * (C.hAbs t k) ^ 2
          = (Real.sqrt (C.ρ t k) * C.hAbs t k) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (C.hρ_nonneg t k)]
        _ = lam ^ 2 := by rw [hAlign k]
    rw [mul_assoc, hsq]
  rw [hsum]
  ring

/-- Algebraic bridge between gradient-recovery MSE and aligned roundwise privacy SNR:
$$\mathrm{MSE}^{(t)}(\lambda) = \frac{4 d}{K^2 \, \gamma(\lambda)}
\qquad\text{where}\qquad
\gamma(\lambda) = \frac{4 \lambda^2}{N_0 + \bigl(\sum_{k=1}^K \kappa_k\bigr)\lambda^2}$$
(holding unconditionally in $\mathbb{R}$ including totalized edge cases $K = 0$ or
$\lambda = 0$). -/
theorem unbiasedMSE_eq_four_mul_div_alignedRoundPrivacySNR
    (d K : ℕ) (N₀ : ℝ) (κ : Fin K → ℝ) (lam : ℝ) :
    unbiasedMSE d K N₀ κ lam =
      4 * (d : ℝ) / ((K : ℝ) ^ 2 * alignedRoundPrivacySNR N₀ κ lam) := by
  rw [unbiasedMSE_def, alignedRoundPrivacySNR_def, ← Finset.sum_mul]
  by_cases hK : (K : ℝ) = 0
  · simp [hK]
  by_cases hlam : lam = 0
  · simp [hlam]
  by_cases hden : N₀ + (∑ k : Fin K, κ k) * lam ^ 2 = 0
  · simp [hden]
  field_simp [hK, hlam, hden]

/-- Strict monotonicity of `alignedRoundPrivacySNR` in $\lambda \ge 0$ whenever $N_0 > 0$ and
$\kappa_k \ge 0$. -/
theorem alignedRoundPrivacySNR_strictMono {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    {κ : Fin K → ℝ} (hκ : ∀ k, 0 ≤ κ k) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlt : lam₁ < lam₂) :
    alignedRoundPrivacySNR N₀ κ lam₁ < alignedRoundPrivacySNR N₀ κ lam₂ := by
  let Sκ : ℝ := ∑ k : Fin K, κ k
  have hSκ : 0 ≤ Sκ := Finset.sum_nonneg fun k _ ↦ hκ k
  have hlam₂ : 0 < lam₂ := lt_of_le_of_lt hlam₁ hlt
  have hsq : lam₁ ^ 2 < lam₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hlam₁, abs_of_pos hlam₂]; exact hlt)
  have hd₁ : 0 < N₀ + Sκ * lam₁ ^ 2 := by nlinarith [sq_nonneg lam₁]
  have hd₂ : 0 < N₀ + Sκ * lam₂ ^ 2 := by nlinarith [sq_nonneg lam₂]
  unfold alignedRoundPrivacySNR
  change 4 * lam₁ ^ 2 / (N₀ + Sκ * lam₁ ^ 2) < 4 * lam₂ ^ 2 / (N₀ + Sκ * lam₂ ^ 2)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith

/-- Strict monotonicity of the Gaussian privacy violation probability
$2 Q(\varepsilon / \sqrt{\nu_{\mathrm{rest}} + \gamma(\lambda)} -
\sqrt{\nu_{\mathrm{rest}} + \gamma(\lambda)} / 2)$ in the aligned amplitude $\lambda > 0$. -/
theorem alignedPrivacyProfile_strictMono {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    {κ : Fin K → ℝ} (hκ : ∀ k, 0 ≤ κ k) {ν_rest ε : ℝ}
    (hν_rest : 0 ≤ ν_rest) (hε : 0 ≤ ε)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂) :
    let ν₁ := ν_rest + alignedRoundPrivacySNR N₀ κ lam₁
    let ν₂ := ν_rest + alignedRoundPrivacySNR N₀ κ lam₂
    2 * gaussianQ (ε / Real.sqrt ν₁ - Real.sqrt ν₁ / 2) <
      2 * gaussianQ (ε / Real.sqrt ν₂ - Real.sqrt ν₂ / 2) := by
  intro ν₁ ν₂
  have hsnr_pos : 0 < alignedRoundPrivacySNR N₀ κ lam₁ := by
    unfold alignedRoundPrivacySNR
    have hSκ : 0 ≤ ∑ k : Fin K, κ k := Finset.sum_nonneg fun k _ ↦ hκ k
    exact div_pos (by positivity) (by nlinarith [sq_nonneg lam₁])
  have hν₁_pos : 0 < ν₁ := by linarith
  have hsnr_lt : alignedRoundPrivacySNR N₀ κ lam₁ < alignedRoundPrivacySNR N₀ κ lam₂ :=
    alignedRoundPrivacySNR_strictMono hN₀ hκ hlam₁.le hlt
  have hν_lt : ν₁ < ν₂ := by linarith
  have hν₂_pos : 0 < ν₂ := lt_trans hν₁_pos hν_lt
  have hmono := strictMonoOn_two_mul_gaussianQ_privacyProfile hε hν₁_pos hν₂_pos hν_lt
  have harg : ∀ ν > 0, (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - Real.sqrt ν / 2 := by
    intro ν hν
    have hs : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
    calc
      (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - ν / (2 * Real.sqrt ν) := by ring
      _ = ε / Real.sqrt ν - (Real.sqrt ν ^ 2) / (2 * Real.sqrt ν) := by rw [Real.sq_sqrt hν.le]
      _ = ε / Real.sqrt ν - Real.sqrt ν / 2 := by field_simp [hs.ne']
  simpa only [harg ν₁ hν₁_pos, harg ν₂ hν₂_pos] using hmono

/-- Totalized round privacy profile as a function of aligned amplitude $a \ge 0$: evaluates to
`max (1 - Real.exp ε) 0` when $\nu_{\mathrm{rest}} + \gamma(a) \le 0$ and to
$2 Q(\varepsilon / \sqrt{\nu_a} - \sqrt{\nu_a}/2)$ when $\nu_a > 0$. -/
@[expose] noncomputable def alignedRoundPrivacyProfile {K : ℕ}
    (N₀ : ℝ) (κ : Fin K → ℝ) (ν_rest ε a : ℝ) : ℝ :=
  let νa := ν_rest + alignedRoundPrivacySNR N₀ κ a
  if νa ≤ 0 then max (1 - Real.exp ε) 0
  else 2 * gaussianQ (ε / Real.sqrt νa - Real.sqrt νa / 2)

/-- For $a > 0$, $N_0 > 0$, $\kappa_k \ge 0$, and $\nu_{\mathrm{rest}} \ge 0$,
`alignedRoundPrivacyProfile` equals $2 Q(\varepsilon / \sqrt{\nu_a} - \sqrt{\nu_a}/2)$. -/
lemma alignedRoundPrivacyProfile_of_pos {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    {κ : Fin K → ℝ} (hκ : ∀ k, 0 ≤ κ k) {ν_rest : ℝ} (hν_rest : 0 ≤ ν_rest)
    (ε : ℝ) {a : ℝ} (ha : 0 < a) :
    alignedRoundPrivacyProfile N₀ κ ν_rest ε a =
      2 * gaussianQ (ε / Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ a) -
        Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ a) / 2) := by
  have hsnr_pos : 0 < alignedRoundPrivacySNR N₀ κ a := by
    unfold alignedRoundPrivacySNR
    have hSκ : 0 ≤ ∑ k : Fin K, κ k := Finset.sum_nonneg fun k _ ↦ hκ k
    exact div_pos (by positivity) (by nlinarith [sq_nonneg a])
  have hνa_pos : 0 < ν_rest + alignedRoundPrivacySNR N₀ κ a := by linarith
  simp [alignedRoundPrivacyProfile, not_le.mpr hνa_pos]

private lemma continuous_alignedRoundPrivacySNR {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    {κ : Fin K → ℝ} (hκ : ∀ k, 0 ≤ κ k) :
    Continuous (alignedRoundPrivacySNR N₀ κ) := by
  unfold alignedRoundPrivacySNR
  have hSκ : 0 ≤ ∑ k : Fin K, κ k := Finset.sum_nonneg fun k _ ↦ hκ k
  refine Continuous.div (by fun_prop) (by fun_prop) fun a ↦ ?_
  nlinarith [sq_nonneg a]

private lemma tendsto_two_mul_gaussianQ_profile_nhdsGT_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ν : ℝ ↦ 2 * gaussianQ (ε / Real.sqrt ν - Real.sqrt ν / 2))
      (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ Real.sqrt_pos.mpr hx⟩
    simpa using Real.continuous_sqrt.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun ν : ℝ ↦ ε / Real.sqrt ν) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun y : ℝ ↦ y⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun y : ℝ ↦ ε * y⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop hε h1
    have h3 := h2.comp hsqrt
    simpa only [Function.comp_def, div_eq_mul_inv] using h3
  have hsub : Tendsto (fun ν : ℝ ↦ -(Real.sqrt ν / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ν : ℝ ↦ -(Real.sqrt ν / 2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun ν : ℝ ↦ ε / Real.sqrt ν - Real.sqrt ν / 2) (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using Filter.Tendsto.atTop_add hinv hsub
  simpa using (tendsto_gaussianQ_atTop.comp harg).const_mul 2

private lemma continuous_alignedRoundPrivacyProfile {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    {κ : Fin K → ℝ} (hκ : ∀ k, 0 ≤ κ k) {ν_rest ε : ℝ}
    (hν_rest : 0 ≤ ν_rest) (hε : 0 < ε) :
    ContinuousOn (alignedRoundPrivacyProfile N₀ κ ν_rest ε) (Set.Ici 0) := by
  have hcont_snr := continuous_alignedRoundPrivacySNR hN₀ hκ
  have hcont_ν : Continuous (fun a : ℝ ↦ ν_rest + alignedRoundPrivacySNR N₀ κ a) :=
    continuous_const.add hcont_snr
  by_cases hν0 : 0 < ν_rest
  · have hpos_all : ∀ a : ℝ, 0 < ν_rest + alignedRoundPrivacySNR N₀ κ a := fun a ↦ by
      have hSκ : 0 ≤ ∑ k : Fin K, κ k := Finset.sum_nonneg fun k _ ↦ hκ k
      have hsnr_nn : 0 ≤ alignedRoundPrivacySNR N₀ κ a :=
        div_nonneg (by positivity) (by nlinarith [sq_nonneg a])
      linarith
    have heq : alignedRoundPrivacyProfile N₀ κ ν_rest ε =
        fun a ↦ 2 * gaussianQ (ε / Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ a) -
          Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ a) / 2) := by
      funext a
      simp [alignedRoundPrivacyProfile, not_le.mpr (hpos_all a)]
    rw [heq]
    refine Continuous.continuousOn ?_
    have hsqrt_ne : ∀ a : ℝ, Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ a) ≠ 0 :=
      fun a ↦ (Real.sqrt_pos.mpr (hpos_all a)).ne'
    have harg_cont : Continuous (fun a : ℝ ↦
        ε / Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ a) -
          Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ a) / 2) :=
      (continuous_const.div (Real.continuous_sqrt.comp hcont_ν) hsqrt_ne).sub
        ((Real.continuous_sqrt.comp hcont_ν).div_const 2)
    exact continuous_const.mul (continuous_gaussianQ.comp harg_cont)
  · have hν_eq : ν_rest = 0 := le_antisymm (not_lt.mp hν0) hν_rest
    subst hν_eq
    intro a ha
    simp only [Set.mem_Ici] at ha
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hval0 : alignedRoundPrivacyProfile N₀ κ 0 ε 0 = 0 := by
        have hle1 : 1 - Real.exp ε ≤ 0 := by linarith [Real.one_lt_exp_iff.mpr hε]
        simp [alignedRoundPrivacyProfile, alignedRoundPrivacySNR, max_eq_right hle1]
      rw [ContinuousWithinAt, hval0, Metric.tendsto_nhdsWithin_nhds]
      intro r hr
      have ht := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_two_mul_gaussianQ_profile_nhdsGT_zero hε) r hr
      obtain ⟨δ_ν, hδ_ν_pos, hδ_ν⟩ := ht
      have hsnr0 : alignedRoundPrivacySNR N₀ κ 0 = 0 := by simp [alignedRoundPrivacySNR]
      obtain ⟨δ_a, hδ_a_pos, hδ_a⟩ :=
        Metric.continuousAt_iff.mp (hcont_snr.continuousAt (x := 0)) δ_ν hδ_ν_pos
      refine ⟨δ_a, hδ_a_pos, fun x hx hx_dist ↦ ?_⟩
      simp only [Set.mem_Ici] at hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simpa [hval0] using hr
      · rw [alignedRoundPrivacyProfile_of_pos hN₀ hκ le_rfl ε hx_pos, zero_add]
        have hsnr_pos : 0 < alignedRoundPrivacySNR N₀ κ x := by
          unfold alignedRoundPrivacySNR
          have hSκ : 0 ≤ ∑ k : Fin K, κ k := Finset.sum_nonneg fun k _ ↦ hκ k
          exact div_pos (by positivity) (by nlinarith [sq_nonneg x])
        have hsnr_dist : dist (alignedRoundPrivacySNR N₀ κ x) 0 < δ_ν := by
          simpa [hsnr0] using hδ_a hx_dist
        exact hδ_ν hsnr_pos hsnr_dist
    · have hpos_nhds : ∀ᶠ x in 𝓝 a, 0 < x := Ioi_mem_nhds ha_pos
      have hfun_cont : ContinuousAt
          (fun x : ℝ ↦ 2 * gaussianQ (ε / Real.sqrt (0 + alignedRoundPrivacySNR N₀ κ x) -
            Real.sqrt (0 + alignedRoundPrivacySNR N₀ κ x) / 2)) a := by
        have hsnr_a : 0 < 0 + alignedRoundPrivacySNR N₀ κ a := by
          rw [zero_add]
          unfold alignedRoundPrivacySNR
          have hSκ : 0 ≤ ∑ k : Fin K, κ k := Finset.sum_nonneg fun k _ ↦ hκ k
          exact div_pos (by positivity) (by nlinarith [sq_nonneg a])
        have hsqrt_cont : ContinuousAt
            (fun x : ℝ ↦ Real.sqrt (0 + alignedRoundPrivacySNR N₀ κ x)) a :=
          (Real.continuous_sqrt.comp (continuous_const.add hcont_snr)).continuousAt
        have hsqrt_ne : Real.sqrt (0 + alignedRoundPrivacySNR N₀ κ a) ≠ 0 :=
          (Real.sqrt_pos.mpr hsnr_a).ne'
        have harg_cont : ContinuousAt
            (fun x : ℝ ↦ ε / Real.sqrt (0 + alignedRoundPrivacySNR N₀ κ x) -
              Real.sqrt (0 + alignedRoundPrivacySNR N₀ κ x) / 2) a :=
          (continuousAt_const.div hsqrt_cont hsqrt_ne).sub (hsqrt_cont.div_const 2)
        exact continuousAt_const.mul (continuous_gaussianQ.continuousAt.comp harg_cont)
      have hev : alignedRoundPrivacyProfile N₀ κ 0 ε =ᶠ[𝓝 a]
          fun x : ℝ ↦ 2 * gaussianQ (ε / Real.sqrt (0 + alignedRoundPrivacySNR N₀ κ x) -
            Real.sqrt (0 + alignedRoundPrivacySNR N₀ κ x) / 2) := by
        filter_upwards [hpos_nhds] with x hx
        exact alignedRoundPrivacyProfile_of_pos hN₀ hκ le_rfl ε hx
      exact (hfun_cont.congr hev.symm).continuousWithinAt

/-- Concrete privacy-constrained optimal aligned signal amplitude $\breve{\lambda}^{(t)}$: the
supremum of all amplitudes $a \in [0, \tilde{\lambda}^{(t)}]$ satisfying the round privacy bound
`alignedRoundPrivacyProfile N₀ κ ν_rest ε a ≤ δ`. -/
@[expose] noncomputable def optimalAlignedAmplitude {K : ℕ} (hK : 0 < K)
    (N₀ ρ_max : ℝ) (hAbs_t κ : Fin K → ℝ) (ν_rest ε δ : ℝ) : ℝ :=
  sSup {a : ℝ | a ∈ Set.Icc 0 (peakAlignedAmplitude hK ρ_max hAbs_t κ) ∧
    alignedRoundPrivacyProfile N₀ κ ν_rest ε a ≤ δ}

/-- Unfolding formula for `optimalAlignedAmplitude`. -/
lemma optimalAlignedAmplitude_def {K : ℕ} (hK : 0 < K)
    (N₀ ρ_max : ℝ) (hAbs_t κ : Fin K → ℝ) (ν_rest ε δ : ℝ) :
    optimalAlignedAmplitude hK N₀ ρ_max hAbs_t κ ν_rest ε δ =
      sSup {a : ℝ | a ∈ Set.Icc 0 (peakAlignedAmplitude hK ρ_max hAbs_t κ) ∧
        alignedRoundPrivacyProfile N₀ κ ν_rest ε a ≤ δ} := rfl

/-- **Global Optimality of `optimalAlignedAmplitude`**:
Whenever $d \ge 1, K \ge 1, N_0 > 0, \rho_{\max} > 0, \lvert h_k^{(t)} \rvert > 0, \kappa_k \ge 0,
\nu_{\mathrm{rest}} \ge 0, \varepsilon > 0$, and zero round amplitude strictly satisfies the
privacy budget (`alignedRoundPrivacyProfile N₀ κ ν_rest ε 0 < δ`, which holds automatically for all
$\delta > 0$ when $\nu_{\mathrm{rest}} = 0$), the concrete amplitude
$\breve{\lambda}^{(t)} = \text{`optimalAlignedAmplitude`}$ is strictly positive, achieves gradient
alignment, satisfies the per-device peak-power bound $\rho_{\max}$, satisfies the Gaussian privacy
bound $\le \delta$, and minimizes `unbiasedMSE` over every jointly feasible amplitude $a > 0$. -/
theorem optimalAlignedAmplitude_optimal {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {N₀ ρ_max : ℝ} (hN₀ : 0 < N₀) (hρ_max : 0 < ρ_max)
    {hAbs_t κ : Fin K → ℝ} (hh : ∀ k, 0 < hAbs_t k) (hκ : ∀ k, 0 ≤ κ k)
    {ν_rest ε δ : ℝ} (hν_rest : 0 ≤ ν_rest) (hε : 0 < ε)
    (hFeas0 : alignedRoundPrivacyProfile N₀ κ ν_rest ε 0 < δ) :
    let lamOpt := optimalAlignedAmplitude hK N₀ ρ_max hAbs_t κ ν_rest ε δ
    let νOpt := ν_rest + alignedRoundPrivacySNR N₀ κ lamOpt
    0 < lamOpt ∧
      lamOpt ≤ peakAlignedAmplitude hK ρ_max hAbs_t κ ∧
      IsGradientAligned (fun k ↦ alignedPower (hAbs_t k) lamOpt) hAbs_t lamOpt ∧
      (∀ k : Fin K, (1 + κ k) * alignedPower (hAbs_t k) lamOpt ≤ ρ_max) ∧
      2 * gaussianQ (ε / Real.sqrt νOpt - Real.sqrt νOpt / 2) ≤ δ ∧
      ∀ a : ℝ, 0 < a →
        (∀ k : Fin K, (1 + κ k) * alignedPower (hAbs_t k) a ≤ ρ_max) →
        (let νa := ν_rest + alignedRoundPrivacySNR N₀ κ a
         2 * gaussianQ (ε / Real.sqrt νa - Real.sqrt νa / 2) ≤ δ) →
        unbiasedMSE d K N₀ κ lamOpt ≤ unbiasedMSE d K N₀ κ a := by
  intro lamOpt νOpt
  let lamPeak := peakAlignedAmplitude hK ρ_max hAbs_t κ
  have hPeakPos : 0 < lamPeak := peakAlignedAmplitude_pos hK hρ_max hh hκ
  let S : Set ℝ := {a : ℝ | a ∈ Set.Icc 0 lamPeak ∧
    alignedRoundPrivacyProfile N₀ κ ν_rest ε a ≤ δ}
  have hcont_Ici := continuous_alignedRoundPrivacyProfile hN₀ hκ hν_rest hε
  have hcont_Icc : ContinuousOn (alignedRoundPrivacyProfile N₀ κ ν_rest ε) (Set.Icc 0 lamPeak) :=
    hcont_Ici.mono fun x hx ↦ hx.1
  have hClosedS : IsClosed S :=
    isClosed_Icc.isClosed_le hcont_Icc continuousOn_const
  have hCompactS : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hClosedS fun x hx ↦ hx.1
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hPeakPos.le⟩, hFeas0.le⟩
  have hOpt_mem : lamOpt ∈ S := hCompactS.sSup_mem ⟨0, h0_mem⟩
  have hBddS : BddAbove S := hCompactS.bddAbove
  have hPos_witness : ∃ a₀ ∈ S, 0 < a₀ := by
    have hcont0 := hcont_Ici 0 (by simp : (0 : ℝ) ∈ Set.Ici 0)
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont0
    have hgap : 0 < δ - alignedRoundPrivacyProfile N₀ κ ν_rest ε 0 := sub_pos.mpr hFeas0
    obtain ⟨r, hr_pos, hr⟩ := hcont0 _ hgap
    let a₀ : ℝ := min (lamPeak / 2) (r / 2)
    have ha₀_pos : 0 < a₀ := lt_min (half_pos hPeakPos) (half_pos hr_pos)
    have ha₀_le_peak : a₀ ≤ lamPeak := le_trans (min_le_left _ _) (by linarith)
    have ha₀_dist : dist a₀ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha₀_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
    have ha₀_prof : alignedRoundPrivacyProfile N₀ κ ν_rest ε a₀ < δ := by
      have hd := hr (show a₀ ∈ Set.Ici 0 from ha₀_pos.le) ha₀_dist
      rw [Real.dist_eq] at hd
      linarith [le_abs_self
        (alignedRoundPrivacyProfile N₀ κ ν_rest ε a₀ -
          alignedRoundPrivacyProfile N₀ κ ν_rest ε 0)]
    exact ⟨a₀, ⟨⟨ha₀_pos.le, ha₀_le_peak⟩, ha₀_prof.le⟩, ha₀_pos⟩
  obtain ⟨a₀, ha₀_mem, ha₀_pos⟩ := hPos_witness
  have hOptPos : 0 < lamOpt := lt_of_lt_of_le ha₀_pos (le_csSup hBddS ha₀_mem)
  have hOptLePeak : lamOpt ≤ lamPeak := hOpt_mem.1.2
  have hAlign : IsGradientAligned (fun k ↦ alignedPower (hAbs_t k) lamOpt) hAbs_t lamOpt :=
    fun k ↦ sqrt_alignedPower_mul_hAbs (hh k) hOptPos.le
  have hPeak : ∀ k : Fin K, (1 + κ k) * alignedPower (hAbs_t k) lamOpt ≤ ρ_max :=
    (alignedPower_peakPower_iff_le_peakAlignedAmplitude hK hρ_max.le hh hκ hOptPos.le).mpr
      hOptLePeak
  have hPrivOpt : 2 * gaussianQ (ε / Real.sqrt νOpt - Real.sqrt νOpt / 2) ≤ δ := by
    have hprof := hOpt_mem.2
    rwa [alignedRoundPrivacyProfile_of_pos hN₀ hκ hν_rest ε hOptPos] at hprof
  refine ⟨hOptPos, hOptLePeak, hAlign, hPeak, hPrivOpt, ?_⟩
  intro a ha haPeak haPriv
  have haLePeak : a ≤ lamPeak :=
    (alignedPower_peakPower_iff_le_peakAlignedAmplitude hK hρ_max.le hh hκ ha.le).mp haPeak
  have ha_mem : a ∈ S := by
    refine ⟨⟨ha.le, haLePeak⟩, ?_⟩
    rw [alignedRoundPrivacyProfile_of_pos hN₀ hκ hν_rest ε ha]
    exact haPriv
  have haLeOpt : a ≤ lamOpt := le_csSup hBddS ha_mem
  rcases eq_or_lt_of_le haLeOpt with rfl | hlt
  · exact le_rfl
  · exact (unbiasedMSE_strictAnti hd hK hN₀ ha hlt).le

/-- **Peak-Power-Limited Regime**: when `peakAlignedAmplitude` already satisfies the Gaussian
privacy bound (e.g. in a high-impairment distortion-saturated regime),
`optimalAlignedAmplitude = peakAlignedAmplitude`. -/
theorem optimalAlignedAmplitude_eq_peak_of_feasible {K : ℕ} (hK : 0 < K)
    {N₀ ρ_max : ℝ} (hN₀ : 0 < N₀) (hρ_max : 0 < ρ_max)
    {hAbs_t κ : Fin K → ℝ} (hh : ∀ k, 0 < hAbs_t k) (hκ : ∀ k, 0 ≤ κ k)
    {ν_rest ε δ : ℝ} (hν_rest : 0 ≤ ν_rest)
    (hPeakFeas :
      let lamPeak := peakAlignedAmplitude hK ρ_max hAbs_t κ
      let νPeak := ν_rest + alignedRoundPrivacySNR N₀ κ lamPeak
      2 * gaussianQ (ε / Real.sqrt νPeak - Real.sqrt νPeak / 2) ≤ δ) :
    optimalAlignedAmplitude hK N₀ ρ_max hAbs_t κ ν_rest ε δ =
      peakAlignedAmplitude hK ρ_max hAbs_t κ := by
  let lamPeak := peakAlignedAmplitude hK ρ_max hAbs_t κ
  have hPeakPos : 0 < lamPeak := peakAlignedAmplitude_pos hK hρ_max hh hκ
  let S : Set ℝ := {a : ℝ | a ∈ Set.Icc 0 lamPeak ∧
    alignedRoundPrivacyProfile N₀ κ ν_rest ε a ≤ δ}
  have hPeak_mem : lamPeak ∈ S := by
    refine ⟨⟨hPeakPos.le, le_rfl⟩, ?_⟩
    rw [alignedRoundPrivacyProfile_of_pos hN₀ hκ hν_rest ε hPeakPos]
    exact hPeakFeas
  have hBddS : BddAbove S := ⟨lamPeak, fun x hx ↦ hx.1.2⟩
  exact le_antisymm (csSup_le ⟨lamPeak, hPeak_mem⟩ fun x hx ↦ hx.1.2) (le_csSup hBddS hPeak_mem)

/-- **Privacy-Limited Regime & Clipped Formula $\breve{\lambda}^{(t)} =
\min\{\tilde{\lambda}^{(t)}, \lambda_{\mathrm{p}}^{(t)}\}$**: when zero round amplitude is strictly
privacy-feasible and `peakAlignedAmplitude` exceeds the privacy budget $\delta$, the intermediate
value theorem yields a unique positive root $\lambda_{\mathrm{p}} \in (0, \tilde{\lambda}^{(t)})$
where $2 Q(\varepsilon/\sqrt{\nu(\lambda_{\mathrm{p}})} -
\sqrt{\nu(\lambda_{\mathrm{p}})}/2) = \delta$, and `optimalAlignedAmplitude` equals
$\min\{\tilde{\lambda}^{(t)}, \lambda_{\mathrm{p}}\} = \lambda_{\mathrm{p}}$. -/
theorem exists_privacyThreshold_and_eq_min {K : ℕ} (hK : 0 < K)
    {N₀ ρ_max : ℝ} (hN₀ : 0 < N₀) (hρ_max : 0 < ρ_max)
    {hAbs_t κ : Fin K → ℝ} (hh : ∀ k, 0 < hAbs_t k) (hκ : ∀ k, 0 ≤ κ k)
    {ν_rest ε δ : ℝ} (hν_rest : 0 ≤ ν_rest) (hε : 0 < ε)
    (hFeas0 : alignedRoundPrivacyProfile N₀ κ ν_rest ε 0 < δ)
    (hPeakInfeas :
      let lamPeak := peakAlignedAmplitude hK ρ_max hAbs_t κ
      let νPeak := ν_rest + alignedRoundPrivacySNR N₀ κ lamPeak
      δ < 2 * gaussianQ (ε / Real.sqrt νPeak - Real.sqrt νPeak / 2)) :
    ∃! lamPriv : ℝ, 0 < lamPriv ∧
      (let νP := ν_rest + alignedRoundPrivacySNR N₀ κ lamPriv
       2 * gaussianQ (ε / Real.sqrt νP - Real.sqrt νP / 2) = δ) ∧
      optimalAlignedAmplitude hK N₀ ρ_max hAbs_t κ ν_rest ε δ =
        min (peakAlignedAmplitude hK ρ_max hAbs_t κ) lamPriv := by
  let lamPeak := peakAlignedAmplitude hK ρ_max hAbs_t κ
  have hPeakPos : 0 < lamPeak := peakAlignedAmplitude_pos hK hρ_max hh hκ
  let f := alignedRoundPrivacyProfile N₀ κ ν_rest ε
  have hcont : ContinuousOn f (Set.Icc 0 lamPeak) :=
    (continuous_alignedRoundPrivacyProfile hN₀ hκ hν_rest hε).mono fun x hx ↦ hx.1
  have hf_peak : δ < f lamPeak := by
    dsimp [f]
    rw [alignedRoundPrivacyProfile_of_pos hN₀ hκ hν_rest ε hPeakPos]
    exact hPeakInfeas
  have hmem_Icc : δ ∈ Set.Icc (f 0) (f lamPeak) := ⟨hFeas0.le, hf_peak.le⟩
  obtain ⟨lamPriv, ⟨hPriv_nonneg, hPriv_le_peak⟩, hf_priv⟩ :=
    intermediate_value_Icc hPeakPos.le hcont hmem_Icc
  have hPrivPos : 0 < lamPriv := by
    rcases eq_or_lt_of_le hPriv_nonneg with rfl | hpos
    · exfalso
      linarith [hFeas0, hf_priv]
    · exact hpos
  have hf_priv_eq :
      2 * gaussianQ (ε / Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ lamPriv) -
        Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ lamPriv) / 2) = δ := by
    rw [← alignedRoundPrivacyProfile_of_pos hN₀ hκ hν_rest ε hPrivPos]
    exact hf_priv
  have hOpt_eq : optimalAlignedAmplitude hK N₀ ρ_max hAbs_t κ ν_rest ε δ = lamPriv := by
    let S : Set ℝ := {a : ℝ | a ∈ Set.Icc 0 lamPeak ∧ f a ≤ δ}
    have hPriv_mem : lamPriv ∈ S := ⟨⟨hPriv_nonneg, hPriv_le_peak⟩, hf_priv.le⟩
    have hBddS : BddAbove S := ⟨lamPeak, fun x hx ↦ hx.1.2⟩
    refine le_antisymm (csSup_le ⟨lamPriv, hPriv_mem⟩ fun a ha ↦ ?_) (le_csSup hBddS hPriv_mem)
    by_contra hgt
    have hlt : lamPriv < a := not_le.mp hgt
    have hstrict := alignedPrivacyProfile_strictMono hN₀ hκ hν_rest hε.le hPrivPos hlt
    have ha_f : f a = 2 * gaussianQ (ε / Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ a) -
        Real.sqrt (ν_rest + alignedRoundPrivacySNR N₀ κ a) / 2) :=
      alignedRoundPrivacyProfile_of_pos hN₀ hκ hν_rest ε (lt_trans hPrivPos hlt)
    linarith [ha.2, ha_f, hf_priv_eq, hstrict]
  have hmin_eq : min lamPeak lamPriv = lamPriv := min_eq_right hPriv_le_peak
  refine ⟨lamPriv, ⟨hPrivPos, hf_priv_eq, by rw [hOpt_eq, hmin_eq]⟩, ?_⟩
  rintro y ⟨hy_pos, hy_eq, _⟩
  by_contra hne
  rcases lt_trichotomy y lamPriv with hlt | rfl | hgt
  · have hstrict := alignedPrivacyProfile_strictMono hN₀ hκ hν_rest hε.le hy_pos hlt
    linarith [hy_eq, hf_priv_eq]
  · exact hne rfl
  · have hstrict := alignedPrivacyProfile_strictMono hN₀ hκ hν_rest hε.le hPrivPos hgt
    linarith [hy_eq, hf_priv_eq]

/-- Eq. (22) positivity condition ($s = \varepsilon - \nu/2 > 0$): whenever
$\nu = \mathrm{cumulativePrivacySNR}\,C > 0$ and $\delta \le 1$, `IsPrivacyTailBounded C ε δ`
forces $0 < \varepsilon - \nu / 2$. -/
theorem privacyTailBounded_implies_s_pos {K T : ℕ} {C : FadingUplinkChannel K T}
    (hν : 0 < cumulativePrivacySNR C) {ε δ : ℝ} (hδ : δ ≤ 1)
    (hPriv : IsPrivacyTailBounded C ε δ) :
    0 < ε - cumulativePrivacySNR C / 2 := by
  let ν := cumulativePrivacySNR C
  have hq : 2 * gaussianQ (ε / Real.sqrt ν - Real.sqrt ν / 2) < δ :=
    (isPrivacyTailBounded_iff_of_pos hν ε δ).mp hPriv
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hsq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
  have harg : (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - Real.sqrt ν / 2 := by
    calc
      (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - ν / (2 * Real.sqrt ν) := by ring
      _ = ε / Real.sqrt ν - Real.sqrt ν ^ 2 / (2 * Real.sqrt ν) := by rw [hsq]
      _ = ε / Real.sqrt ν - Real.sqrt ν / 2 := by field_simp [hs.ne']
  have hq_lt : gaussianQ ((ε - ν / 2) / Real.sqrt ν) < gaussianQ 0 := by
    rw [harg, gaussianQ_zero]
    linarith
  have hpos_arg : 0 < (ε - ν / 2) / Real.sqrt ν := by
    by_contra hle
    exact absurd hq_lt (not_lt.mpr (strictAnti_gaussianQ.antitone (not_lt.mp hle)))
  exact (div_pos_iff_of_pos_right hs).mp hpos_arg

/-- Non-strict Eq. (22) positivity condition: whenever $\nu = \mathrm{cumulativePrivacySNR}\,C > 0$
and $\delta < 1$, `IsPrivacyTailBoundedLe C ε δ` forces $0 < \varepsilon - \nu / 2$. -/
theorem privacyTailBoundedLe_implies_s_pos {K T : ℕ} {C : FadingUplinkChannel K T}
    (hν : 0 < cumulativePrivacySNR C) {ε δ : ℝ} (hδ : δ < 1)
    (hPriv : IsPrivacyTailBoundedLe C ε δ) :
    0 < ε - cumulativePrivacySNR C / 2 := by
  let ν := cumulativePrivacySNR C
  have hq : 2 * gaussianQ (ε / Real.sqrt ν - Real.sqrt ν / 2) ≤ δ :=
    (isPrivacyTailBoundedLe_iff_of_pos hν ε δ).mp hPriv
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hsq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
  have harg : (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - Real.sqrt ν / 2 := by
    calc
      (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - ν / (2 * Real.sqrt ν) := by ring
      _ = ε / Real.sqrt ν - Real.sqrt ν ^ 2 / (2 * Real.sqrt ν) := by rw [hsq]
      _ = ε / Real.sqrt ν - Real.sqrt ν / 2 := by field_simp [hs.ne']
  have hq_lt : gaussianQ ((ε - ν / 2) / Real.sqrt ν) < gaussianQ 0 := by
    rw [harg, gaussianQ_zero]
    linarith
  have hpos_arg : 0 < (ε - ν / 2) / Real.sqrt ν := by
    by_contra hle
    exact absurd hq_lt (not_lt.mpr (strictAnti_gaussianQ.antitone (not_lt.mp hle)))
  exact (div_pos_iff_of_pos_right hs).mp hpos_arg

/-- Non-existence of a maximum on Eq. (27)'s strict-$< \delta$ feasible set: under the
privacy-limited hypotheses of `exists_privacyThreshold_and_eq_min`, the open sublevel set
$\{a \in [0, \tilde{\lambda}^{(t)}] \mid \mathrm{alignedRoundPrivacyProfile}\,a < \delta\}$ has
no maximum element. -/
theorem strict_privacy_open_feasible_no_max {K : ℕ} (hK : 0 < K)
    {N₀ ρ_max : ℝ} (hN₀ : 0 < N₀) (hρ_max : 0 < ρ_max)
    {hAbs_t κ : Fin K → ℝ} (hh : ∀ k, 0 < hAbs_t k) (hκ : ∀ k, 0 ≤ κ k)
    {ν_rest ε δ : ℝ} (hν_rest : 0 ≤ ν_rest) (hε : 0 < ε)
    (hFeas0 : alignedRoundPrivacyProfile N₀ κ ν_rest ε 0 < δ)
    (hPeakInfeas :
      let lamPeak := peakAlignedAmplitude hK ρ_max hAbs_t κ
      let νPeak := ν_rest + alignedRoundPrivacySNR N₀ κ lamPeak
      δ < 2 * gaussianQ (ε / Real.sqrt νPeak - Real.sqrt νPeak / 2)) :
    let S : Set ℝ := {a : ℝ | a ∈ Set.Icc 0 (peakAlignedAmplitude hK ρ_max hAbs_t κ) ∧
      alignedRoundPrivacyProfile N₀ κ ν_rest ε a < δ}
    S.Nonempty ∧ ¬ ∃ m ∈ S, ∀ a ∈ S, a ≤ m := by
  let lamPeak := peakAlignedAmplitude hK ρ_max hAbs_t κ
  have hPeakPos : 0 < lamPeak := peakAlignedAmplitude_pos hK hρ_max hh hκ
  refine ⟨⟨0, ⟨⟨le_rfl, hPeakPos.le⟩, hFeas0⟩⟩, ?_⟩
  rintro ⟨m, ⟨⟨hm_nn, hm_le⟩, hm_lt⟩, hm_max⟩
  have hm_lt_peak : m < lamPeak := by
    rcases eq_or_lt_of_le hm_le with rfl | hlt
    · exfalso
      rw [alignedRoundPrivacyProfile_of_pos hN₀ hκ hν_rest ε hPeakPos] at hm_lt
      exact not_lt.mpr hm_lt.le hPeakInfeas
    · exact hlt
  have hcont := continuous_alignedRoundPrivacyProfile hN₀ hκ hν_rest hε m (Set.mem_Ici.mpr hm_nn)
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont
  obtain ⟨r, hr_pos, hr⟩ := hcont (δ - alignedRoundPrivacyProfile N₀ κ ν_rest ε m)
    (sub_pos.mpr hm_lt)
  let a₁ : ℝ := min (m + r / 2) lamPeak
  have hm_lt_a₁ : m < a₁ := lt_min (by linarith) hm_lt_peak
  have ha₁_nn : 0 ≤ a₁ := le_trans hm_nn hm_lt_a₁.le
  have ha₁_le_peak : a₁ ≤ lamPeak := min_le_right _ _
  have ha₁_dist : dist a₁ m < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hm_lt_a₁)]
    have hle : a₁ ≤ m + r / 2 := min_le_left _ _
    linarith
  have ha₁_prof : alignedRoundPrivacyProfile N₀ κ ν_rest ε a₁ < δ := by
    have hd := hr (show a₁ ∈ Set.Ici 0 from ha₁_nn) ha₁_dist
    rw [Real.dist_eq] at hd
    linarith [le_abs_self
      (alignedRoundPrivacyProfile N₀ κ ν_rest ε a₁ -
        alignedRoundPrivacyProfile N₀ κ ν_rest ε m)]
  have ha₁_le_m : a₁ ≤ m := hm_max a₁ ⟨⟨ha₁_nn, ha₁_le_peak⟩, ha₁_prof⟩
  exact absurd hm_lt_a₁ (not_lt.mpr ha₁_le_m)

/-- End-to-end multi-round aligned power-control theorem: if a $T$-round channel `C` uses
channel-inversion powers `alignedPower (C.hAbs t k) (lam t)` with positive channel gains,
peak-power-bounded amplitudes `lam t ≤ peakAlignedAmplitude`, and cumulative aligned SNR satisfying
the $(\varepsilon, \delta)$ Gaussian tail bound, then `C` simultaneously satisfies
`IsPeakPowerBounded`, roundwise `IsGradientAligned`, and concrete distributed-SGD
`IsFLDifferentiallyPrivate`. -/
theorem optimalAlignedChannel_isFLDifferentiallyPrivate {K T d : ℕ} {Sample : Type*}
    (hK : 0 < K) (C : FadingUplinkChannel K T)
    {ρ_max : ℝ} (hρ_max : 0 ≤ ρ_max) (hh : ∀ t k, 0 < C.hAbs t k)
    {lam : Fin T → ℝ} (hlam_nonneg : ∀ t, 0 ≤ lam t)
    (hρ_eq : ∀ t k, C.ρ t k = alignedPower (C.hAbs t k) (lam t))
    (hlam_peak : ∀ t, lam t ≤ peakAlignedAmplitude hK ρ_max (C.hAbs t) C.κ)
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    (hGradMeas : ∀ z : Sample, Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ gradF θ z))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hPrivSNR :
      let ν := ∑ t : Fin T, alignedRoundPrivacySNR C.N₀ C.κ (lam t)
      if ν ≤ 0 then max (1 - Real.exp ε) 0 ≤ δ
      else 2 * gaussianQ (ε / Real.sqrt ν - Real.sqrt ν / 2) ≤ δ) :
    IsPeakPowerBounded C ρ_max ∧
      (∀ t : Fin T, IsGradientAligned (C.ρ t) (C.hAbs t) (lam t)) ∧
      IsFLDifferentiallyPrivate C (sgdLocalGradSeq gradF η θ₀ lam) ε δ := by
  have hAlign : ∀ t : Fin T, IsGradientAligned (C.ρ t) (C.hAbs t) (lam t) := fun t k ↦ by
    rw [hρ_eq t k]
    exact sqrt_alignedPower_mul_hAbs (hh t k) (hlam_nonneg t)
  have hPeak : IsPeakPowerBounded C ρ_max := fun t k ↦ by
    rw [hρ_eq t k]
    exact (alignedPower_peakPower_iff_le_peakAlignedAmplitude hK hρ_max (hh t) C.hκ_nonneg
      (hlam_nonneg t)).mpr (hlam_peak t) k
  have hSNR_eq : cumulativePrivacySNR C =
      ∑ t : Fin T, alignedRoundPrivacySNR C.N₀ C.κ (lam t) := by
    rw [cumulativePrivacySNR_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact roundPrivacySNR_eq_aligned hK C t (hlam_nonneg t) (hAlign t)
  have hTailLe : IsPrivacyTailBoundedLe C ε δ := by
    rw [isPrivacyTailBoundedLe_iff, hSNR_eq]
    exact hPrivSNR
  exact ⟨hPeak, hAlign,
    sgd_isFLDifferentiallyPrivate_of_privacyTailBoundedLe C hGradMeas η θ₀ lam hε hTailLe⟩

/-! ### Hardware-impairment privacy benefit and concrete multi-round channel witnesses -/

private lemma two_mul_gaussianQ_lt_one_div_twenty_of_lt_nine {ν : ℝ}
    (hν_pos : 0 < ν) (hν_lt : ν < 9) :
    2 * gaussianQ ((25 : ℝ) / Real.sqrt ν - Real.sqrt ν / 2) < 1 / 20 := by
  have hsqrt_lt : Real.sqrt ν < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν_pos
  have harg_gt : (3 : ℝ) < 25 / Real.sqrt ν - Real.sqrt ν / 2 := by
    have hdiv : (25 / 3 : ℝ) < 25 / Real.sqrt ν :=
      div_lt_div_of_pos_left (by norm_num) hsqrt_pos hsqrt_lt
    linarith
  have hq_mono : gaussianQ (25 / Real.sqrt ν - Real.sqrt ν / 2) < gaussianQ 3 :=
    strictAnti_gaussianQ harg_gt
  have hq3 : gaussianQ 3 < (1 / 2 : ℝ) * Real.exp (-9 / 2) := by
    simpa [show -(3 : ℝ) ^ 2 / 2 = -9 / 2 by norm_num] using
      gaussianQ_lt_half_mul_exp_neg_sq_div_two (by norm_num : (0 : ℝ) < 3)
  have hexp92 : (20 : ℝ) ≤ Real.exp (9 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2) 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp_neg92 : Real.exp (-9 / 2) ≤ 1 / 20 := by
    rw [show (-9 / 2 : ℝ) = -(9 / 2) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hq3_lt : gaussianQ 3 < 1 / 40 := by linarith
  linarith

private lemma sectionV_highImpairment_roundSNR_lt (a : ℝ) :
    alignedRoundPrivacySNR (1 / 100) (fun _ : Fin 50 ↦ (1 / 10 : ℝ)) a < 4 / 5 := by
  unfold alignedRoundPrivacySNR
  have hsum : (∑ _k : Fin 50, (1 / 10 : ℝ)) = 5 := by norm_num
  rw [hsum]
  have hden : (0 : ℝ) < 1 / 100 + 5 * a ^ 2 := by nlinarith [sq_nonneg a]
  rw [div_lt_iff₀ hden]
  nlinarith [sq_nonneg a]

/-- Hardware-impairment benefit: at any positive aligned signal amplitude $\lambda > 0$,
non-ideal hardware ($\sum_{k=1}^K \kappa_k > 0$) strictly decreases the privacy SNR
$(\Delta^{(t)} / \sigma^{(t)})^2$ compared to ideal hardware ($\kappa_k = 0$). -/
theorem hardware_impairment_relaxes_privacy_snr {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    {κ : Fin K → ℝ} (hκ_pos : 0 < ∑ k : Fin K, κ k) {lam : ℝ} (hlam : 0 < lam) :
    alignedRoundPrivacySNR N₀ κ lam <
      alignedRoundPrivacySNR N₀ (fun _ : Fin K ↦ (0 : ℝ)) lam := by
  unfold alignedRoundPrivacySNR
  simp only [Finset.sum_const_zero, zero_mul, add_zero]
  have hnum : 0 < 4 * lam ^ 2 := by positivity
  have hden : N₀ < N₀ + (∑ k : Fin K, κ k) * lam ^ 2 := by nlinarith [sq_pos_of_pos hlam]
  exact div_lt_div_of_pos_left hnum hN₀ hden

/-- Concrete 50-device, 10-round low-impairment witness ($K = 50, T = 10, d \ge 1,
\rho_{\max} = 10\text{ dBm} = 10\text{ mW}, N_0 = -20\text{ dBm} = 10^{-2}\text{ mW},
\kappa_k = 10^{-2}, \varepsilon = 25, \delta = 0.05$): constructs a valid
`FadingUplinkChannel 50 10` at aligned amplitude $\lambda = 1/20$ with strictly smaller cumulative
privacy SNR than ideal hardware ($\nu = 80/9 < 10$), satisfying `IsPeakPowerBounded`,
`IsGradientAligned`, strict `IsPrivacyTailBounded`, and concrete distributed-SGD
`IsFLDifferentiallyPrivate`. -/
theorem sectionV_lowImpairment_channel_witness {d : ℕ} {Sample : Type*}
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    (hGradMeas : ∀ z : Sample, Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ gradF θ z))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    let K : ℕ := 50
    let T : ℕ := 10
    let ρ_max : ℝ := 10
    let N₀ : ℝ := 1 / 100
    let ε : ℝ := 25
    let δ : ℝ := 1 / 20
    let lam : ℝ := 1 / 20
    let C : FadingUplinkChannel K T :=
      { ρ := fun _ _ ↦ alignedPower 1 lam
        hAbs := fun _ _ ↦ 1
        κ := fun _ ↦ 1 / 100
        N₀ := N₀
        hρ_nonneg := fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
        hhAbs_nonneg := fun _ _ ↦ by norm_num
        hκ_nonneg := fun _ ↦ by norm_num
        hκ_lt_one := fun _ ↦ by norm_num
        hN₀_pos := by norm_num [N₀] }
    cumulativePrivacySNR C <
        (T : ℝ) * alignedRoundPrivacySNR N₀ (fun _ : Fin K ↦ 0) lam ∧
      IsPeakPowerBounded C ρ_max ∧
      (∀ t : Fin T, IsGradientAligned (C.ρ t) (C.hAbs t) lam) ∧
      IsPrivacyTailBounded C ε δ ∧
      IsFLDifferentiallyPrivate C (sgdLocalGradSeq gradF η θ₀ (fun _ ↦ lam)) ε δ := by
  intro K T ρ_max N₀ ε δ lam C
  have hAlign : ∀ t : Fin T, IsGradientAligned (C.ρ t) (C.hAbs t) lam := fun t k ↦
    sqrt_alignedPower_mul_hAbs (by norm_num) (by norm_num [lam])
  have hPeak : IsPeakPowerBounded C ρ_max := fun t k ↦ by
    dsimp [C, lam, ρ_max]
    rw [alignedPower_def]
    norm_num
  have hν_imp : cumulativePrivacySNR C = 80 / 9 := by
    have hsum : cumulativePrivacySNR C =
        ∑ _t : Fin T, alignedRoundPrivacySNR C.N₀ C.κ lam := by
      rw [cumulativePrivacySNR_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact roundPrivacySNR_eq_aligned (by decide) C t (by norm_num [lam]) (hAlign t)
    rw [hsum]
    norm_num [alignedRoundPrivacySNR, C, K, T, N₀, lam]
  have hν_ideal : (T : ℝ) * alignedRoundPrivacySNR N₀ (fun _ : Fin K ↦ 0) lam = 10 := by
    norm_num [alignedRoundPrivacySNR, K, T, N₀, lam]
  have hTail : IsPrivacyTailBounded C ε δ := by
    rw [isPrivacyTailBounded_iff_of_pos (by linarith : 0 < cumulativePrivacySNR C), hν_imp]
    exact two_mul_gaussianQ_lt_one_div_twenty_of_lt_nine (by norm_num) (by norm_num)
  exact ⟨by linarith, hPeak, hAlign, hTail,
    sgd_isFLDifferentiallyPrivate_of_privacyTailBounded C hGradMeas η θ₀ (fun _ ↦ lam)
      (by norm_num [ε]) hTail⟩

/-- Concrete 50-device, 10-round high-impairment peak-power-limited witness ($K = 50, T = 10,
\rho_{\max} = 10\text{ dBm} = 10\text{ mW}, N_0 = -20\text{ dBm} = 10^{-2}\text{ mW},
\kappa_k = 0.1, \varepsilon = 25, \delta = 0.05$): because hardware distortion bounds every round's
privacy SNR below $4 / (50 \cdot 0.1) = 4/5$ (so the 10-round SNR is $< 8$),
`optimalAlignedAmplitude` equals `peakAlignedAmplitude` on every round (showing that for
$\kappa = 0.1$ transmit power is determined solely by the peak power constraint) and the resulting
10-round channel is $(\varepsilon, \delta)$-DP for concrete distributed SGD. -/
theorem sectionV_highImpairment_peakLimited_witness {d : ℕ} {Sample : Type*}
    {hAbs : Fin 10 → Fin 50 → ℝ} (hh : ∀ t k, 0 < hAbs t k)
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    (hGradMeas : ∀ z : Sample, Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ gradF θ z))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    let K : ℕ := 50
    let T : ℕ := 10
    let ρ_max : ℝ := 10
    let N₀ : ℝ := 1 / 100
    let κVec : Fin K → ℝ := fun _ ↦ 1 / 10
    let ε : ℝ := 25
    let δ : ℝ := 1 / 20
    let lamPeak : Fin T → ℝ := fun t ↦ peakAlignedAmplitude (by decide) ρ_max (hAbs t) κVec
    let C : FadingUplinkChannel K T :=
      { ρ := fun t k ↦ alignedPower (hAbs t k) (lamPeak t)
        hAbs := hAbs
        κ := κVec
        N₀ := N₀
        hρ_nonneg := fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
        hhAbs_nonneg := fun t k ↦ (hh t k).le
        hκ_nonneg := fun _ ↦ by norm_num [κVec]
        hκ_lt_one := fun _ ↦ by norm_num [κVec]
        hN₀_pos := by norm_num [N₀] }
    (∀ (t : Fin T) {ν_rest : ℝ}, 0 ≤ ν_rest → ν_rest ≤ 36 / 5 →
      optimalAlignedAmplitude (by decide) N₀ ρ_max (hAbs t) κVec ν_rest ε δ = lamPeak t) ∧
      IsPeakPowerBounded C ρ_max ∧
      (∀ t : Fin T, IsGradientAligned (C.ρ t) (C.hAbs t) (lamPeak t)) ∧
      IsPrivacyTailBounded C ε δ ∧
      IsFLDifferentiallyPrivate C (sgdLocalGradSeq gradF η θ₀ lamPeak) ε δ := by
  intro K T ρ_max N₀ κVec ε δ lamPeak C
  have hOptPeak : ∀ (t : Fin T) {ν_rest : ℝ}, 0 ≤ ν_rest → ν_rest ≤ 36 / 5 →
      optimalAlignedAmplitude (by decide) N₀ ρ_max (hAbs t) κVec ν_rest ε δ = lamPeak t := by
    intro t ν_rest hν_nn hν_le
    refine optimalAlignedAmplitude_eq_peak_of_feasible (by decide)
      (by norm_num [N₀]) (by norm_num [ρ_max]) (hh t) (fun _ ↦ by norm_num [κVec]) hν_nn ?_
    have hPos : 0 < lamPeak t :=
      peakAlignedAmplitude_pos (by decide) (by norm_num [ρ_max]) (hh t)
        (fun _ ↦ by norm_num [κVec])
    have hsnr_pos : 0 < alignedRoundPrivacySNR N₀ κVec (lamPeak t) := by
      unfold alignedRoundPrivacySNR
      have hsum : (∑ _k : Fin K, κVec _k) = 5 := by norm_num [K, κVec]
      rw [hsum]
      exact div_pos (by positivity) (by dsimp [N₀]; nlinarith [sq_nonneg (lamPeak t)])
    have hν_tot_pos : 0 < ν_rest + alignedRoundPrivacySNR N₀ κVec (lamPeak t) := by linarith
    have hν_tot_lt : ν_rest + alignedRoundPrivacySNR N₀ κVec (lamPeak t) < 9 := by
      linarith [sectionV_highImpairment_roundSNR_lt (lamPeak t)]
    exact (two_mul_gaussianQ_lt_one_div_twenty_of_lt_nine hν_tot_pos hν_tot_lt).le
  have hlam_pos : ∀ t : Fin T, 0 < lamPeak t := fun t ↦
    peakAlignedAmplitude_pos (by decide) (by norm_num [ρ_max]) (hh t) (fun _ ↦ by norm_num [κVec])
  have hAlign : ∀ t : Fin T, IsGradientAligned (C.ρ t) (C.hAbs t) (lamPeak t) := fun t k ↦
    sqrt_alignedPower_mul_hAbs (hh t k) (hlam_pos t).le
  have hPeak : IsPeakPowerBounded C ρ_max := fun t k ↦
    (alignedPower_peakPower_iff_le_peakAlignedAmplitude (by decide) (by norm_num [ρ_max])
      (hh t) (fun _ ↦ by norm_num [κVec]) (hlam_pos t).le).mpr le_rfl k
  have hSNR_eq : cumulativePrivacySNR C =
      ∑ t : Fin T, alignedRoundPrivacySNR N₀ κVec (lamPeak t) := by
    rw [cumulativePrivacySNR_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact roundPrivacySNR_eq_aligned (by decide) C t (hlam_pos t).le (hAlign t)
  have hSNR_pos : 0 < cumulativePrivacySNR C := by
    rw [hSNR_eq]
    refine Finset.sum_pos (fun t _ ↦ ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩)
    unfold alignedRoundPrivacySNR
    have hsum : (∑ _k : Fin K, κVec _k) = 5 := by norm_num [K, κVec]
    rw [hsum]
    exact div_pos (by have := hlam_pos t; positivity)
      (by dsimp [N₀]; nlinarith [sq_nonneg (lamPeak t)])
  have hSNR_lt8 : cumulativePrivacySNR C < 8 := by
    rw [hSNR_eq]
    calc
      (∑ t : Fin T, alignedRoundPrivacySNR N₀ κVec (lamPeak t))
        < ∑ _t : Fin T, (4 / 5 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩)
            fun t _ ↦ sectionV_highImpairment_roundSNR_lt (lamPeak t)
      _ = 8 := by norm_num [T]
  have hTail : IsPrivacyTailBounded C ε δ := by
    rw [isPrivacyTailBounded_iff_of_pos hSNR_pos]
    exact two_mul_gaussianQ_lt_one_div_twenty_of_lt_nine hSNR_pos (by linarith)
  exact ⟨hOptPeak, hPeak, hAlign, hTail,
    sgd_isFLDifferentiallyPrivate_of_privacyTailBounded C hGradMeas η θ₀ lamPeak
      (by norm_num [ε]) hTail⟩

/-- Concrete Section V $\kappa = 0.1$ distortion-saturation theorem ($K = 50$, $N_0 = -20\text{ dBm}
= 10^{-2}\text{ mW}$, $\kappa_k = 0.1$, $\varepsilon = 25$, $\delta = 0.05$): for every prior-round
cumulative privacy SNR $\nu_{\mathrm{rest}} \in [0, 36/5]$ and every aligned amplitude $a \ge 0$,
`alignedRoundPrivacyProfile N₀ κVec ν_rest ε a < δ`, so no finite positive privacy root
$\lambda_{\mathrm{p}}^{(t)}$ attaining equality $= \delta$ exists. -/
theorem sectionV_highImpairment_no_finite_privacyRoot :
    let K : ℕ := 50
    let N₀ : ℝ := 1 / 100
    let κVec : Fin K → ℝ := fun _ ↦ 1 / 10
    let ε : ℝ := 25
    let δ : ℝ := 1 / 20
    ∀ {ν_rest : ℝ}, 0 ≤ ν_rest → ν_rest ≤ 36 / 5 →
      (∀ a : ℝ, 0 ≤ a → alignedRoundPrivacyProfile N₀ κVec ν_rest ε a < δ) ∧
        ¬ ∃ lamPriv : ℝ, 0 < lamPriv ∧
          (let νP := ν_rest + alignedRoundPrivacySNR N₀ κVec lamPriv
           2 * gaussianQ (ε / Real.sqrt νP - Real.sqrt νP / 2) = δ) := by
  intro K N₀ κVec ε δ ν_rest hν_nn hν_le
  have hall : ∀ a : ℝ, 0 ≤ a → alignedRoundPrivacyProfile N₀ κVec ν_rest ε a < δ := by
    intro a ha
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hsnr0 : alignedRoundPrivacySNR N₀ κVec 0 = 0 := by
        simp [alignedRoundPrivacySNR_def]
      rcases eq_or_lt_of_le hν_nn with hν0 | hν_pos
      · rw [← hν0]
        have h1lt : 1 - Real.exp ε ≤ 0 := by
          linarith [Real.one_lt_exp_iff.mpr (by norm_num [ε] : (0 : ℝ) < ε)]
        simp [alignedRoundPrivacyProfile, hsnr0, max_eq_right h1lt, δ]
      · have hν_tot_pos : 0 < ν_rest + alignedRoundPrivacySNR N₀ κVec 0 := by linarith
        have hν_tot_lt : ν_rest + alignedRoundPrivacySNR N₀ κVec 0 < 9 := by
          linarith [sectionV_highImpairment_roundSNR_lt 0]
        simp only [alignedRoundPrivacyProfile, not_le.mpr hν_tot_pos]
        exact two_mul_gaussianQ_lt_one_div_twenty_of_lt_nine hν_tot_pos hν_tot_lt
    · rw [alignedRoundPrivacyProfile_of_pos (by norm_num [N₀]) (fun _ ↦ by norm_num [κVec])
        hν_nn ε ha_pos]
      have hsnr_pos : 0 < alignedRoundPrivacySNR N₀ κVec a := by
        unfold alignedRoundPrivacySNR
        have hsum : (∑ _k : Fin K, κVec _k) = 5 := by norm_num [K, κVec]
        rw [hsum]
        exact div_pos (by positivity) (by dsimp [N₀]; nlinarith [sq_nonneg a])
      have hν_tot_pos : 0 < ν_rest + alignedRoundPrivacySNR N₀ κVec a := by linarith
      have hν_tot_lt : ν_rest + alignedRoundPrivacySNR N₀ κVec a < 9 := by
        linarith [sectionV_highImpairment_roundSNR_lt a]
      exact two_mul_gaussianQ_lt_one_div_twenty_of_lt_nine hν_tot_pos hν_tot_lt
  refine ⟨hall, ?_⟩
  rintro ⟨lamPriv, hlam_pos, hEq⟩
  have hlt := hall lamPriv hlam_pos.le
  rw [alignedRoundPrivacyProfile_of_pos (by norm_num [N₀]) (fun _ ↦ by norm_num [κVec])
    hν_nn ε hlam_pos] at hlt
  linarith

/-- Concrete Section V $\kappa = 0.01$ vs. ideal $\kappa = 0$ operating-regime witness ($K = 50,
T = 10, \rho_{\max} = 10\text{ dBm} = 10\text{ mW}, N_0 = -20\text{ dBm} = 10^{-2}\text{ mW},
\varepsilon = 25, \delta = 0.05$) at aligned amplitude $\lambda = 1/10$: the hardware-impaired
channel ($\kappa = 0.01$, $\nu = 80/3$) satisfies peak power, gradient alignment, strict
`IsPrivacyTailBounded`, and concrete distributed-SGD `IsFLDifferentiallyPrivate`, whereas the
ideal-hardware channel ($\kappa = 0$, $\nu = 40$) at the same transmit amplitude $\lambda = 1/10$
violates both `IsPrivacyTailBounded` and `IsPrivacyTailBoundedLe`. -/
theorem sectionV_lowImpairment_beats_ideal_tail_witness {d : ℕ} {Sample : Type*}
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    (hGradMeas : ∀ z : Sample, Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ gradF θ z))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    let K : ℕ := 50
    let T : ℕ := 10
    let ρ_max : ℝ := 10
    let N₀ : ℝ := 1 / 100
    let ε : ℝ := 25
    let δ : ℝ := 1 / 20
    let lam : ℝ := 1 / 10
    let C_imp : FadingUplinkChannel K T :=
      { ρ := fun _ _ ↦ alignedPower 1 lam
        hAbs := fun _ _ ↦ 1
        κ := fun _ ↦ 1 / 100
        N₀ := N₀
        hρ_nonneg := fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
        hhAbs_nonneg := fun _ _ ↦ by norm_num
        hκ_nonneg := fun _ ↦ by norm_num
        hκ_lt_one := fun _ ↦ by norm_num
        hN₀_pos := by norm_num [N₀] }
    let C_ideal : FadingUplinkChannel K T :=
      { ρ := fun _ _ ↦ alignedPower 1 lam
        hAbs := fun _ _ ↦ 1
        κ := fun _ ↦ 0
        N₀ := N₀
        hρ_nonneg := fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
        hhAbs_nonneg := fun _ _ ↦ by norm_num
        hκ_nonneg := fun _ ↦ by norm_num
        hκ_lt_one := fun _ ↦ by norm_num
        hN₀_pos := by norm_num [N₀] }
    cumulativePrivacySNR C_imp < cumulativePrivacySNR C_ideal ∧
      (IsPeakPowerBounded C_imp ρ_max ∧ IsPeakPowerBounded C_ideal ρ_max) ∧
      ((∀ t : Fin T, IsGradientAligned (C_imp.ρ t) (C_imp.hAbs t) lam) ∧
        (∀ t : Fin T, IsGradientAligned (C_ideal.ρ t) (C_ideal.hAbs t) lam)) ∧
      IsPrivacyTailBounded C_imp ε δ ∧
      IsFLDifferentiallyPrivate C_imp (sgdLocalGradSeq gradF η θ₀ (fun _ ↦ lam)) ε δ ∧
      (¬ IsPrivacyTailBounded C_ideal ε δ ∧ ¬ IsPrivacyTailBoundedLe C_ideal ε δ) := by
  intro K T ρ_max N₀ ε δ lam C_imp C_ideal
  have hAlign_imp : ∀ t : Fin T, IsGradientAligned (C_imp.ρ t) (C_imp.hAbs t) lam := fun t k ↦
    sqrt_alignedPower_mul_hAbs (by norm_num) (by norm_num [lam])
  have hAlign_ideal : ∀ t : Fin T, IsGradientAligned (C_ideal.ρ t) (C_ideal.hAbs t) lam :=
    fun t k ↦ sqrt_alignedPower_mul_hAbs (by norm_num) (by norm_num [lam])
  have hPeak_imp : IsPeakPowerBounded C_imp ρ_max := fun t k ↦ by
    dsimp [C_imp, lam, ρ_max]
    rw [alignedPower_def]
    norm_num
  have hPeak_ideal : IsPeakPowerBounded C_ideal ρ_max := fun t k ↦ by
    dsimp [C_ideal, lam, ρ_max]
    rw [alignedPower_def]
    norm_num
  have hν_imp : cumulativePrivacySNR C_imp = 80 / 3 := by
    have hsum : cumulativePrivacySNR C_imp =
        ∑ _t : Fin T, alignedRoundPrivacySNR C_imp.N₀ C_imp.κ lam := by
      rw [cumulativePrivacySNR_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact roundPrivacySNR_eq_aligned (by decide) C_imp t (by norm_num [lam]) (hAlign_imp t)
    rw [hsum]
    norm_num [alignedRoundPrivacySNR, C_imp, K, T, N₀, lam]
  have hν_ideal : cumulativePrivacySNR C_ideal = 40 := by
    have hsum : cumulativePrivacySNR C_ideal =
        ∑ _t : Fin T, alignedRoundPrivacySNR C_ideal.N₀ C_ideal.κ lam := by
      rw [cumulativePrivacySNR_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact roundPrivacySNR_eq_aligned (by decide) C_ideal t (by norm_num [lam]) (hAlign_ideal t)
    rw [hsum]
    norm_num [alignedRoundPrivacySNR, C_ideal, K, T, N₀, lam]
  have hTail_imp : IsPrivacyTailBounded C_imp ε δ := by
    rw [isPrivacyTailBounded_iff_of_pos (by linarith : 0 < cumulativePrivacySNR C_imp), hν_imp]
    let x : ℝ := ε / Real.sqrt (80 / 3) - Real.sqrt (80 / 3) / 2
    have hs_pos : 0 < Real.sqrt (80 / 3) := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : Real.sqrt (80 / 3) ^ 2 = 80 / 3 := Real.sq_sqrt (by norm_num)
    have hx_eq : x = (35 / 3 : ℝ) / Real.sqrt (80 / 3) := by
      dsimp [x, ε]
      field_simp [hs_pos.ne']
      nlinarith [hs_sq]
    have hx_sq : x ^ 2 = 245 / 48 := by
      rw [hx_eq, div_pow, hs_sq]
      norm_num
    have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hx_pos : 0 < x := by
      rw [hx_eq]
      positivity
    have h5x : 5 < x * Real.sqrt (2 * Real.pi) := by
      have hsq_lt : (5 : ℝ) ^ 2 < (x * Real.sqrt (2 * Real.pi)) ^ 2 := by
        rw [mul_pow, hx_sq, Real.sq_sqrt (by positivity)]
        nlinarith [Real.pi_gt_three]
      nlinarith [mul_pos hx_pos hsp_pos]
    have hexp52 : (10 : ℝ) ≤ Real.exp (5 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hexp_x : Real.exp (-x ^ 2 / 2) < 1 / 10 := by
      have hle : Real.exp (-x ^ 2 / 2) < Real.exp (-(5 / 2 : ℝ)) := by
        rw [Real.exp_lt_exp, hx_sq]
        norm_num
      have hinv : Real.exp (-(5 / 2 : ℝ)) ≤ 1 / 10 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      linarith
    have hmills := mul_gaussianQ_lt_gaussianPDFReal x
    rw [gaussianPDFReal_def] at hmills
    simp only [NNReal.coe_one, mul_one, sub_zero] at hmills
    have h5q : 5 * gaussianQ x < Real.exp (-x ^ 2 / 2) := by
      calc
        5 * gaussianQ x < (x * Real.sqrt (2 * Real.pi)) * gaussianQ x :=
            mul_lt_mul_of_pos_right h5x (gaussianQ_pos x)
        _ = Real.sqrt (2 * Real.pi) * (x * gaussianQ x) := by ring
        _ < Real.sqrt (2 * Real.pi) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) :=
            mul_lt_mul_of_pos_left hmills hsp_pos
        _ = Real.exp (-x ^ 2 / 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hsp_pos.ne', one_mul]
    have hq_lt : gaussianQ x < 1 / 50 := by linarith
    dsimp [x, δ] at hq_lt ⊢
    linarith
  have hNotLe_ideal : ¬ IsPrivacyTailBoundedLe C_ideal ε δ := by
    rw [isPrivacyTailBoundedLe_iff_of_pos (by linarith : 0 < cumulativePrivacySNR C_ideal),
      hν_ideal]
    let x₀ : ℝ := ε / Real.sqrt 40 - Real.sqrt 40 / 2
    have hs40_pos : 0 < Real.sqrt 40 := Real.sqrt_pos.mpr (by norm_num)
    have hs40_sq : Real.sqrt 40 ^ 2 = 40 := Real.sq_sqrt (by norm_num)
    have hx₀_eq : x₀ = 5 / Real.sqrt 40 := by
      dsimp [x₀, ε]
      field_simp [hs40_pos.ne']
      nlinarith [hs40_sq]
    have hx₀_pos : 0 < x₀ := by
      rw [hx₀_eq]
      positivity
    have hx₀_sq : x₀ ^ 2 = 5 / 8 := by
      rw [hx₀_eq, div_pow, hs40_sq]
      norm_num
    have hx₀_lt1 : x₀ < 1 := by nlinarith
    have hq_mono : gaussianQ 1 < gaussianQ x₀ := strictAnti_gaussianQ hx₀_lt1
    have hq1_gt : (1 / 12 : ℝ) < gaussianQ 1 := by
      have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 1
      rw [gaussianPDFReal_def] at hbirn
      simp only [NNReal.coe_one, mul_one, sub_zero, one_pow] at hbirn
      have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hsp_lt : Real.sqrt (2 * Real.pi) < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith [Real.pi_lt_four]
      have hinv_eq : Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ = 1 :=
        mul_inv_cancel₀ hsp_pos.ne'
      have hinv_gt : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
        nlinarith [inv_pos.mpr hsp_pos]
      have hexp_lb : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        have h := Real.add_one_le_exp (-1 / 2 : ℝ)
        linarith
      have hnum_gt : (1 / 3 : ℝ) < 2 * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-1 / 2 : ℝ)) := by
        nlinarith
      have hs5_lt : Real.sqrt (1 + 4 : ℝ) < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hden_pos : 0 < Real.sqrt (1 + 4 : ℝ) + 1 := by positivity
      have hden_lt : Real.sqrt (1 + 4 : ℝ) + 1 < 4 := by linarith
      have hfrac : (1 / 12 : ℝ) < 2 * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-1 / 2 : ℝ)) / (Real.sqrt (1 + 4 : ℝ) + 1) := by
        rw [lt_div_iff₀ hden_pos]
        have hmul : (1 / 12 : ℝ) * (Real.sqrt (1 + 4 : ℝ) + 1) < 1 / 3 := by
          have := mul_lt_mul_of_pos_left hden_lt (by norm_num : (0 : ℝ) < 1 / 12)
          linarith
        linarith
      linarith
    intro hle
    dsimp [x₀, δ] at hq_mono hle
    linarith
  exact ⟨by linarith, ⟨hPeak_imp, hPeak_ideal⟩, ⟨hAlign_imp, hAlign_ideal⟩, hTail_imp,
    sgd_isFLDifferentiallyPrivate_of_privacyTailBounded C_imp hGradMeas η θ₀ (fun _ ↦ lam)
      (by norm_num [ε]) hTail_imp,
    ⟨fun h ↦ hNotLe_ideal h.le, hNotLe_ideal⟩⟩

end OptimalPowerAllocation

end

end Papers.arxiv_2102_10639
