module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Qua Nguyen, Taejoon Kim, "Joint Delay
   and Phase Precoding Under True-Time Delay Constraints for THz Massive MIMO", arXiv:2111.10365
   (v1), https://arxiv.org/abs/2111.10365. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10365.ClosedFormSolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Comparison with Prior Fixed-PS TTD Precoding, Selection Criteria, and Simulation Benchmark

This module formalizes the comparison between the closed-form joint phase-shifter (PS) and
true-time delay (TTD) solution and prior fixed-PS TTD precoding, the antenna-count and delay
selection criteria (13)--(14) together with their worst-case and angle-spread reductions, and
the numerical simulation benchmark witness from Sections V and VI of Dang Qua
Nguyen and Taejoon Kim, *Joint Delay and Phase Precoding Under True-Time Delay Constraints for
THz Massive MIMO* (`arXiv:2111.10365v4`), under standard Lean axioms.

## Main declarations

* `priorPSPhase`, `priorTTDDelay`, `priorNormDelay`, `clippedPriorTTDDelay`: fixed PS phase
  $-n \psi_c$, prior TTD delay $(m + 1) N \psi_c / (2 f_c)$, normalized prior delay, and
  hardware-clipped prior delay $\min(t_m, t_{\max})$ (0-indexed in `m` and `n`).
* `optTTDDelay_lt_priorTTDDelay`, `optTTDDelay_eq_unclipped_of_priorTTDDelay_le`: strict delay
  advantage of `optTTDDelay` over `priorTTDDelay` and unclipped branch activation whenever
  `priorTTDDelay ≤ tmax`.
* `hybridArrayGain_opt_eq_subarraySum`, `hybridArrayGain_prior_eq_subarraySum`,
  `arrayGain_opt_eq_arrayGain_prior`, `avgHybridArrayGain_opt_eq_prior`: exact reduction of both
  unclipped schemes to the common subarray sum and resulting equality of per-subcarrier and
  subcarrier-averaged array gains whenever all prior delays stay within `tmax`.
* `ntSelectionBound`, `tmaxSelectionBound`, `nt_le_ntSelectionBound_iff_tmaxSelectionBound_le`,
  `tmaxSelectionBound_le_iff_unclippedThreshold`, `nt_le_ntSelectionBound_iff_unclippedThreshold`:
  transmit-antenna and maximum-delay selection criteria (13)--(14) and their equivalence with the
  unclipped regime threshold.
* `unclippedThreshold_forall_of_last`, `tmaxSelectionBound_le_forall_of_last`,
  `ntSelectionBound_le_forall_of_last`, `tmaxSelectionBound_le_of_mem_Icc`,
  `nt_le_ntSelectionBound_of_mem_Icc`: worst-case reduction to `m = M - 1` and angle-spread
  sufficiency on `[ψmin, ψmax]` via `ψmax`.
* `benchFc`, `benchB`, `benchPsi`, `sectionVI_benchmark_witness`: exact THz wideband massive MIMO
  benchmark witness (`fc = 300e9`, `B = 30e9`, `K = 129`, `M = 16`, `N = 16`, `ψc = 4 / 5`)
  contrasting `tmax ∈ {330e-12, 340e-12, 350e-12}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.10365v4`):
* Section V: `priorPSPhase`, `priorTTDDelay`, `priorNormDelay`,
  `clippedPriorTTDDelay`, `optTTDDelay_lt_priorTTDDelay`,
  `optTTDDelay_eq_unclipped_of_priorTTDDelay_le`, `hybridArrayGain_opt_eq_subarraySum`,
  `hybridArrayGain_prior_eq_subarraySum`, `arrayGain_opt_eq_arrayGain_prior`,
  `avgHybridArrayGain_opt_eq_prior`.
* Section V: `ntSelectionBound`,
  `tmaxSelectionBound`, `nt_le_ntSelectionBound_iff_tmaxSelectionBound_le`,
  `tmaxSelectionBound_le_iff_unclippedThreshold`, `nt_le_ntSelectionBound_iff_unclippedThreshold`,
  `unclippedThreshold_forall_of_last`, `tmaxSelectionBound_le_forall_of_last`,
  `ntSelectionBound_le_forall_of_last`, `tmaxSelectionBound_le_of_mem_Icc`,
  `nt_le_ntSelectionBound_of_mem_Icc`.
* Section VI: `benchFc`, `benchB`, `benchPsi`,
  `sectionVI_benchmark_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_10365

open scoped Matrix

/-! ### Comparison with Prior Fixed-PS TTD Precoding -/

section PriorComparison

/-- Fixed phase-shifter (PS) value $x_{n,m} = -n \psi_c$ (0-indexed in `n`) from the prior
non-joint TTD precoding scheme. -/
def priorPSPhase (ψc : ℝ) (n : ℕ) : ℝ :=
  -(n : ℝ) * ψc

/-- Definitional unfolding lemma for `priorPSPhase`. -/
theorem priorPSPhase_def (ψc : ℝ) (n : ℕ) :
    priorPSPhase ψc n = -(n : ℝ) * ψc :=
  rfl

/-- TTD time delay $t_m = (m + 1) \frac{N \psi_c}{2 f_c}$ (0-indexed in `m`) from the prior
fixed-PS TTD precoding scheme. -/
noncomputable def priorTTDDelay (fc : ℝ) (N : ℕ) (ψc : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * (N : ℝ) * ψc / (2 * fc)

/-- Definitional unfolding lemma for `priorTTDDelay`. -/
theorem priorTTDDelay_def (fc : ℝ) (N : ℕ) (ψc : ℝ) (m : ℕ) :
    priorTTDDelay fc N ψc m = ((m : ℝ) + 1) * (N : ℝ) * ψc / (2 * fc) :=
  rfl

/-- Non-negativity of `priorTTDDelay` when `0 < fc` and `0 ≤ ψc`. -/
theorem priorTTDDelay_nonneg {fc : ℝ} (N : ℕ) (hfc : 0 < fc) {ψc : ℝ} (hψ : 0 ≤ ψc) (m : ℕ) :
    0 ≤ priorTTDDelay fc N ψc m := by
  rw [priorTTDDelay_def]
  positivity

/-- Normalized TTD delay $\vartheta_m = 2 f_c t_m$ for the prior fixed-PS scheme. -/
noncomputable def priorNormDelay (fc : ℝ) (N : ℕ) (ψc : ℝ) (m : ℕ) : ℝ :=
  normDelay fc (priorTTDDelay fc N ψc m)

/-- Definitional unfolding lemma for `priorNormDelay`. -/
theorem priorNormDelay_def (fc : ℝ) (N : ℕ) (ψc : ℝ) (m : ℕ) :
    priorNormDelay fc N ψc m = normDelay fc (priorTTDDelay fc N ψc m) :=
  rfl

/-- When `fc ≠ 0`, `priorNormDelay fc N ψc m` simplifies to `((m : ℝ) + 1) * N * ψc`. -/
theorem priorNormDelay_eq {fc : ℝ} (N : ℕ) (hfc : fc ≠ 0) (ψc : ℝ) (m : ℕ) :
    priorNormDelay fc N ψc m = ((m : ℝ) + 1) * (N : ℝ) * ψc := by
  rw [priorNormDelay_def, normDelay_def, priorTTDDelay_def]
  field_simp

/-- Clipped TTD time delay $\min(t_m, t_{\max})$ obtained by clamping `priorTTDDelay` at `tmax`. -/
noncomputable def clippedPriorTTDDelay (fc : ℝ) (N : ℕ) (ψc tmax : ℝ) (m : ℕ) : ℝ :=
  min (priorTTDDelay fc N ψc m) tmax

/-- Definitional unfolding lemma for `clippedPriorTTDDelay`. -/
theorem clippedPriorTTDDelay_def (fc : ℝ) (N : ℕ) (ψc tmax : ℝ) (m : ℕ) :
    clippedPriorTTDDelay fc N ψc tmax m = min (priorTTDDelay fc N ψc m) tmax :=
  rfl

/-- Box feasibility `clippedPriorTTDDelay fc N ψc tmax m ∈ Set.Icc 0 tmax` when `0 < fc`,
`0 ≤ ψc`, and `0 ≤ tmax`. -/
theorem clippedPriorTTDDelay_mem_Icc {fc : ℝ} (N : ℕ) (hfc : 0 < fc) {ψc tmax : ℝ}
    (hψ : 0 ≤ ψc) (ht : 0 ≤ tmax) (m : ℕ) :
    clippedPriorTTDDelay fc N ψc tmax m ∈ Set.Icc 0 tmax := by
  rw [clippedPriorTTDDelay_def, Set.mem_Icc]
  exact ⟨le_min (priorTTDDelay_nonneg N hfc hψ m) ht, min_le_right _ _⟩

/-- The closed-form optimal delay `optTTDDelay` is strictly smaller than `priorTTDDelay`
whenever `0 < fc` and `0 < ψc`. -/
theorem optTTDDelay_lt_priorTTDDelay {fc : ℝ} (M N : ℕ) (hfc : 0 < fc) {ψc : ℝ}
    (hψ : 0 < ψc) (tmax : ℝ) (m : Fin M) :
    optTTDDelay fc M N ψc tmax m < priorTTDDelay fc N ψc m := by
  rw [optTTDDelay_def, priorTTDDelay_def]
  have h4fc : 0 < 4 * fc := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hnum_lt : ((2 * (m : ℝ) + 1) * N - 1) * ψc < 2 * ((m : ℝ) + 1) * (N : ℝ) * ψc := by
    nlinarith
  have hdiv_lt :
      (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc <
        ((m : ℝ) + 1) * (N : ℝ) * ψc / (2 * fc) := by
    rw [show (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc =
          (((2 * (m : ℝ) + 1) * N - 1) * ψc) / (4 * fc) by ring,
      show ((m : ℝ) + 1) * (N : ℝ) * ψc / (2 * fc) =
          (2 * ((m : ℝ) + 1) * (N : ℝ) * ψc) / (4 * fc) by field_simp; ring]
    exact div_lt_div_of_pos_right hnum_lt h4fc
  split_ifs with h
  · exact hdiv_lt
  · push Not at h
    have ht_lt : tmax < (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc := by
      rw [show (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc =
          (((2 * (m : ℝ) + 1) * N - 1) * ψc) / (4 * fc) by ring]
      exact (lt_div_iff₀ h4fc).mpr (by linarith)
    exact lt_trans ht_lt hdiv_lt

/-- Whenever `priorTTDDelay fc N ψc m ≤ tmax` (with `0 < fc` and `0 ≤ ψc`), the unclipped branch
condition holds, `optTTDDelay` takes its unclipped formula, and `clippedPriorTTDDelay` matches
`priorTTDDelay`. -/
theorem optTTDDelay_eq_unclipped_of_priorTTDDelay_le {fc : ℝ} (M N : ℕ) (hfc : 0 < fc)
    {ψc tmax : ℝ} (hψ : 0 ≤ ψc) (m : Fin M) (hle : priorTTDDelay fc N ψc m ≤ tmax) :
    (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) ∧
      optTTDDelay fc M N ψc tmax m = (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc ∧
      clippedPriorTTDDelay fc N ψc tmax m = priorTTDDelay fc N ψc m := by
  have hle' := hle
  rw [priorTTDDelay_def] at hle'
  have h2fc : 0 < 2 * fc := by positivity
  have hmul : ((m : ℝ) + 1) * (N : ℝ) * ψc ≤ 2 * fc * tmax := by
    linarith [(div_le_iff₀ h2fc).mp hle']
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hthresh : ((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax := by nlinarith
  refine ⟨hthresh, ?_, ?_⟩
  · rw [optTTDDelay_def, ite_eq_left hthresh]
  · rw [clippedPriorTTDDelay_def, min_eq_left hle]

private lemma norm_exp_I_mul_pi_mul (φ : ℝ) :
    ‖Complex.exp (Complex.I * (Real.pi : ℂ) * (φ : ℂ))‖ = 1 := by
  have harg : Complex.I * (Real.pi : ℂ) * (φ : ℂ) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma hybridArrayGainFromNormDelay_eq_subarraySum_of_phase_eq {ζ ψc : ℝ} {M N : ℕ}
    (hM : 0 < M) (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) (φ : ℝ)
    (hphase : ∀ (m : Fin M) (n : Fin N),
      ζ * pathPhaseCoeff M N ψc m n + x m n - ζ * ϑ m =
        φ + (ζ - 1) * (n : ℝ) * ψc) :
    hybridArrayGainFromNormDelay ζ ψc M N x ϑ =
      (1 / (N : ℝ)) *
        ‖∑ n : Fin N, Complex.exp (Complex.I * Real.pi * ((ζ - 1) * (n : ℝ) * ψc))‖ := by
  rw [hybridArrayGainFromNormDelay_def]
  have hterm : ∀ (m : Fin M) (n : Fin N),
      Complex.exp (Complex.I * Real.pi * (ζ * pathPhaseCoeff M N ψc m n + x m n - ζ * ϑ m)) =
        Complex.exp (Complex.I * (Real.pi : ℂ) * (φ : ℂ)) *
          Complex.exp (Complex.I * Real.pi * ((ζ - 1) * (n : ℝ) * ψc)) := by
    intro m n
    rw [← Complex.exp_add]
    congr 1
    have hc : (ζ * pathPhaseCoeff M N ψc m n + x m n - ζ * ϑ m : ℂ) =
        ((φ + (ζ - 1) * (n : ℝ) * ψc : ℝ) : ℂ) := by
      exact_mod_cast hphase m n
    push_cast at hc ⊢
    linear_combination (Complex.I * (Real.pi : ℂ)) * hc
  have hsum :
      (∑ m : Fin M, ∑ n : Fin N,
          Complex.exp (Complex.I * Real.pi *
            (ζ * pathPhaseCoeff M N ψc m n + x m n - ζ * ϑ m))) =
        Complex.exp (Complex.I * (Real.pi : ℂ) * (φ : ℂ)) *
          ((M : ℂ) *
            ∑ n : Fin N, Complex.exp (Complex.I * Real.pi * ((ζ - 1) * (n : ℝ) * ψc))) := by
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum, norm_mul, norm_mul, norm_exp_I_mul_pi_mul, one_mul, Complex.norm_natCast]
  by_cases hN : N = 0
  · subst hN
    simp
  · have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hscale : (1 / ((M * N : ℕ) : ℝ)) * (M : ℝ) = 1 / (N : ℝ) := by
      push_cast
      field_simp
    rw [← mul_assoc, hscale]

/-- When `0 < M`, `0 < fc`, and every TTD delay lies in the unclipped regime, the hybrid array
gain of `(optPSPhase, optNormDelay)` reduces to the `N`-element subarray sum
`(1 / N) * ‖∑ n, exp (j π (ζ - 1) n ψc)‖`. -/
theorem hybridArrayGain_opt_eq_subarraySum {ζ ψc fc tmax : ℝ} {M N : ℕ}
    (hM : 0 < M) (hfc : 0 < fc)
    (hunclip : ∀ m : Fin M, (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax)) :
    hybridArrayGainFromNormDelay ζ ψc M N
        (fun m n ↦ optPSPhase fc M N ψc tmax m n)
        (fun m ↦ optNormDelay fc M N ψc tmax m) =
      (1 / (N : ℝ)) *
        ‖∑ n : Fin N, Complex.exp (Complex.I * Real.pi * ((ζ - 1) * (n : ℝ) * ψc))‖ := by
  refine hybridArrayGainFromNormDelay_eq_subarraySum_of_phase_eq hM _ _
    (-((ζ - 1) * ((N : ℝ) - 1) / 2 * ψc)) fun m n ↦ ?_
  rw [optPSPhase_def, ite_eq_left (hunclip m), optNormDelay_eq_ite M N hfc.ne' ψc tmax m,
    ite_eq_left (hunclip m), pathPhaseCoeff_def]
  push_cast
  ring

/-- When `0 < M`, the hybrid array gain of the prior fixed-PS design reduces to the same
`N`-element subarray sum `(1 / N) * ‖∑ n, exp (j π (ζ - 1) n ψc)‖`. -/
theorem hybridArrayGain_prior_eq_subarraySum (ζ ψc : ℝ) {M N : ℕ} (hM : 0 < M) :
    hybridArrayGainFromNormDelay ζ ψc M N
        (fun _ n ↦ priorPSPhase ψc n)
        (fun m ↦ ((m : ℝ) + 1) * (N : ℝ) * ψc) =
      (1 / (N : ℝ)) *
        ‖∑ n : Fin N, Complex.exp (Complex.I * Real.pi * ((ζ - 1) * (n : ℝ) * ψc))‖ := by
  refine hybridArrayGainFromNormDelay_eq_subarraySum_of_phase_eq hM _ _
    (-(ζ * (N : ℝ) * ψc)) fun m n ↦ ?_
  rw [priorPSPhase_def, pathPhaseCoeff_def]
  push_cast
  ring

/-- When all prior TTD values on path `l` satisfy `priorTTDDelay fc N (ψc l) m ≤ tmax`, the
closed-form optimal precoder `(optPSPhase, optTTDDelay)` and the prior fixed-PS precoder
`(priorPSPhase, priorTTDDelay)` achieve the exact same array gain at every subcarrier `k`. -/
theorem arrayGain_opt_eq_arrayGain_prior {fc : ℝ} (B : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hfc : 0 < fc) (ψc : Fin nRF → ℝ) (tmax : ℝ)
    (k : Fin K) (l : Fin nRF) (hψ : 0 ≤ ψc l)
    (hprior : ∀ m : Fin M, priorTTDDelay fc N (ψc l) m ≤ tmax) :
    arrayGain
        (hybridPrecoderCol fc B K M N nRF
          (fun l' m n ↦ optPSPhase fc M N (ψc l') tmax m n)
          (fun l' m ↦ optTTDDelay fc M N (ψc l') tmax m) k l)
        (subcarrierRatio fc B K k * ψc l) =
      arrayGain
        (hybridPrecoderCol fc B K M N nRF
          (fun l' _ n ↦ priorPSPhase (ψc l') n)
          (fun l' m ↦ priorTTDDelay fc N (ψc l') m) k l)
        (subcarrierRatio fc B K k * ψc l) := by
  have hunclip : ∀ m : Fin M, (((2 * (m : ℝ) + 1) * N - 1) * ψc l ≤ 4 * fc * tmax) :=
    fun m ↦ (optTTDDelay_eq_unclipped_of_priorTTDDelay_le M N hfc hψ m (hprior m)).1
  have hnorm_prior : (fun m : Fin M ↦ normDelay fc (priorTTDDelay fc N (ψc l) m)) =
      fun m : Fin M ↦ ((m : ℝ) + 1) * (N : ℝ) * ψc l := by
    ext m
    rw [← priorNormDelay_def, priorNormDelay_eq N hfc.ne']
  rw [arrayGain_hybridPrecoderCol_eq_fromNormDelay B hM hN hfc.ne',
    arrayGain_hybridPrecoderCol_eq_fromNormDelay B hM hN hfc.ne']
  simp_rw [← optNormDelay_def]
  rw [hnorm_prior, hybridArrayGain_opt_eq_subarraySum hM hfc hunclip,
    hybridArrayGain_prior_eq_subarraySum (subcarrierRatio fc B K k) (ψc l) hM]

/-- Subcarrier-averaged version of `arrayGain_opt_eq_arrayGain_prior`: when all prior TTD
values on path `l` satisfy `priorTTDDelay fc N (ψc l) m ≤ tmax`, the average array gain over
`Fin K` of `(optPSPhase, optTTDDelay)` equals that of `(priorPSPhase, priorTTDDelay)`. -/
theorem avgHybridArrayGain_opt_eq_prior {fc : ℝ} (B : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hfc : 0 < fc) (ψc : Fin nRF → ℝ) (tmax : ℝ)
    (l : Fin nRF) (hψ : 0 ≤ ψc l)
    (hprior : ∀ m : Fin M, priorTTDDelay fc N (ψc l) m ≤ tmax) :
    (1 / (K : ℝ)) * ∑ k : Fin K,
        arrayGain
          (hybridPrecoderCol fc B K M N nRF
            (fun l' m n ↦ optPSPhase fc M N (ψc l') tmax m n)
            (fun l' m ↦ optTTDDelay fc M N (ψc l') tmax m) k l)
          (subcarrierRatio fc B K k * ψc l) =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        arrayGain
          (hybridPrecoderCol fc B K M N nRF
            (fun l' _ n ↦ priorPSPhase (ψc l') n)
            (fun l' m ↦ priorTTDDelay fc N (ψc l') m) k l)
          (subcarrierRatio fc B K k * ψc l) := by
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact arrayGain_opt_eq_arrayGain_prior B hM hN hfc ψc tmax k l hψ hprior

/-- Normalized-delay average array gain `avgHybridArrayGainFromNormDelay` equality between
`(optPSPhase, optNormDelay)` and `(priorPSPhase, priorNormDelay)` when `priorTTDDelay ≤ tmax`. -/
theorem avgHybridArrayGainFromNormDelay_opt_eq_prior {fc : ℝ} {K M N : ℕ}
    (ζ : Fin K → ℝ) (hM : 0 < M) (hfc : 0 < fc) {ψc tmax : ℝ} (hψ : 0 ≤ ψc)
    (hprior : ∀ m : Fin M, priorTTDDelay fc N ψc m ≤ tmax) :
    avgHybridArrayGainFromNormDelay ζ ψc M N
        (fun m n ↦ optPSPhase fc M N ψc tmax m n)
        (fun m ↦ optNormDelay fc M N ψc tmax m) =
      avgHybridArrayGainFromNormDelay ζ ψc M N
        (fun _ n ↦ priorPSPhase ψc n)
        (fun m ↦ priorNormDelay fc N ψc m) := by
  have hunclip : ∀ m : Fin M, (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) :=
    fun m ↦ (optTTDDelay_eq_unclipped_of_priorTTDDelay_le M N hfc hψ m (hprior m)).1
  have hnorm_prior : (fun m : Fin M ↦ priorNormDelay fc N ψc m) =
      fun m : Fin M ↦ ((m : ℝ) + 1) * (N : ℝ) * ψc :=
    funext fun m ↦ priorNormDelay_eq N hfc.ne' ψc m
  simp only [avgHybridArrayGainFromNormDelay_def, hnorm_prior]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hybridArrayGain_opt_eq_subarraySum hM hfc hunclip,
    hybridArrayGain_prior_eq_subarraySum (ζ k) ψc hM]

end PriorComparison

/-! ### Antenna and Delay Selection Criteria -/

section SelectionCriteria

/-- Upper bound $\frac{M}{2m + 1} + \frac{4 M f_c t_{\max}}{(2m + 1) \psi_c}$ (0-indexed in `m`)
for the transmit-antenna selection criterion. -/
noncomputable def ntSelectionBound (M : ℕ) (fc tmax ψc : ℝ) (m : ℕ) : ℝ :=
  (M : ℝ) / (2 * (m : ℝ) + 1) + 4 * (M : ℝ) * fc * tmax / ((2 * (m : ℝ) + 1) * ψc)

/-- Definitional unfolding lemma for `ntSelectionBound`. -/
theorem ntSelectionBound_def (M : ℕ) (fc tmax ψc : ℝ) (m : ℕ) :
    ntSelectionBound M fc tmax ψc m =
      (M : ℝ) / (2 * (m : ℝ) + 1) + 4 * (M : ℝ) * fc * tmax / ((2 * (m : ℝ) + 1) * ψc) :=
  rfl

/-- Lower bound $\psi_c \frac{(2m + 1) N_t - M}{4 M f_c}$ (0-indexed in `m`) for the
maximum-delay selection criterion. -/
noncomputable def tmaxSelectionBound (Nt M : ℕ) (fc ψc : ℝ) (m : ℕ) : ℝ :=
  ψc * (((2 * (m : ℝ) + 1) * (Nt : ℝ) - (M : ℝ)) / (4 * (M : ℝ) * fc))

/-- Definitional unfolding lemma for `tmaxSelectionBound`. -/
theorem tmaxSelectionBound_def (Nt M : ℕ) (fc ψc : ℝ) (m : ℕ) :
    tmaxSelectionBound Nt M fc ψc m =
      ψc * (((2 * (m : ℝ) + 1) * (Nt : ℝ) - (M : ℝ)) / (4 * (M : ℝ) * fc)) :=
  rfl

/-- Exact equivalence between the `Nt` selection criterion `(Nt : ℝ) ≤ ntSelectionBound ...`
and the `tmax` selection criterion `tmaxSelectionBound ... ≤ tmax` when `0 < M`, `0 < fc`, and
`0 < ψc`. -/
theorem nt_le_ntSelectionBound_iff_tmaxSelectionBound_le {Nt M : ℕ} (hM : 0 < M)
    {fc tmax ψc : ℝ} (hfc : 0 < fc) (hψ : 0 < ψc) (m : ℕ) :
    (Nt : ℝ) ≤ ntSelectionBound M fc tmax ψc m ↔
      tmaxSelectionBound Nt M fc ψc m ≤ tmax := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmpos : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hden1 : 0 < (2 * (m : ℝ) + 1) * ψc := mul_pos hmpos hψ
  have hden2 : 0 < 4 * (M : ℝ) * fc := by positivity
  rw [ntSelectionBound_def, tmaxSelectionBound_def]
  have hrw1 :
      (M : ℝ) / (2 * (m : ℝ) + 1) + 4 * (M : ℝ) * fc * tmax / ((2 * (m : ℝ) + 1) * ψc) =
        ((M : ℝ) * ψc + 4 * (M : ℝ) * fc * tmax) / ((2 * (m : ℝ) + 1) * ψc) := by
    field_simp
  have hrw2 :
      ψc * (((2 * (m : ℝ) + 1) * (Nt : ℝ) - (M : ℝ)) / (4 * (M : ℝ) * fc)) =
        (ψc * ((2 * (m : ℝ) + 1) * (Nt : ℝ) - (M : ℝ))) / (4 * (M : ℝ) * fc) := by
    ring
  rw [hrw1, hrw2, le_div_iff₀ hden1, div_le_iff₀ hden2]
  constructor <;> intro h <;> linarith

/-- When `Nt = M * N`, `0 < M`, and `0 < fc`, `tmaxSelectionBound (M * N) M fc ψc m ≤ tmax` is
equivalent to the unclipped threshold `(((2m + 1) * N - 1) * ψc ≤ 4 * fc * tmax)`. -/
theorem tmaxSelectionBound_le_iff_unclippedThreshold {M N : ℕ} (hM : 0 < M)
    {fc ψc tmax : ℝ} (hfc : 0 < fc) (m : ℕ) :
    tmaxSelectionBound (M * N) M fc ψc m ≤ tmax ↔
      (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h4fc : 0 < 4 * fc := by positivity
  rw [tmaxSelectionBound_def]
  have hsimp :
      ψc * (((2 * (m : ℝ) + 1) * ((M * N : ℕ) : ℝ) - (M : ℝ)) / (4 * (M : ℝ) * fc)) =
        (((2 * (m : ℝ) + 1) * N - 1) * ψc) / (4 * fc) := by
    push_cast
    field_simp
  rw [hsimp, div_le_iff₀ h4fc, mul_comm tmax (4 * fc)]

/-- When `Nt = M * N`, `0 < M`, `0 < fc`, and `0 < ψc`, `((M * N : ℕ) : ℝ) ≤ ntSelectionBound ...`
is equivalent to the unclipped threshold `(((2m + 1) * N - 1) * ψc ≤ 4 * fc * tmax)`. -/
theorem nt_le_ntSelectionBound_iff_unclippedThreshold {M N : ℕ} (hM : 0 < M)
    {fc tmax ψc : ℝ} (hfc : 0 < fc) (hψ : 0 < ψc) (m : ℕ) :
    ((M * N : ℕ) : ℝ) ≤ ntSelectionBound M fc tmax ψc m ↔
      (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) := by
  rw [nt_le_ntSelectionBound_iff_tmaxSelectionBound_le hM hfc hψ m,
    tmaxSelectionBound_le_iff_unclippedThreshold hM hfc m]

/-- Worst-case monotonicity for the unclipped threshold: if `0 ≤ ψc`, satisfaction at
`m = M - 1` implies satisfaction for all `m : Fin M`. -/
theorem unclippedThreshold_forall_of_last {M N : ℕ} {fc ψc tmax : ℝ} (hψ : 0 ≤ ψc)
    (hlast : (((2 * ((M - 1 : ℕ) : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax)) :
    ∀ m : Fin M, (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) := by
  intro m
  have hm_le : (m : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_pred_of_lt m.isLt
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hcoeff_le : (2 * (m : ℝ) + 1) * N - 1 ≤ (2 * ((M - 1 : ℕ) : ℝ) + 1) * N - 1 := by
    nlinarith
  exact le_trans (mul_le_mul_of_nonneg_right hcoeff_le hψ) hlast

/-- Worst-case monotonicity for `tmaxSelectionBound`: if `0 < M`, `0 < fc`, and `0 ≤ ψc`,
satisfaction at `m = M - 1` implies satisfaction for all `m : Fin M`. -/
theorem tmaxSelectionBound_le_forall_of_last {Nt M : ℕ} (hM : 0 < M)
    {fc ψc tmax : ℝ} (hfc : 0 < fc) (hψ : 0 ≤ ψc)
    (hlast : tmaxSelectionBound Nt M fc ψc (M - 1) ≤ tmax) :
    ∀ m : Fin M, tmaxSelectionBound Nt M fc ψc m ≤ tmax := by
  intro m
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hm_le : (m : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_pred_of_lt m.isLt
  have hNt0 : (0 : ℝ) ≤ Nt := Nat.cast_nonneg Nt
  have hden : 0 < 4 * (M : ℝ) * fc := by positivity
  have hmono : tmaxSelectionBound Nt M fc ψc m ≤ tmaxSelectionBound Nt M fc ψc (M - 1) := by
    rw [tmaxSelectionBound_def, tmaxSelectionBound_def]
    refine mul_le_mul_of_nonneg_left ?_ hψ
    refine div_le_div_of_nonneg_right ?_ hden.le
    nlinarith
  exact le_trans hmono hlast

/-- Worst-case monotonicity for `ntSelectionBound`: if `0 < M`, `0 < fc`, and `0 < ψc`,
satisfaction at `m = M - 1` implies satisfaction for all `m : Fin M`. -/
theorem ntSelectionBound_le_forall_of_last {Nt M : ℕ} (hM : 0 < M)
    {fc tmax ψc : ℝ} (hfc : 0 < fc) (hψ : 0 < ψc)
    (hlast : (Nt : ℝ) ≤ ntSelectionBound M fc tmax ψc (M - 1)) :
    ∀ m : Fin M, (Nt : ℝ) ≤ ntSelectionBound M fc tmax ψc m := by
  intro m
  rw [nt_le_ntSelectionBound_iff_tmaxSelectionBound_le hM hfc hψ m]
  exact tmaxSelectionBound_le_forall_of_last hM hfc hψ.le
    ((nt_le_ntSelectionBound_iff_tmaxSelectionBound_le hM hfc hψ (M - 1)).mp hlast) m

/-- Angle-spread sufficient condition for `tmaxSelectionBound`: when `0 < M`, `0 < N`, `0 < fc`,
and `ψc ∈ Set.Icc ψmin ψmax`, checking `tmaxSelectionBound (M * N) M fc ψmax m ≤ tmax` at the
upper angle-spread endpoint `ψmax` implies the bound for `ψc`. -/
theorem tmaxSelectionBound_le_of_mem_Icc {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {fc ψmin ψmax ψc tmax : ℝ} (hfc : 0 < fc) (hψ_mem : ψc ∈ Set.Icc ψmin ψmax) (m : ℕ)
    (hbound : tmaxSelectionBound (M * N) M fc ψmax m ≤ tmax) :
    tmaxSelectionBound (M * N) M fc ψc m ≤ tmax := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMN : (M : ℝ) ≤ (M : ℝ) * (N : ℝ) := le_mul_of_one_le_right hMpos.le hN1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnum_nn : 0 ≤ (2 * (m : ℝ) + 1) * ((M * N : ℕ) : ℝ) - (M : ℝ) := by
    push_cast
    nlinarith
  have hden : 0 < 4 * (M : ℝ) * fc := by positivity
  have hcoeff_nn : 0 ≤ ((2 * (m : ℝ) + 1) * ((M * N : ℕ) : ℝ) - (M : ℝ)) / (4 * (M : ℝ) * fc) :=
    div_nonneg hnum_nn hden.le
  have hle : tmaxSelectionBound (M * N) M fc ψc m ≤ tmaxSelectionBound (M * N) M fc ψmax m := by
    rw [tmaxSelectionBound_def, tmaxSelectionBound_def]
    exact mul_le_mul_of_nonneg_right hψ_mem.2 hcoeff_nn
  exact le_trans hle hbound

/-- Angle-spread sufficient condition for `ntSelectionBound`: when `0 < M`, `0 < fc`, `0 ≤ tmax`,
`0 < ψmin`, and `ψc ∈ Set.Icc ψmin ψmax`, checking `(Nt : ℝ) ≤ ntSelectionBound M fc tmax ψmax m`
at the upper angle-spread endpoint `ψmax` implies the bound for `ψc`. -/
theorem nt_le_ntSelectionBound_of_mem_Icc {Nt M : ℕ} (hM : 0 < M)
    {fc tmax ψmin ψmax ψc : ℝ} (hfc : 0 < fc) (ht : 0 ≤ tmax) (hψ_min : 0 < ψmin)
    (hψ_mem : ψc ∈ Set.Icc ψmin ψmax) (m : ℕ)
    (hbound : (Nt : ℝ) ≤ ntSelectionBound M fc tmax ψmax m) :
    (Nt : ℝ) ≤ ntSelectionBound M fc tmax ψc m := by
  have hψc_pos : 0 < ψc := lt_of_lt_of_le hψ_min hψ_mem.1
  have hmpos : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hden_pos : 0 < (2 * (m : ℝ) + 1) * ψc := mul_pos hmpos hψc_pos
  have hden_le : (2 * (m : ℝ) + 1) * ψc ≤ (2 * (m : ℝ) + 1) * ψmax :=
    mul_le_mul_of_nonneg_left hψ_mem.2 hmpos.le
  have hnum_nn : 0 ≤ 4 * (M : ℝ) * fc * tmax := by positivity
  have hdiv_le :
      4 * (M : ℝ) * fc * tmax / ((2 * (m : ℝ) + 1) * ψmax) ≤
        4 * (M : ℝ) * fc * tmax / ((2 * (m : ℝ) + 1) * ψc) :=
    div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  have hle : ntSelectionBound M fc tmax ψmax m ≤ ntSelectionBound M fc tmax ψc m := by
    rw [ntSelectionBound_def, ntSelectionBound_def]
    linarith
  exact le_trans hbound hle

end SelectionCriteria

/-! ### Numerical Benchmark Witness -/

section BenchmarkWitness

/-- Benchmark carrier frequency $f_c = 300\text{ GHz}$ (`300e9` Hz). -/
def benchFc : ℝ := 300e9

/-- Definitional unfolding lemma for `benchFc`. -/
theorem benchFc_def : benchFc = 300e9 := rfl

/-- Benchmark OFDM bandwidth $B = 30\text{ GHz}$ (`30e9` Hz). -/
def benchB : ℝ := 30e9

/-- Definitional unfolding lemma for `benchB`. -/
theorem benchB_def : benchB = 30e9 := rfl

/-- Benchmark central spatial direction $\psi_c = 4 / 5$ (`0.8`). -/
noncomputable def benchPsi : ℝ := 4 / 5

/-- Definitional unfolding lemma for `benchPsi`. -/
theorem benchPsi_def : benchPsi = 4 / 5 := rfl

private lemma bench_subcarrierFreq_center :
    subcarrierFreq benchFc benchB 129 ⟨64, by decide⟩ = benchFc := by
  rw [subcarrierFreq_def, benchFc_def, benchB_def]
  norm_num

private lemma bench_subcarrierRatio_center :
    subcarrierRatio benchFc benchB 129 ⟨64, by decide⟩ = 1 := by
  rw [subcarrierRatio_def, bench_subcarrierFreq_center, benchFc_def]
  norm_num

private lemma bench_tmaxSelectionBound_last :
    tmaxSelectionBound 256 16 benchFc benchPsi 15 = 330e-12 := by
  rw [tmaxSelectionBound_def, benchFc_def, benchPsi_def]
  norm_num

private lemma bench_priorTTDDelay_lt_340 {m : Fin 15} :
    priorTTDDelay benchFc 16 benchPsi m.castSucc ≤ 340e-12 := by
  have hm : ((m.castSucc : ℕ) : ℝ) ≤ 14 := by
    exact_mod_cast Nat.le_of_lt_succ m.isLt
  rw [priorTTDDelay_def, benchFc_def, benchPsi_def]
  have hden : 0 < 2 * (300e9 : ℝ) := by norm_num
  refine (div_le_iff₀ hden).mpr ?_
  nlinarith

private lemma bench_priorTTDDelay_last_gt_340 :
    (340e-12 : ℝ) < priorTTDDelay benchFc 16 benchPsi 15 := by
  rw [priorTTDDelay_def, benchFc_def, benchPsi_def]
  norm_num

private lemma bench_priorTTDDelay_le_350 (m : Fin 16) :
    priorTTDDelay benchFc 16 benchPsi m ≤ 350e-12 := by
  have hm : (m : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
  rw [priorTTDDelay_def, benchFc_def, benchPsi_def]
  have hden : 0 < 2 * (300e9 : ℝ) := by norm_num
  refine (div_le_iff₀ hden).mpr ?_
  nlinarith

private lemma bench_norm_240_add_16_exp_lt :
    ‖(240 : ℂ) + 16 * Complex.exp (Complex.I * (4 * Real.pi / 5 : ℝ))‖ < 256 := by
  have hnorm_nn : 0 ≤ ‖(240 : ℂ) + 16 * Complex.exp (Complex.I * (4 * Real.pi / 5 : ℝ))‖ :=
    norm_nonneg _
  have hmulI : Complex.I * ((4 * Real.pi / 5 : ℝ) : ℂ) =
      ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := mul_comm _ _
  have hexp :
      (240 : ℂ) + 16 * Complex.exp (Complex.I * (4 * Real.pi / 5 : ℝ)) =
        ((240 + 16 * Real.cos (4 * Real.pi / 5) : ℝ) : ℂ) +
          ((16 * Real.sin (4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
    rw [hmulI, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hsq :
      ‖(240 : ℂ) + 16 * Complex.exp (Complex.I * (4 * Real.pi / 5 : ℝ))‖ ^ 2 =
        240 ^ 2 + 16 ^ 2 + 7680 * Real.cos (4 * Real.pi / 5) := by
    rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      zero_add]
    have htrig : Real.cos (4 * Real.pi / 5) ^ 2 + Real.sin (4 * Real.pi / 5) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    nlinarith
  have hcos : Real.cos (4 * Real.pi / 5) < 1 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have h4_mem : 4 * Real.pi / 5 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simpa [Real.cos_zero] using Real.strictAntiOn_cos h0_mem h4_mem (by linarith [Real.pi_pos])
  nlinarith

private lemma bench_clippedPrior_arrayGain_lt_one :
    let fc : ℝ := benchFc
    let B : ℝ := benchB
    let ψc : Fin 1 → ℝ := fun _ ↦ benchPsi
    let k₀ : Fin 129 := ⟨64, by decide⟩
    let t340 : ℝ := 340e-12
    arrayGain
        (hybridPrecoderCol fc B 129 16 16 1
          (fun l _ n ↦ priorPSPhase (ψc l) n)
          (fun l m ↦ clippedPriorTTDDelay fc 16 (ψc l) t340 m) k₀ 0)
        (subcarrierRatio fc B 129 k₀ * ψc 0) < 1 := by
  dsimp only
  have hfc_ne : benchFc ≠ 0 := by rw [benchFc_def]; norm_num
  rw [arrayGain_hybridPrecoderCol_eq_fromNormDelay benchB (by decide) (by decide) hfc_ne,
    hybridArrayGainFromNormDelay_def, bench_subcarrierRatio_center]
  simp only [Complex.ofReal_one, one_mul]
  have hsplit := Fin.sum_univ_castSucc fun m : Fin 16 ↦
    ∑ n : Fin 16, Complex.exp (Complex.I * Real.pi *
      (pathPhaseCoeff 16 16 benchPsi m n + priorPSPhase benchPsi n -
        normDelay benchFc (clippedPriorTTDDelay benchFc 16 benchPsi 340e-12 m)))
  have hcast_sum :
      (∑ m : Fin 15, ∑ n : Fin 16, Complex.exp (Complex.I * Real.pi *
          (pathPhaseCoeff 16 16 benchPsi m.castSucc n + priorPSPhase benchPsi n -
            normDelay benchFc (clippedPriorTTDDelay benchFc 16 benchPsi 340e-12 m.castSucc)))) =
        240 * Complex.exp (Complex.I * Real.pi * (-(64 / 5 : ℝ))) := by
    have hterm : ∀ (m : Fin 15) (n : Fin 16),
        Complex.exp (Complex.I * Real.pi *
            (pathPhaseCoeff 16 16 benchPsi m.castSucc n + priorPSPhase benchPsi n -
              normDelay benchFc
                (clippedPriorTTDDelay benchFc 16 benchPsi 340e-12 m.castSucc))) =
          Complex.exp (Complex.I * Real.pi * (-(64 / 5 : ℝ))) := by
      intro m n
      have hclip : clippedPriorTTDDelay benchFc 16 benchPsi 340e-12 m.castSucc =
          priorTTDDelay benchFc 16 benchPsi m.castSucc := by
        rw [clippedPriorTTDDelay_def, min_eq_left bench_priorTTDDelay_lt_340]
      rw [hclip, ← priorNormDelay_def, priorNormDelay_eq 16 hfc_ne, pathPhaseCoeff_def,
        priorPSPhase_def, benchPsi_def]
      congr 2
      push_cast
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlast_sum :
      (∑ n : Fin 16, Complex.exp (Complex.I * Real.pi *
          (pathPhaseCoeff 16 16 benchPsi (Fin.last 15) n + priorPSPhase benchPsi n -
            normDelay benchFc
              (clippedPriorTTDDelay benchFc 16 benchPsi 340e-12 (Fin.last 15))))) =
        16 * Complex.exp (Complex.I * Real.pi * (-12 : ℝ)) := by
    have hclip : clippedPriorTTDDelay benchFc 16 benchPsi 340e-12 (Fin.last 15) = 340e-12 := by
      rw [clippedPriorTTDDelay_def]
      exact min_eq_right bench_priorTTDDelay_last_gt_340.le
    have hnd : normDelay benchFc 340e-12 = 204 := by
      rw [normDelay_def, benchFc_def]
      norm_num
    have hterm : ∀ n : Fin 16,
        Complex.exp (Complex.I * Real.pi *
            (pathPhaseCoeff 16 16 benchPsi (Fin.last 15) n + priorPSPhase benchPsi n -
              normDelay benchFc
                (clippedPriorTTDDelay benchFc 16 benchPsi 340e-12 (Fin.last 15)))) =
          Complex.exp (Complex.I * Real.pi * (-12 : ℝ)) := by
      intro n
      rw [hclip, hnd, pathPhaseCoeff_def, priorPSPhase_def, benchPsi_def]
      congr 2
      simp only [Fin.val_last]
      push_cast
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsum_eq :
      (∑ m : Fin 16, ∑ n : Fin 16, Complex.exp (Complex.I * Real.pi *
          (pathPhaseCoeff 16 16 benchPsi m n + priorPSPhase benchPsi n -
            normDelay benchFc (clippedPriorTTDDelay benchFc 16 benchPsi 340e-12 m)))) =
        Complex.exp (Complex.I * Real.pi * (-(64 / 5 : ℝ))) *
          ((240 : ℂ) + 16 * Complex.exp (Complex.I * (4 * Real.pi / 5 : ℝ))) := by
    rw [hsplit, hcast_sum, hlast_sum]
    have hfac : Complex.exp (Complex.I * Real.pi * (-12 : ℝ)) =
        Complex.exp (Complex.I * Real.pi * (-(64 / 5 : ℝ))) *
          Complex.exp (Complex.I * (4 * Real.pi / 5 : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfac]
    ring
  rw [hsum_eq, norm_mul, ← Complex.ofReal_neg, norm_exp_I_mul_pi_mul, one_mul]
  have hcoeff : (1 / ((16 * 16 : ℕ) : ℝ)) = 1 / 256 := by norm_num
  rw [hcoeff]
  linarith [bench_norm_240_add_16_exp_lt]

/-- Numerical benchmark witness (`fc = 300e9`, `B = 30e9`, `K = 129`, `M = 16`, `N = 16`,
`nRF = 1`, `ψc = 4 / 5`) establishing:
1. Odd subcarrier count `Odd 129`, strict Schur parameter positivity `0 < etaParam`, Hessian
   positive definiteness, and unique global optimality in both the quadratic phase-domain and
   matrix formulations at `tmax = 340e-12`.
2. Satisfaction of both the `tmax` and `Nt` selection criteria across all `m : Fin 16` at
   `330e-12` and `340e-12`, delay feasibility `optTTDDelay ≤ 340e-12`, and exact boundary value
   `optTTDDelay ... 15 = 330e-12`.
3. At `tmax = 340e-12`, `priorTTDDelay ... 15 > 340e-12`, and at the central subcarrier `k₀ = 64`
   the closed-form optimal precoder attains unit array gain `= 1` while the clipped prior
   precoder attains array gain strictly `< 1`.
4. At `tmax = 350e-12`, all prior delays stay below `350e-12`, so the optimal and prior precoders
   attain identical array gains at every subcarrier and on average across all `129` subcarriers. -/
theorem sectionVI_benchmark_witness :
    let fc : ℝ := benchFc
    let B : ℝ := benchB
    let ψc : Fin 1 → ℝ := fun _ ↦ benchPsi
    let k₀ : Fin 129 := ⟨64, by decide⟩
    let t330 : ℝ := 330e-12
    let t340 : ℝ := 340e-12
    let t350 : ℝ := 350e-12
    Odd 129 ∧
      0 < etaParam fc B 129 16 ∧
      (hessianMat fc B 129 16).PosDef ∧
      (∃! p : (Fin 1 → Fin 16 → Fin 16 → ℝ) × (Fin 1 → Fin 16 → ℝ),
        p ∈ delayBox 16 1 (normDelayMax fc t340) ∧
          IsMinOn (fun q ↦ phaseQuadObj fc B 129 16 16 1 ψc q.1 q.2)
            (delayBox 16 1 (normDelayMax fc t340)) p) ∧
      (∃! A : Fin 1 → Matrix (Fin 17) (Fin 16) ℝ,
        A ∈ matrixDelayBox 16 16 1 (normDelayMax fc t340) ∧
          IsMinOn (matrixPhaseObj fc B 129 16 16 1 ψc)
            (matrixDelayBox 16 16 1 (normDelayMax fc t340)) A) ∧
      (∀ m : Fin 16, tmaxSelectionBound 256 16 fc benchPsi m ≤ t330) ∧
      (∀ m : Fin 16, (256 : ℝ) ≤ ntSelectionBound 16 fc t330 benchPsi m) ∧
      (∀ m : Fin 16, tmaxSelectionBound 256 16 fc benchPsi m ≤ t340) ∧
      (∀ m : Fin 16, (256 : ℝ) ≤ ntSelectionBound 16 fc t340 benchPsi m) ∧
      (∀ m : Fin 16, optTTDDelay fc 16 16 benchPsi t340 m ≤ t340) ∧
      optTTDDelay fc 16 16 benchPsi t340 ⟨15, by decide⟩ = t330 ∧
      t340 < priorTTDDelay fc 16 benchPsi 15 ∧
      subcarrierFreq fc B 129 k₀ = fc ∧
      subcarrierRatio fc B 129 k₀ = 1 ∧
      arrayGain
          (hybridPrecoderCol fc B 129 16 16 1
            (fun l m n ↦ optPSPhase fc 16 16 (ψc l) t340 m n)
            (fun l m ↦ optTTDDelay fc 16 16 (ψc l) t340 m) k₀ 0)
          (subcarrierRatio fc B 129 k₀ * ψc 0) = 1 ∧
      arrayGain
          (hybridPrecoderCol fc B 129 16 16 1
            (fun l _ n ↦ priorPSPhase (ψc l) n)
            (fun l m ↦ clippedPriorTTDDelay fc 16 (ψc l) t340 m) k₀ 0)
          (subcarrierRatio fc B 129 k₀ * ψc 0) < 1 ∧
      (∀ m : Fin 16, priorTTDDelay fc 16 benchPsi m ≤ t350) ∧
      (∀ k : Fin 129,
        arrayGain
            (hybridPrecoderCol fc B 129 16 16 1
              (fun l m n ↦ optPSPhase fc 16 16 (ψc l) t350 m n)
              (fun l m ↦ optTTDDelay fc 16 16 (ψc l) t350 m) k 0)
            (subcarrierRatio fc B 129 k * ψc 0) =
          arrayGain
            (hybridPrecoderCol fc B 129 16 16 1
              (fun l _ n ↦ priorPSPhase (ψc l) n)
              (fun l m ↦ priorTTDDelay fc 16 (ψc l) m) k 0)
            (subcarrierRatio fc B 129 k * ψc 0)) ∧
      ((1 / (129 : ℝ)) * ∑ k : Fin 129,
          arrayGain
            (hybridPrecoderCol fc B 129 16 16 1
              (fun l m n ↦ optPSPhase fc 16 16 (ψc l) t350 m n)
              (fun l m ↦ optTTDDelay fc 16 16 (ψc l) t350 m) k 0)
            (subcarrierRatio fc B 129 k * ψc 0) =
        (1 / (129 : ℝ)) * ∑ k : Fin 129,
          arrayGain
            (hybridPrecoderCol fc B 129 16 16 1
              (fun l _ n ↦ priorPSPhase (ψc l) n)
              (fun l m ↦ priorTTDDelay fc 16 (ψc l) m) k 0)
            (subcarrierRatio fc B 129 k * ψc 0)) := by
  dsimp only
  have hfc_pos : 0 < benchFc := by rw [benchFc_def]; norm_num
  have hB_ne : benchB ≠ 0 := by rw [benchB_def]; norm_num
  have hpsi_nn : 0 ≤ benchPsi := by rw [benchPsi_def]; norm_num
  have hpsi_pos : 0 < benchPsi := by rw [benchPsi_def]; norm_num
  have ht340_nn : 0 ≤ (340e-12 : ℝ) := by norm_num
  have hodd : Odd 129 := ⟨64, rfl⟩
  have heta : 0 < etaParam benchFc benchB 129 16 :=
    etaParam_pos (by decide) (by decide) hfc_pos.ne' hB_ne
  have hposDef : (hessianMat benchFc benchB 129 16).PosDef :=
    hessianMat_posDef (by decide) hB_ne (by decide) hfc_pos.ne'
  have huniq_quad := existsUnique_isMinOn_phaseQuadObj (M := 16) (by decide) (by decide)
    hfc_pos heta (ψc := fun _ : Fin 1 ↦ benchPsi) (fun _ ↦ hpsi_nn) ht340_nn
  have huniq_mat := existsUnique_isMinOn_matrixPhaseObj (M := 16) (by decide) (by decide)
    hfc_pos heta (ψc := fun _ : Fin 1 ↦ benchPsi) (fun _ ↦ hpsi_nn) ht340_nn
  have htmax_330 : ∀ m : Fin 16, tmaxSelectionBound 256 16 benchFc benchPsi m ≤ 330e-12 :=
    tmaxSelectionBound_le_forall_of_last (by decide) hfc_pos hpsi_nn
      bench_tmaxSelectionBound_last.le
  have hnt_330 : ∀ m : Fin 16, (256 : ℝ) ≤ ntSelectionBound 16 benchFc 330e-12 benchPsi m :=
    fun m ↦ (nt_le_ntSelectionBound_iff_tmaxSelectionBound_le (by decide) hfc_pos hpsi_pos m).mpr
      (htmax_330 m)
  have htmax_340 : ∀ m : Fin 16, tmaxSelectionBound 256 16 benchFc benchPsi m ≤ 340e-12 :=
    fun m ↦ le_trans (htmax_330 m) (by norm_num)
  have hnt_340 : ∀ m : Fin 16, (256 : ℝ) ≤ ntSelectionBound 16 benchFc 340e-12 benchPsi m :=
    fun m ↦ (nt_le_ntSelectionBound_iff_tmaxSelectionBound_le (by decide) hfc_pos hpsi_pos m).mpr
      (htmax_340 m)
  have hopt_le_340 : ∀ m : Fin 16, optTTDDelay benchFc 16 16 benchPsi 340e-12 m ≤ 340e-12 :=
    fun m ↦ (optTTDDelay_mem_Icc (by decide) hfc_pos hpsi_nn ht340_nn m).2
  have hunclip_340 :
      ∀ m : Fin 16, (((2 * (m : ℝ) + 1) * (16 : ℕ) - 1) * benchPsi ≤ 4 * benchFc * 340e-12) :=
    fun m ↦ (tmaxSelectionBound_le_iff_unclippedThreshold (M := 16) (N := 16) (by decide)
      hfc_pos m).mp (htmax_340 m)
  have hopt_last_340 : optTTDDelay benchFc 16 16 benchPsi 340e-12 ⟨15, by decide⟩ = 330e-12 := by
    rw [optTTDDelay_def, ite_eq_left (hunclip_340 ⟨15, by decide⟩), benchFc_def, benchPsi_def]
    norm_num
  have hopt_gain_center :
      arrayGain
          (hybridPrecoderCol benchFc benchB 129 16 16 1
            (fun _ m n ↦ optPSPhase benchFc 16 16 benchPsi 340e-12 m n)
            (fun _ m ↦ optTTDDelay benchFc 16 16 benchPsi 340e-12 m) ⟨64, by decide⟩ 0)
          (subcarrierRatio benchFc benchB 129 ⟨64, by decide⟩ * benchPsi) = 1 := by
    rw [arrayGain_hybridPrecoderCol_eq_fromNormDelay benchB (by decide) (by decide) hfc_pos.ne']
    simp_rw [← optNormDelay_def]
    rw [hybridArrayGain_opt_eq_subarraySum (by decide) hfc_pos hunclip_340,
      bench_subcarrierRatio_center]
    simp
  have h350_eq : ∀ k : Fin 129,
      arrayGain
          (hybridPrecoderCol benchFc benchB 129 16 16 1
            (fun _ m n ↦ optPSPhase benchFc 16 16 benchPsi 350e-12 m n)
            (fun _ m ↦ optTTDDelay benchFc 16 16 benchPsi 350e-12 m) k 0)
          (subcarrierRatio benchFc benchB 129 k * benchPsi) =
        arrayGain
          (hybridPrecoderCol benchFc benchB 129 16 16 1
            (fun _ _ n ↦ priorPSPhase benchPsi n)
            (fun _ m ↦ priorTTDDelay benchFc 16 benchPsi m) k 0)
          (subcarrierRatio benchFc benchB 129 k * benchPsi) :=
    fun k ↦ arrayGain_opt_eq_arrayGain_prior benchB (by decide) (by decide) hfc_pos
      (fun _ ↦ benchPsi) 350e-12 k 0 hpsi_nn bench_priorTTDDelay_le_350
  have h350_avg :
      (1 / (129 : ℝ)) * ∑ k : Fin 129,
          arrayGain
            (hybridPrecoderCol benchFc benchB 129 16 16 1
              (fun _ m n ↦ optPSPhase benchFc 16 16 benchPsi 350e-12 m n)
              (fun _ m ↦ optTTDDelay benchFc 16 16 benchPsi 350e-12 m) k 0)
            (subcarrierRatio benchFc benchB 129 k * benchPsi) =
        (1 / (129 : ℝ)) * ∑ k : Fin 129,
          arrayGain
            (hybridPrecoderCol benchFc benchB 129 16 16 1
              (fun _ _ n ↦ priorPSPhase benchPsi n)
              (fun _ m ↦ priorTTDDelay benchFc 16 benchPsi m) k 0)
            (subcarrierRatio benchFc benchB 129 k * benchPsi) :=
    avgHybridArrayGain_opt_eq_prior benchB (by decide) (by decide) hfc_pos
      (fun _ ↦ benchPsi) 350e-12 0 hpsi_nn bench_priorTTDDelay_le_350
  exact ⟨hodd, heta, hposDef, huniq_quad, huniq_mat, htmax_330, hnt_330, htmax_340, hnt_340,
    hopt_le_340, hopt_last_340, bench_priorTTDDelay_last_gt_340, bench_subcarrierFreq_center,
    bench_subcarrierRatio_center, hopt_gain_center, bench_clippedPrior_arrayGain_lt_one,
    bench_priorTTDDelay_le_350, h350_eq, h350_avg⟩

end BenchmarkWitness

end Papers.arxiv_2111_10365
