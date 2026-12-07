module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Derrick Wing Kwan
   Ng, Chau Yuen, Lu Gan, Lajos Hanzo, "Reconfigurable Intelligent Surface-Enhanced OFDM
   Communications via Delay Adjustable Metasurface", arXiv:2110.09291 (v1),
   https://arxiv.org/abs/2110.09291. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09291.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Superposition via Delay-Adjustable Metasurfaces (Lemma 1)

Formalization of Section V-B **Lemma 1**, the square RIS array delay tolerance bound, the
**Fig. 2** three-RIS coherent superposition example, and Section VI-D exponential DAM power
decay model of *Reconfigurable Intelligent Surface-Enhanced OFDM Communications via Delay
Adjustable Metasurface* (`arXiv:2110.09291v1`).

## Main declarations

- `oneTapCIR`, `oneTapChannel`: single-element (`M = 1`) one-tap reflected channels with 0-based
  delay tap `tap k` (corresponding to 1-based `L_k`), amplitude `amp k`, and phase `phase k`.
- `singleRISOneTapCFR`, `singleRISOneTapCFR_eq`: single-RIS channel frequency response `(23)`.
- `alignmentRatio`, `alignmentRatio_eq`, `alignmentRatio_indep_iff_tap_eq`: subcarrier-dependent
  phase alignment ratio `κ_{n,k}` `(24)` and proof that `κ_{n,k}` is independent of
  subcarrier `n` if and only if `tap k = tap k₀` (`N ≥ 2`).
- `lemma1Reflection`, `lemma1Delay`, `lemma1_coherent_superposition`,
  `subcarrierCFR_oneTap_norm_le_sum_amp`: **Lemma 1** optimal phase shifts `φ_k = e^{-j ∠h_k}` and
  delays `τ̄_k = L_K - L_k`, CP feasibility, frequency-flat coherent superposition
  `|d_n| = ∑_k |h_k|` on all subcarriers, and global norm optimality across all feasible `(φ, τ̄)`.
- `squareRIS_delayTolerance_iff`, `squareRIS_delayTolerance_example`: exact equivalence
  `2√2(√M - 1)d < c/(2 f_s) ↔ M < (c/(4√2 f_s d) + 1)²` and numerical instantiation at
  `f_c = 3 GHz`, `f_s = 50 MHz`, `d = λ/2` (`M_max = 450` vs. exact threshold `451 + 30√2 < 494`).
- `fig2Tap`, `fig2Amp`, `fig2Phase`, `fig2_dam_coherent_superposition`,
  `fig2_noDAM_alignedAtZero_subcarrier128`, `fig2_noDAM_unitPhase_subcarrier128`: **Fig. 2**
  three-RIS (`K = 3, M = 1, N = 256`) example comparing DAM (`|d_n| = 7/4` for all `n`) against
  no-DAM (`|d_{128}| = 1/4` when aligned at `n = 0`, or `< 7/4` with unit phases).
- `damDecayFactor`, `attenuatedReflection`, `subcarrierCFRAttenuated`,
  `fig2_attenuated_eta_four_fifths`: Section VI-D exponential DAM power decay `p_decay = η^{τ̄}`
  and verification that moderate decay `η = 0.8` maintains `|d_n| > 1/4` on all subcarriers.

## Source correspondence

- `bare_jrnl_comsoc.tex` Section V-B: lines 242–264, Lemma 1 (line 244), equations `(23)`–`(24)`.
- `bare_jrnl_comsoc.tex` Section VI-D: line 389 (`p_decay = η^{τ̄}`).
-/

public section

open scoped BigOperators Matrix ComplexConjugate

namespace Papers.arxiv_2110_09291

/-! ### One-Tap Reflected Channels and Lemma 1 -/

section Lemma1

/-- Single-element one-tap reflected channel impulse response of length `tap k + 1`
(`bare_jrnl_comsoc.tex` Lemma 1, line 244): 0-based index `tap k` (corresponding to 1-based tap
`L_k`) carries `|h_k| e^{j ∠h_k}` and earlier entries are zero. -/
noncomputable def oneTapCIR {K : ℕ} (tap : Fin K → ℕ) (amp : Fin K → ℝ)
    (phase : Fin K → ℝ) (k : Fin K) : Fin (tap k + 1) → ℂ :=
  fun l ↦ if (l : ℕ) = tap k then (amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ)) else 0

theorem oneTapCIR_def {K : ℕ} (tap : Fin K → ℕ) (amp : Fin K → ℝ)
    (phase : Fin K → ℝ) (k : Fin K) :
    oneTapCIR tap amp phase k =
      fun l : Fin (tap k + 1) ↦
        if (l : ℕ) = tap k then (amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ)) else 0 := by
  rfl

@[simp, grind =]
theorem oneTapCIR_apply {K : ℕ} (tap : Fin K → ℕ) (amp : Fin K → ℝ)
    (phase : Fin K → ℝ) (k : Fin K) (l : Fin (tap k + 1)) :
    oneTapCIR tap amp phase k l =
      if (l : ℕ) = tap k then (amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ)) else 0 := by
  rfl

/-- Zero-padding `oneTapCIR` to length `N` places `|h_k| e^{j ∠h_k}` at index `tap k` (when
`tap k < N`) and `0` everywhere else. -/
theorem zeroPad_oneTapCIR_apply {K N : ℕ} (tap : Fin K → ℕ) (amp : Fin K → ℝ)
    (phase : Fin K → ℝ) (k : Fin K) (i : Fin N) :
    zeroPad (oneTapCIR tap amp phase k) i =
      if (i : ℕ) = tap k then (amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ)) else 0 := by
  rw [zeroPad_apply]
  split_ifs with h1 h2 h2
  · simp [oneTapCIR_apply, h2]
  · simp [oneTapCIR_apply, h2]
  · omega
  · rfl

/-- Single-element (`M = 1`) channel family built from `oneTapCIR` with channel lengths
`L k = tap k + 1`. -/
noncomputable def oneTapChannel {K : ℕ} (tap : Fin K → ℕ) (amp : Fin K → ℝ)
    (phase : Fin K → ℝ) : (k : Fin K) → Fin 1 → Fin (tap k + 1) → ℂ :=
  fun k _ ↦ oneTapCIR tap amp phase k

@[simp, grind =]
theorem oneTapChannel_apply {K : ℕ} (tap : Fin K → ℕ) (amp : Fin K → ℝ)
    (phase : Fin K → ℝ) (k : Fin K) (m : Fin 1) :
    oneTapChannel tap amp phase k m = oneTapCIR tap amp phase k := by
  rfl

/-- Single-RIS channel frequency response `d_{n,k} = f_nᴴ h_k` on subcarrier `n`
(`bare_jrnl_comsoc.tex` eq. `(23)`). -/
noncomputable def singleRISOneTapCFR {K : ℕ} (N : ℕ) (tap : Fin K → ℕ)
    (amp : Fin K → ℝ) (phase : Fin K → ℝ) (k : Fin K) (n : Fin N) : ℂ :=
  (dftMatrix N *ᵥ zeroPad (oneTapCIR tap amp phase k)) n

theorem singleRISOneTapCFR_def {K : ℕ} (N : ℕ) (tap : Fin K → ℕ)
    (amp : Fin K → ℝ) (phase : Fin K → ℝ) (k : Fin K) (n : Fin N) :
    singleRISOneTapCFR N tap amp phase k n =
      (dftMatrix N *ᵥ zeroPad (oneTapCIR tap amp phase k)) n := by
  rfl

/-- Closed-form CFR `(23)` of the `k`-th one-tap RIS channel when `tap k < N`:
`d_{n,k} = |h_k| e^{j ∠h_k} e^{-2πj n (tap k) / N}`. -/
theorem singleRISOneTapCFR_eq {K : ℕ} {N : ℕ} (tap : Fin K → ℕ)
    (amp : Fin K → ℝ) (phase : Fin K → ℝ) (k : Fin K) (htap : tap k < N) (n : Fin N) :
    singleRISOneTapCFR N tap amp phase k n =
      (amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (tap k : ℂ) / (N : ℂ)) := by
  rw [singleRISOneTapCFR_def, Matrix.mulVec, dotProduct]
  let l₀ : Fin N := ⟨tap k, htap⟩
  trans ∑ l : Fin N, if l = l₀ then
      dftMatrix N n l₀ * ((amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ))) else 0
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [zeroPad_oneTapCIR_apply]
    by_cases hl : l = l₀
    · subst hl; simp [l₀]
    · have hne : (l : ℕ) ≠ tap k := fun h ↦ hl (Fin.ext h)
      simp [hl, hne]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dftMatrix_apply, l₀]
    rw [mul_comm]
    congr 2
    ring

/-- Subcarrier-dependent phase alignment ratio
`κ_{n,k} = (d_{n,k₀} / d_{n,k}) / ‖d_{n,k₀} / d_{n,k}‖` (`bare_jrnl_comsoc.tex`
eq. `(24)`). -/
noncomputable def alignmentRatio {K : ℕ} (N : ℕ) (tap : Fin K → ℕ)
    (amp : Fin K → ℝ) (phase : Fin K → ℝ) (k₀ k : Fin K) (n : Fin N) : ℂ :=
  (singleRISOneTapCFR N tap amp phase k₀ n / singleRISOneTapCFR N tap amp phase k n) /
    (‖singleRISOneTapCFR N tap amp phase k₀ n / singleRISOneTapCFR N tap amp phase k n‖ : ℂ)

theorem alignmentRatio_def {K : ℕ} (N : ℕ) (tap : Fin K → ℕ)
    (amp : Fin K → ℝ) (phase : Fin K → ℝ) (k₀ k : Fin K) (n : Fin N) :
    alignmentRatio N tap amp phase k₀ k n =
      (singleRISOneTapCFR N tap amp phase k₀ n / singleRISOneTapCFR N tap amp phase k n) /
        (‖singleRISOneTapCFR N tap amp phase k₀ n /
          singleRISOneTapCFR N tap amp phase k n‖ : ℂ) := by
  rfl

/-- Closed-form expression `(24)` for `κ_{n,k}` when `amp k > 0`, `amp k₀ > 0`, and
`tap k, tap k₀ < N`:
`κ_{n,k} = e^{j(∠h_{k₀} - ∠h_k)} e^{-2πj n (tap k₀ - tap k) / N}`. -/
theorem alignmentRatio_eq {K : ℕ} {N : ℕ} {tap : Fin K → ℕ}
    {amp : Fin K → ℝ} (phase : Fin K → ℝ) {k₀ k : Fin K}
    (hamp₀ : 0 < amp k₀) (hamp : 0 < amp k)
    (htap₀ : tap k₀ < N) (htap : tap k < N) (n : Fin N) :
    alignmentRatio N tap amp phase k₀ k n =
      Complex.exp (Complex.I * ((phase k₀ : ℂ) - (phase k : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) *
          (((tap k₀ : ℤ) - (tap k : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
  rw [alignmentRatio_def, singleRISOneTapCFR_eq tap amp phase k₀ htap₀ n,
    singleRISOneTapCFR_eq tap amp phase k htap n]
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x ↦ by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  have hnorm_dft : ∀ m : ℕ,
      ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (m : ℂ) / (N : ℂ))‖ = 1 := fun m ↦ by
    have hrew : -2 * Real.pi * Complex.I * (n : ℂ) * (m : ℂ) / (N : ℂ) =
        ((-2 * Real.pi * (n : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew]; exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_num :
      ‖(amp k₀ : ℂ) * Complex.exp (Complex.I * (phase k₀ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (tap k₀ : ℂ) / (N : ℂ))‖ =
      amp k₀ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hamp₀.le,
      hnorm_exp, hnorm_dft]
    ring
  have hnorm_den :
      ‖(amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (tap k : ℂ) / (N : ℂ))‖ =
      amp k := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hamp.le,
      hnorm_exp, hnorm_dft]
    ring
  rw [norm_div, hnorm_num, hnorm_den]
  have ha₀ : (amp k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hamp₀.ne'
  have ha : (amp k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hamp.ne'
  have hdiv_norm : ((amp k₀ / amp k : ℝ) : ℂ) = (amp k₀ : ℂ) / (amp k : ℂ) :=
    Complex.ofReal_div (amp k₀) (amp k)
  rw [hdiv_norm]
  have hcancel :
      ((amp k₀ : ℂ) * Complex.exp (Complex.I * (phase k₀ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (tap k₀ : ℂ) / (N : ℂ))) /
      ((amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (tap k : ℂ) / (N : ℂ))) /
      ((amp k₀ : ℂ) / (amp k : ℂ)) =
      (Complex.exp (Complex.I * (phase k₀ : ℂ)) / Complex.exp (Complex.I * (phase k : ℂ))) *
        (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (tap k₀ : ℂ) / (N : ℂ)) /
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (tap k : ℂ) / (N : ℂ))) := by
    field_simp [ha₀, ha, Complex.exp_ne_zero]
  rw [hcancel, ← Complex.exp_sub, ← Complex.exp_sub]
  congr 1
  · congr 1; ring
  · congr 1
    push_cast
    ring

/-- Subcarrier-independence characterization (`bare_jrnl_comsoc.tex` line 254): for `N ≥ 2` and
`tap k, tap k₀ < N`, the alignment ratio `κ_{n,k}` is constant across all subcarriers `n : Fin N`
if and only if `tap k = tap k₀`. -/
theorem alignmentRatio_indep_iff_tap_eq {K : ℕ} {N : ℕ} (hN : 2 ≤ N)
    {tap : Fin K → ℕ} {amp : Fin K → ℝ} (phase : Fin K → ℝ) {k₀ k : Fin K}
    (hamp₀ : 0 < amp k₀) (hamp : 0 < amp k)
    (htap₀ : tap k₀ < N) (htap : tap k < N) :
    (∀ n : Fin N, alignmentRatio N tap amp phase k₀ k n =
      alignmentRatio N tap amp phase k₀ k ⟨0, by omega⟩) ↔
      tap k = tap k₀ := by
  constructor
  · intro hindep
    have h1 := hindep ⟨1, by omega⟩
    rw [alignmentRatio_eq phase hamp₀ hamp htap₀ htap ⟨1, by omega⟩,
      alignmentRatio_eq phase hamp₀ hamp htap₀ htap ⟨0, by omega⟩] at h1
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div,
      Complex.exp_zero, mul_one, Nat.cast_one] at h1
    have hexp_one :
        Complex.exp (-2 * Real.pi * Complex.I *
          (((tap k₀ : ℤ) - (tap k : ℤ) : ℤ) : ℂ) / (N : ℂ)) = 1 :=
      mul_left_cancel₀
        (Complex.exp_ne_zero (Complex.I * ((phase k₀ : ℂ) - (phase k : ℂ))))
        (h1.trans (mul_one _).symm)
    rw [Complex.exp_eq_one_iff] at hexp_one
    obtain ⟨m, hm⟩ := hexp_one
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hC : -(((tap k₀ : ℤ) - (tap k : ℤ) : ℤ) : ℂ) = (m : ℂ) * (N : ℂ) := by
      have hm' :
          (-2 * Real.pi * Complex.I * (((tap k₀ : ℤ) - (tap k : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
            (N : ℂ) =
          ((m : ℂ) * (2 * Real.pi * Complex.I)) * (N : ℂ) :=
        congrArg (· * (N : ℂ)) hm
      rw [div_mul_cancel₀ _ hN0] at hm'
      have hm'' :
          (-(((tap k₀ : ℤ) - (tap k : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) =
          ((m : ℂ) * (N : ℂ)) * (2 * Real.pi * Complex.I) := by
        linear_combination hm'
      exact mul_right_cancel₀ h2piI hm''
    have hZ : (tap k : ℤ) - (tap k₀ : ℤ) = m * (N : ℤ) := by
      have : -((tap k₀ : ℤ) - (tap k : ℤ)) = m * (N : ℤ) := by exact_mod_cast hC
      linarith
    have hlt0 : (tap k₀ : ℤ) < (N : ℤ) := Nat.cast_lt.mpr htap₀
    have hlt : (tap k : ℤ) < (N : ℤ) := Nat.cast_lt.mpr htap
    have h0_nn : (0 : ℤ) ≤ (tap k₀ : ℤ) := Int.natCast_nonneg _
    have h_nn : (0 : ℤ) ≤ (tap k : ℤ) := Int.natCast_nonneg _
    have hm0 : m = 0 := by
      by_contra hmne
      rcases lt_trichotomy m 0 with hneg | rfl | hpos
      · have hle : m ≤ -1 := by omega
        have hmul : m * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
        linarith
      · exact hmne rfl
      · have hge : 1 ≤ m := by omega
        have hmul : (N : ℤ) ≤ m * (N : ℤ) := by nlinarith
        linarith
    have heqZ : (tap k : ℤ) = (tap k₀ : ℤ) := by rw [hm0, zero_mul] at hZ; linarith
    exact Nat.cast_injective heqZ
  · intro hteq n
    rw [alignmentRatio_eq phase hamp₀ hamp htap₀ htap n,
      alignmentRatio_eq phase hamp₀ hamp htap₀ htap ⟨0, by omega⟩, hteq]
    simp

/-- Lemma 1 optimal RIS reflection coefficients `φ_k = e^{-j ∠h_k}` (`bare_jrnl_comsoc.tex`
Lemma 1, line 244). -/
noncomputable def lemma1Reflection {K : ℕ} (phase : Fin K → ℝ) : Fin K → Fin 1 → ℂ :=
  fun k _ ↦ Complex.exp (-Complex.I * (phase k : ℂ))

theorem lemma1Reflection_def {K : ℕ} (phase : Fin K → ℝ) :
    lemma1Reflection phase = fun k (_ : Fin 1) ↦ Complex.exp (-Complex.I * (phase k : ℂ)) := by
  rfl

@[simp, grind =]
theorem lemma1Reflection_apply {K : ℕ} (phase : Fin K → ℝ) (k : Fin K) (m : Fin 1) :
    lemma1Reflection phase k m = Complex.exp (-Complex.I * (phase k : ℂ)) := by
  rfl

/-- Lemma 1 optimal DAM delays `τ̄_k = L_K - L_k` (`bare_jrnl_comsoc.tex` Lemma 1, line 244),
expressed via 0-based tap indices `Finset.univ.sup tap - tap k`. -/
def lemma1Delay {K : ℕ} (tap : Fin K → ℕ) : Fin K → Fin 1 → ℕ :=
  fun k _ ↦ Finset.univ.sup tap - tap k

theorem lemma1Delay_def {K : ℕ} (tap : Fin K → ℕ) :
    lemma1Delay tap = fun k (_ : Fin 1) ↦ Finset.univ.sup tap - tap k := by
  rfl

@[simp, grind =]
theorem lemma1Delay_apply {K : ℕ} (tap : Fin K → ℕ) (k : Fin K) (m : Fin 1) :
    lemma1Delay tap k m = Finset.univ.sup tap - tap k := by
  rfl

/-- Unit-modulus feasibility `(9d)` of `lemma1Reflection`. -/
theorem lemma1Reflection_feasible {K : ℕ} (phase : Fin K → ℝ) :
    ReflectionFeasible (lemma1Reflection phase) := by
  intro k m
  rw [lemma1Reflection_apply,
    show -Complex.I * (phase k : ℂ) = ((-phase k : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Delay and cyclic-prefix feasibility `(9e)–(9f)` of `lemma1Delay` whenever every channel
length `tap k + 1 ≤ Ncp` and `Finset.univ.sup tap - tap k ≤ τMax` for all `k`. -/
theorem lemma1Delay_feasible {K τMax Ncp : ℕ} {tap : Fin K → ℕ}
    (hNcp : ∀ k : Fin K, tap k + 1 ≤ Ncp)
    (hτMax : ∀ k : Fin K, Finset.univ.sup tap - tap k ≤ τMax) :
    DelayFeasible τMax Ncp (fun k ↦ tap k + 1) (lemma1Delay tap) := by
  intro k m
  dsimp only
  rw [lemma1Delay_apply]
  have hk_le_sup : tap k ≤ Finset.univ.sup tap := Finset.le_sup (Finset.mem_univ k)
  have hk_Ncp : tap k + 1 ≤ Ncp := hNcp k
  have hsup_le : Finset.univ.sup tap ≤ Ncp - 1 := by
    refine Finset.sup_le fun j _ ↦ ?_
    have hj := hNcp j
    omega
  refine ⟨hτMax k, ?_⟩
  omega

/-- Under Lemma 1 reflection coefficients and delays, the composite time-domain CIR `g̃`
concentrates coherently at the single tap `Finset.univ.sup tap` with amplitude `∑ k, amp k`. -/
theorem lemma1_compositeCIR_eq {K Ncp N : ℕ} (tap : Fin K → ℕ)
    (amp : Fin K → ℝ) (phase : Fin K → ℝ)
    (hNcp : ∀ k : Fin K, tap k + 1 ≤ Ncp) (hN : Ncp ≤ N) (i : Fin N) :
    compositeCIR (fun k ↦ tap k + 1) (oneTapChannel tap amp phase)
        (lemma1Reflection phase) (lemma1Delay tap) i =
      if (i : ℕ) = Finset.univ.sup tap then ∑ k : Fin K, (amp k : ℂ) else 0 := by
  rw [compositeCIR_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    compositeElementCIR_apply, oneTapChannel_apply, lemma1Reflection_apply, lemma1Delay_apply]
  set tapMax := Finset.univ.sup tap
  have hterm : ∀ k : Fin K,
      Complex.exp (-Complex.I * (phase k : ℂ)) *
        (cyclicShiftMatrix N (tapMax - tap k) *ᵥ zeroPad (oneTapCIR tap amp phase k)) i =
      if (i : ℕ) = tapMax then (amp k : ℂ) else 0 := fun k ↦ by
    have hk_le_sup : tap k ≤ tapMax := Finset.le_sup (Finset.mem_univ k)
    have hk_Ncp : tap k + 1 ≤ Ncp := hNcp k
    have hsup_le : tapMax ≤ Ncp - 1 := by
      refine Finset.sup_le fun j _ ↦ ?_
      have hj := hNcp j
      omega
    have hNpos : 0 < N := by omega
    have : NeZero N := ⟨by omega⟩
    rw [cyclicShiftMatrix_mulVec, zeroPad_oneTapCIR_apply]
    let t : Fin N := ⟨(tapMax - tap k) % N, Nat.mod_lt _ hNpos⟩
    let l₀ : Fin N := ⟨tap k, by omega⟩
    let i₀ : Fin N := ⟨tapMax, by omega⟩
    have hi₀ : l₀ + t = i₀ := by
      ext
      rw [Fin.val_add]
      have hmod1 : (tapMax - tap k) % N = tapMax - tap k := Nat.mod_eq_of_lt (by omega)
      simp only [l₀, t, i₀, hmod1]
      have hsum : tap k + (tapMax - tap k) = tapMax := by omega
      rw [hsum, Nat.mod_eq_of_lt (by omega)]
    have hcond : ((i - t : Fin N) : ℕ) = tap k ↔ (i : ℕ) = tapMax := by
      constructor
      · intro h
        have h1 : i - t = l₀ := Fin.ext h
        have h2 : i = i₀ := by
          calc i = (i - t) + t := (sub_add_cancel i t).symm
            _ = l₀ + t := by rw [h1]
            _ = i₀ := hi₀
        exact congrArg Fin.val h2
      · intro h
        have h2 : i = i₀ := Fin.ext h
        have h1 : i - t = l₀ := by
          rw [h2, ← hi₀, add_sub_cancel_right]
        exact congrArg Fin.val h1
    by_cases hi : (i : ℕ) = tapMax
    · have hc : ((i - t : Fin N) : ℕ) = tap k := hcond.mpr hi
      simp only [t] at hc
      simp only [hc, ↓reduceIte, hi]
      calc Complex.exp (-Complex.I * (phase k : ℂ)) *
            ((amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ)))
        _ = (amp k : ℂ) *
              (Complex.exp (-Complex.I * (phase k : ℂ)) *
                Complex.exp (Complex.I * (phase k : ℂ))) := by ring
        _ = (amp k : ℂ) *
              Complex.exp (-Complex.I * (phase k : ℂ) + Complex.I * (phase k : ℂ)) := by
            rw [← Complex.exp_add]
        _ = (amp k : ℂ) := by simp
    · have hc : ((i - t : Fin N) : ℕ) ≠ tap k := fun h ↦ hi (hcond.mp h)
      simp only [t] at hc
      simp [hc, hi]
  simp_rw [hterm]
  by_cases hi : (i : ℕ) = tapMax
  · simp [hi]
  · simp [hi]

/-- **Lemma 1** (`bare_jrnl_comsoc.tex` lines 244–255): under `lemma1Reflection` and `lemma1Delay`,
the composite CFR on every subcarrier `n : Fin N` equals
`e^{-2πj n (tapMax) / N} ∑_k |h_k|`, achieving frequency-flat coherent superposition
`|d_n| = ∑_k |h_k|` across all `N` subcarriers. -/
theorem lemma1_coherent_superposition {K τMax Ncp N : ℕ} {tap : Fin K → ℕ}
    {amp : Fin K → ℝ} (phase : Fin K → ℝ)
    (hamp : ∀ k : Fin K, 0 ≤ amp k)
    (hNcp : ∀ k : Fin K, tap k + 1 ≤ Ncp) (hN : Ncp ≤ N)
    (hτMax : ∀ k : Fin K, Finset.univ.sup tap - tap k ≤ τMax) :
    ReflectionFeasible (lemma1Reflection phase) ∧
    DelayFeasible τMax Ncp (fun k ↦ tap k + 1) (lemma1Delay tap) ∧
    (∀ n : Fin N,
      subcarrierCFR (fun k ↦ tap k + 1) (oneTapChannel tap amp phase)
          (lemma1Reflection phase) (lemma1Delay tap) n =
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) *
          ((Finset.univ.sup tap : ℕ) : ℂ) / (N : ℂ)) * ∑ k : Fin K, (amp k : ℂ)) ∧
    (∀ n : Fin N,
      ‖subcarrierCFR (fun k ↦ tap k + 1) (oneTapChannel tap amp phase)
          (lemma1Reflection phase) (lemma1Delay tap) n‖ =
        ∑ k : Fin K, amp k) := by
  refine ⟨lemma1Reflection_feasible phase, lemma1Delay_feasible hNcp hτMax, ?_, ?_⟩
  · intro n
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [subcarrierCFR_apply, compositeCIR_apply]
    · obtain ⟨k₀⟩ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      have hk₀_Ncp : tap k₀ + 1 ≤ Ncp := hNcp k₀
      have hsup_le : Finset.univ.sup tap ≤ Ncp - 1 := by
        refine Finset.sup_le fun j _ ↦ ?_
        have hj := hNcp j
        omega
      have hsup_lt_N : Finset.univ.sup tap < N := by omega
      rw [subcarrierCFR_apply]
      simp_rw [lemma1_compositeCIR_eq tap amp phase hNcp hN]
      let i₀ : Fin N := ⟨Finset.univ.sup tap, hsup_lt_N⟩
      trans ∑ i : Fin N, if i = i₀ then dftMatrix N n i₀ * ∑ k : Fin K, (amp k : ℂ) else 0
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi; simp [i₀]
        · have hne : (i : ℕ) ≠ Finset.univ.sup tap := fun h ↦ hi (Fin.ext h)
          simp [hi, hne]
      · simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, dftMatrix_apply]
        congr 2
        simp only [i₀]
        ring
  · intro n
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [subcarrierCFR_apply, compositeCIR_apply]
    · obtain ⟨k₀⟩ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      have hk₀_Ncp : tap k₀ + 1 ≤ Ncp := hNcp k₀
      have hsup_le : Finset.univ.sup tap ≤ Ncp - 1 := by
        refine Finset.sup_le fun j _ ↦ ?_
        have hj := hNcp j
        omega
      have hsup_lt_N : Finset.univ.sup tap < N := by omega
      have hsum_cast : (∑ k : Fin K, (amp k : ℂ)) = ((∑ k : Fin K, amp k : ℝ) : ℂ) := by
        push_cast; rfl
      rw [subcarrierCFR_apply]
      simp_rw [lemma1_compositeCIR_eq tap amp phase hNcp hN]
      let i₀ : Fin N := ⟨Finset.univ.sup tap, hsup_lt_N⟩
      have hcollapse :
          (∑ i : Fin N, dftMatrix N n i *
            if (i : ℕ) = Finset.univ.sup tap then ∑ k : Fin K, (amp k : ℂ) else 0) =
          dftMatrix N n i₀ * ∑ k : Fin K, (amp k : ℂ) := by
        trans ∑ i : Fin N, if i = i₀ then dftMatrix N n i₀ * ∑ k : Fin K, (amp k : ℂ) else 0
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i = i₀
          · subst hi; simp [i₀]
          · have hne : (i : ℕ) ≠ Finset.univ.sup tap := fun h ↦ hi (Fin.ext h)
            simp [hi, hne]
        · simp [Finset.sum_ite_eq']
      rw [hcollapse, norm_mul, norm_dftMatrix_apply, one_mul, hsum_cast, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hamp k)]

/-- Global subcarrier CFR magnitude upper bound: for any unit-modulus reflection vector `φ`
(`ReflectionFeasible φ`) and arbitrary delays `τ` (even with cyclic wrap-around),
`‖subcarrierCFR ... n‖ ≤ ∑ k, amp k` on every subcarrier `n : Fin N`. Thus Lemma 1 achieves the
global upper bound simultaneously on all subcarriers. -/
theorem subcarrierCFR_oneTap_norm_le_sum_amp {K N : ℕ} {tap : Fin K → ℕ}
    {amp : Fin K → ℝ} (phase : Fin K → ℝ)
    (hamp : ∀ k : Fin K, 0 ≤ amp k) (htap : ∀ k : Fin K, tap k < N)
    {φ : Fin K → Fin 1 → ℂ} (hφ : ReflectionFeasible φ)
    (τ : Fin K → Fin 1 → ℕ) (n : Fin N) :
    ‖subcarrierCFR (fun k ↦ tap k + 1) (oneTapChannel tap amp phase) φ τ n‖ ≤
      ∑ k : Fin K, amp k := by
  rw [subcarrierCFR_apply]
  simp_rw [compositeCIR_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    compositeElementCIR_apply, oneTapChannel_apply]
  have hswap :
      (∑ i : Fin N, dftMatrix N n i *
        ∑ k : Fin K, φ k 0 *
          (cyclicShiftMatrix N (τ k 0) *ᵥ zeroPad (oneTapCIR tap amp phase k)) i) =
      ∑ k : Fin K, φ k 0 *
        ∑ i : Fin N, dftMatrix N n i *
          (cyclicShiftMatrix N (τ k 0) *ᵥ zeroPad (oneTapCIR tap amp phase k)) i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hswap]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (htap k)
  have : NeZero N := ⟨by omega⟩
  let t : Fin N := ⟨τ k 0 % N, Nat.mod_lt _ hNpos⟩
  let l₀ : Fin N := ⟨tap k, htap k⟩
  let i₀ : Fin N := l₀ + t
  have hinner :
      (∑ i : Fin N, dftMatrix N n i *
        (cyclicShiftMatrix N (τ k 0) *ᵥ zeroPad (oneTapCIR tap amp phase k)) i) =
      dftMatrix N n i₀ * ((amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ))) := by
    trans ∑ i : Fin N, if i = i₀ then
        dftMatrix N n i₀ * ((amp k : ℂ) * Complex.exp (Complex.I * (phase k : ℂ))) else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cyclicShiftMatrix_mulVec, zeroPad_oneTapCIR_apply]
      by_cases hi : i = i₀
      · subst hi
        have hsub : i₀ - t = l₀ := add_sub_cancel_right l₀ t
        have hval : ((i₀ - ⟨τ k 0 % N, Nat.mod_lt _ hNpos⟩ : Fin N) : ℕ) = tap k :=
          congrArg Fin.val hsub
        simp [hval]
      · have hsub_ne : i - t ≠ l₀ := fun h ↦ hi (by
          calc i = (i - t) + t := (sub_add_cancel i t).symm
            _ = l₀ + t := by rw [h])
        have hval_ne : ((i - ⟨τ k 0 % N, Nat.mod_lt _ hNpos⟩ : Fin N) : ℕ) ≠ tap k :=
          fun h ↦ hsub_ne (Fin.ext h)
        simp [hi, hval_ne]
    · simp [Finset.sum_ite_eq']
  rw [hinner, norm_mul, hφ k 0, one_mul, norm_mul, norm_dftMatrix_apply, one_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (hamp k),
    show Complex.I * (phase k : ℂ) = (phase k : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

end Lemma1

/-! ### Square RIS Array Delay Tolerance Bound -/

section SquareRISArray

/-- Exact algebraic equivalence for the square RIS array delay-spread bound
(`bare_jrnl_comsoc.tex` lines 256–260): for `M ≥ 0` elements with spacing `d > 0`, sampling
rate `f_s > 0`, and speed of light `c > 0`,
`2√2(√M - 1)d < c / (2 f_s) ↔ M < (c / (4√2 f_s d) + 1)²`. -/
theorem squareRIS_delayTolerance_iff {M d fs c : ℝ}
    (hM : 0 ≤ M) (hd : 0 < d) (hfs : 0 < fs) (hc : 0 < c) :
    2 * Real.sqrt 2 * (Real.sqrt M - 1) * d < c / (2 * fs) ↔
      M < (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden1 : 0 < 2 * Real.sqrt 2 * d := by positivity
  have hstep1 :
      2 * Real.sqrt 2 * (Real.sqrt M - 1) * d < c / (2 * fs) ↔
        Real.sqrt M - 1 < c / (4 * Real.sqrt 2 * fs * d) := by
    have hrew : 2 * Real.sqrt 2 * (Real.sqrt M - 1) * d =
        (Real.sqrt M - 1) * (2 * Real.sqrt 2 * d) := by ring
    rw [hrew, ← lt_div_iff₀ hden1]
    have hdiv : c / (2 * fs) / (2 * Real.sqrt 2 * d) = c / (4 * Real.sqrt 2 * fs * d) := by
      field_simp [hfs.ne', hsqrt2.ne', hd.ne']
      ring
    rw [hdiv]
  have hstep2 :
      Real.sqrt M - 1 < c / (4 * Real.sqrt 2 * fs * d) ↔
        Real.sqrt M < c / (4 * Real.sqrt 2 * fs * d) + 1 := by
    constructor <;> intro h <;> linarith
  have hrhs_pos : 0 < c / (4 * Real.sqrt 2 * fs * d) + 1 := by positivity
  have hstep3 :
      Real.sqrt M < c / (4 * Real.sqrt 2 * fs * d) + 1 ↔
        M < (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 := by
    constructor
    · intro h
      have hsq : (Real.sqrt M) ^ 2 < (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 := by
        nlinarith [Real.sqrt_nonneg M]
      rwa [Real.sq_sqrt hM] at hsq
    · intro h
      have hsq : (Real.sqrt M) ^ 2 < (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 := by
        rwa [Real.sq_sqrt hM]
      nlinarith [Real.sqrt_nonneg M]
  exact hstep1.trans (hstep2.trans hstep3)

/-- Numerical instantiation (`bare_jrnl_comsoc.tex` lines 260–262) at `c = 3 × 10^8 m/s`,
`f_c = 3 GHz`, `f_s = 50 MHz`, and half-wavelength spacing `d = c / (2 f_c) = 0.05 m`:
1. The leading-term approximation equals `c² / (32 f_s² d²) = 450` (`M_max = 450`).
2. The exact upper threshold `(c / (4√2 f_s d) + 1)² = 451 + 30√2` lies strictly between `493`
   and `494`, so `M = 450` (and in fact any `M ≤ 493`) satisfies the delay tolerance bound. -/
theorem squareRIS_delayTolerance_example :
    let c : ℝ := 3 * 10 ^ 8
    let fc : ℝ := 3 * 10 ^ 9
    let fs : ℝ := 50 * 10 ^ 6
    let d : ℝ := c / (2 * fc)
    d = 1 / 20 ∧
    c ^ 2 / (32 * fs ^ 2 * d ^ 2) = 450 ∧
    (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 = 451 + 30 * Real.sqrt 2 ∧
    493 < (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 ∧
    (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 < 494 ∧
    2 * Real.sqrt 2 * (Real.sqrt 450 - 1) * d < c / (2 * fs) := by
  intro c fc fs d
  have hd : d = 1 / 20 := by
    simp only [d, c, fc]
    norm_num
  have happrox : c ^ 2 / (32 * fs ^ 2 * d ^ 2) = 450 := by
    rw [hd]
    simp only [c, fs]
    norm_num
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hfrac : c / (4 * Real.sqrt 2 * fs * d) = 15 * Real.sqrt 2 := by
    rw [hd]
    simp only [c, fs]
    field_simp [hsqrt2_ne]
    nlinarith [hsqrt2_sq]
  have hexact : (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 = 451 + 30 * Real.sqrt 2 := by
    rw [hfrac]
    nlinarith [hsqrt2_sq]
  have hsqrt2_bounds : 1.4 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.42 := by
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    constructor <;> nlinarith [hsqrt2_sq]
  have hlow : 493 < (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 := by
    rw [hexact]; linarith [hsqrt2_bounds.1]
  have hhigh : (c / (4 * Real.sqrt 2 * fs * d) + 1) ^ 2 < 494 := by
    rw [hexact]; linarith [hsqrt2_bounds.2]
  have h450 : 2 * Real.sqrt 2 * (Real.sqrt 450 - 1) * d < c / (2 * fs) := by
    rw [squareRIS_delayTolerance_iff (by norm_num) (by rw [hd]; norm_num)
      (by simp only [fs]; norm_num) (by simp only [c]; norm_num)]
    linarith
  exact ⟨hd, happrox, hexact, hlow, hhigh, h450⟩

end SquareRISArray

/-! ### Fig. 2 Three-RIS Coherent Superposition Example -/

section Fig2Example

/-- 0-based tap indices `[0, 1, 3]` corresponding to `L_1 = 1, L_2 = 2, L_3 = 4` in Fig. 2
(`bare_jrnl_comsoc.tex` line 263). -/
@[expose] def fig2Tap : Fin 3 → ℕ := ![0, 1, 3]

theorem fig2Tap_def : fig2Tap = ![0, 1, 3] := rfl

/-- Channel amplitudes `[1, 1/2, 1/4]` in Fig. 2 (`bare_jrnl_comsoc.tex` line 263). -/
@[expose] noncomputable def fig2Amp : Fin 3 → ℝ := ![1, 1 / 2, 1 / 4]

theorem fig2Amp_def : fig2Amp = ![1, 1 / 2, 1 / 4] := rfl

/-- Channel phases `[0, 3π/4, 3π/2]` in Fig. 2 (`bare_jrnl_comsoc.tex` line 263). -/
@[expose] noncomputable def fig2Phase : Fin 3 → ℝ := ![0, 3 * Real.pi / 4, 3 * Real.pi / 2]

theorem fig2Phase_def : fig2Phase = ![0, 3 * Real.pi / 4, 3 * Real.pi / 2] := rfl

theorem fig2Tap_sup : Finset.univ.sup fig2Tap = 3 := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ ↦ ?_
    fin_cases k <;> decide
  · exact Finset.le_sup (f := fig2Tap) (Finset.mem_univ 2)

theorem fig2_lemma1Delay_eq :
    lemma1Delay fig2Tap = fun (k : Fin 3) (_ : Fin 1) ↦ ![3, 2, 0] k := by
  ext k m
  rw [lemma1Delay_apply, fig2Tap_sup]
  fin_cases k <;> rfl

theorem fig2_sum_amp : ∑ k : Fin 3, fig2Amp k = 7 / 4 := by
  simp only [Fin.sum_univ_three, fig2Amp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

/-- Under DAM (`φ_k = e^{-j ∠h_k}`, `τ̄ = [3, 2, 0]`), the 3-RIS example in Fig. 2 achieves
frequency-flat coherent superposition `‖d_n‖ = 1 + 1/2 + 1/4 = 7/4` on every subcarrier
`n : Fin 256` (`bare_jrnl_comsoc.tex` line 263). -/
theorem fig2_dam_coherent_superposition (n : Fin 256) :
    ‖subcarrierCFR (fun k ↦ fig2Tap k + 1) (oneTapChannel fig2Tap fig2Amp fig2Phase)
        (lemma1Reflection fig2Phase) (lemma1Delay fig2Tap) n‖ = 7 / 4 := by
  have h1 := (lemma1_coherent_superposition (τMax := 3) (Ncp := 4) (N := 256)
    (tap := fig2Tap) (amp := fig2Amp) fig2Phase
    (fun k ↦ by fin_cases k <;> simp [fig2Amp])
    (fun k ↦ by fin_cases k <;> simp [fig2Tap])
    (by norm_num)
    (fun k ↦ by rw [fig2Tap_sup]; exact Nat.sub_le _ _)).2.2.2 n
  rw [h1, fig2_sum_amp]

/-- Without DAM (`τ̄ = 0`), the composite CFR on subcarrier `n` reduces to the direct sum of
phase-weighted single-RIS CFRs `∑_k φ_{k,0} d_{n,k}`. -/
theorem subcarrierCFR_zeroDelay_eq {K N : ℕ} {tap : Fin K → ℕ}
    (amp phase : Fin K → ℝ) (htap : ∀ k : Fin K, tap k < N)
    (φ : Fin K → Fin 1 → ℂ) (n : Fin N) :
    subcarrierCFR (fun k ↦ tap k + 1) (oneTapChannel tap amp phase) φ (fun _ _ ↦ 0) n =
      ∑ k : Fin K, φ k 0 * singleRISOneTapCFR N tap amp phase k n := by
  rw [subcarrierCFR_apply]
  simp_rw [compositeCIR_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    compositeElementCIR_apply, oneTapChannel_apply]
  have hswap :
      (∑ i : Fin N, dftMatrix N n i *
        ∑ k : Fin K, φ k 0 *
          (cyclicShiftMatrix N 0 *ᵥ zeroPad (oneTapCIR tap amp phase k)) i) =
      ∑ k : Fin K, φ k 0 *
        ∑ i : Fin N, dftMatrix N n i *
          (cyclicShiftMatrix N 0 *ᵥ zeroPad (oneTapCIR tap amp phase k)) i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (htap k)
  have : NeZero N := ⟨by omega⟩
  congr 1
  rw [singleRISOneTapCFR_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cyclicShiftMatrix_mulVec]
  simp

/-- Without DAM (`τ̄ = 0`), even when phase shifts are aligned at subcarrier `0`
(`φ_k = e^{-j ∠h_k}`), at subcarrier `n = 128` (`e^{-2πj·128·l/256} = (-1)^l`) the three
reflected paths interfere destructively (`1 - 1/2 - 1/4 = 1/4`), yielding `‖d_{128}‖ = 1/4 < 7/4`
(`bare_jrnl_comsoc.tex` line 263). -/
theorem fig2_noDAM_alignedAtZero_subcarrier128 :
    let n128 : Fin 256 := ⟨128, by norm_num⟩
    subcarrierCFR (fun k ↦ fig2Tap k + 1) (oneTapChannel fig2Tap fig2Amp fig2Phase)
        (lemma1Reflection fig2Phase) (fun _ _ ↦ 0) n128 = (1 / 4 : ℂ) ∧
    ‖subcarrierCFR (fun k ↦ fig2Tap k + 1) (oneTapChannel fig2Tap fig2Amp fig2Phase)
        (lemma1Reflection fig2Phase) (fun _ _ ↦ 0) n128‖ = 1 / 4 ∧
    ‖subcarrierCFR (fun k ↦ fig2Tap k + 1) (oneTapChannel fig2Tap fig2Amp fig2Phase)
        (lemma1Reflection fig2Phase) (fun _ _ ↦ 0) n128‖ < 7 / 4 := by
  intro n128
  have htap : ∀ k : Fin 3, fig2Tap k < 256 := fun k ↦ by fin_cases k <;> simp [fig2Tap]
  have hterm : ∀ k : Fin 3,
      lemma1Reflection fig2Phase k 0 *
        singleRISOneTapCFR 256 fig2Tap fig2Amp fig2Phase k n128 =
      (fig2Amp k : ℂ) * (-1 : ℂ) ^ fig2Tap k := fun k ↦ by
    rw [lemma1Reflection_apply, singleRISOneTapCFR_eq fig2Tap fig2Amp fig2Phase k (htap k) n128]
    have hphase :
        Complex.exp (-Complex.I * (fig2Phase k : ℂ)) *
          ((fig2Amp k : ℂ) * Complex.exp (Complex.I * (fig2Phase k : ℂ))) =
        (fig2Amp k : ℂ) := by
      calc Complex.exp (-Complex.I * (fig2Phase k : ℂ)) *
            ((fig2Amp k : ℂ) * Complex.exp (Complex.I * (fig2Phase k : ℂ)))
        _ = (fig2Amp k : ℂ) *
              (Complex.exp (-Complex.I * (fig2Phase k : ℂ)) *
                Complex.exp (Complex.I * (fig2Phase k : ℂ))) := by ring
        _ = (fig2Amp k : ℂ) *
              Complex.exp (-Complex.I * (fig2Phase k : ℂ) + Complex.I * (fig2Phase k : ℂ)) := by
            rw [← Complex.exp_add]
        _ = (fig2Amp k : ℂ) := by simp
    have hdft :
        Complex.exp (-2 * Real.pi * Complex.I * (n128 : ℂ) * (fig2Tap k : ℂ) / 256) =
        (-1 : ℂ) ^ fig2Tap k := by
      have hexp :
          -2 * Real.pi * Complex.I * (n128 : ℂ) * (fig2Tap k : ℂ) / 256 =
          (fig2Tap k : ℕ) * (-(Real.pi * Complex.I)) := by
        simp only [n128]
        push_cast
        ring
      rw [hexp, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    calc Complex.exp (-Complex.I * (fig2Phase k : ℂ)) *
          ((fig2Amp k : ℂ) * Complex.exp (Complex.I * (fig2Phase k : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (n128 : ℂ) * (fig2Tap k : ℂ) / 256))
      _ = (Complex.exp (-Complex.I * (fig2Phase k : ℂ)) *
            ((fig2Amp k : ℂ) * Complex.exp (Complex.I * (fig2Phase k : ℂ)))) *
          Complex.exp (-2 * Real.pi * Complex.I * (n128 : ℂ) * (fig2Tap k : ℂ) / 256) := by ring
      _ = (fig2Amp k : ℂ) * (-1 : ℂ) ^ fig2Tap k := by rw [hphase, hdft]
  have hval :
      subcarrierCFR (fun k ↦ fig2Tap k + 1) (oneTapChannel fig2Tap fig2Amp fig2Phase)
        (lemma1Reflection fig2Phase) (fun _ _ ↦ 0) n128 = (1 / 4 : ℂ) := by
    rw [subcarrierCFR_zeroDelay_eq fig2Amp fig2Phase htap]
    simp_rw [hterm]
    simp only [Fin.sum_univ_three, fig2Tap, fig2Amp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hnorm :
      ‖subcarrierCFR (fun k ↦ fig2Tap k + 1) (oneTapChannel fig2Tap fig2Amp fig2Phase)
        (lemma1Reflection fig2Phase) (fun _ _ ↦ 0) n128‖ = 1 / 4 := by
    rw [hval]
    norm_num
  exact ⟨hval, hnorm, by linarith⟩

/-- Without DAM (`τ̄ = 0`) and with unit reflection coefficients `φ_k = 1`, at subcarrier
`n = 128` the CFR magnitude is strictly below `7 / 4` (`bare_jrnl_comsoc.tex` line 263). -/
theorem fig2_noDAM_unitPhase_subcarrier128 :
    let n128 : Fin 256 := ⟨128, by norm_num⟩
    ‖subcarrierCFR (fun k ↦ fig2Tap k + 1) (oneTapChannel fig2Tap fig2Amp fig2Phase)
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) n128‖ < 7 / 4 := by
  intro n128
  have htap : ∀ k : Fin 3, fig2Tap k < 256 := fun k ↦ by fin_cases k <;> simp [fig2Tap]
  rw [subcarrierCFR_zeroDelay_eq fig2Amp fig2Phase htap]
  simp only [one_mul, Fin.sum_univ_three]
  have hd0 : singleRISOneTapCFR 256 fig2Tap fig2Amp fig2Phase 0 n128 = 1 := by
    rw [singleRISOneTapCFR_eq fig2Tap fig2Amp fig2Phase 0 (htap 0) n128]
    simp [fig2Amp, fig2Phase, fig2Tap]
  have hd2 : singleRISOneTapCFR 256 fig2Tap fig2Amp fig2Phase 2 n128 = (1 / 4 : ℂ) * Complex.I := by
    rw [singleRISOneTapCFR_eq fig2Tap fig2Amp fig2Phase 2 (htap 2) n128]
    have ha2 : (fig2Amp 2 : ℂ) = (1 / 4 : ℂ) := by simp [fig2Amp]
    have hp2 : (fig2Phase 2 : ℂ) = 3 * Real.pi / 2 := by simp [fig2Phase]
    have ht2 : (fig2Tap 2 : ℂ) = 3 := by simp [fig2Tap]
    have hn128 : (n128 : ℂ) = 128 := by simp [n128]
    rw [ha2, hp2, ht2, hn128]
    have hexp :
        Complex.exp (Complex.I * (3 * Real.pi / 2)) *
          Complex.exp (-2 * Real.pi * Complex.I * 128 * 3 / 256) = Complex.I := by
      rw [← Complex.exp_add]
      have harg :
          Complex.I * (3 * Real.pi / 2) + -2 * Real.pi * Complex.I * 128 * 3 / 256 =
          Real.pi / 2 * Complex.I - 2 * Real.pi * Complex.I := by ring
      rw [harg, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I, div_one]
    calc (1 / 4 : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 2)) *
          Complex.exp (-2 * Real.pi * Complex.I * 128 * 3 / 256)
      _ = (1 / 4 : ℂ) * (Complex.exp (Complex.I * (3 * Real.pi / 2)) *
            Complex.exp (-2 * Real.pi * Complex.I * 128 * 3 / 256)) := by ring
      _ = (1 / 4 : ℂ) * Complex.I := by rw [hexp]
  have hnorm1 : ‖singleRISOneTapCFR 256 fig2Tap fig2Amp fig2Phase 1 n128‖ = 1 / 2 := by
    rw [singleRISOneTapCFR_eq fig2Tap fig2Amp fig2Phase 1 (htap 1) n128, norm_mul, norm_mul]
    have hnorm_exp1 : ‖Complex.exp (Complex.I * (fig2Phase 1 : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hnorm_exp2 :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (n128 : ℂ) * (fig2Tap 1 : ℂ) / (256 : ℕ))‖ =
          1 := by
      have hrew : -2 * Real.pi * Complex.I * (n128 : ℂ) * (fig2Tap 1 : ℂ) / (256 : ℕ) =
          ((-2 * Real.pi * (n128 : ℝ) * (fig2Tap 1 : ℝ) / 256 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hnorm_exp1, hnorm_exp2]
    simp [fig2Amp]
  rw [hd0, hd2]
  have h02_sq : ‖(1 : ℂ) + (1 / 4 : ℂ) * Complex.I‖ ^ 2 = 17 / 16 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have h02_lt : ‖(1 : ℂ) + (1 / 4 : ℂ) * Complex.I‖ < 5 / 4 := by
    have hnn : 0 ≤ ‖(1 : ℂ) + (1 / 4 : ℂ) * Complex.I‖ := norm_nonneg _
    nlinarith
  have hrearr :
      (1 : ℂ) + singleRISOneTapCFR 256 fig2Tap fig2Amp fig2Phase 1 n128 +
        (1 / 4 : ℂ) * Complex.I =
      ((1 : ℂ) + (1 / 4 : ℂ) * Complex.I) +
        singleRISOneTapCFR 256 fig2Tap fig2Amp fig2Phase 1 n128 := by ring
  rw [hrearr]
  calc ‖((1 : ℂ) + (1 / 4 : ℂ) * Complex.I) +
          singleRISOneTapCFR 256 fig2Tap fig2Amp fig2Phase 1 n128‖
    _ ≤ ‖(1 : ℂ) + (1 / 4 : ℂ) * Complex.I‖ +
          ‖singleRISOneTapCFR 256 fig2Tap fig2Amp fig2Phase 1 n128‖ := norm_add_le _ _
    _ < 5 / 4 + 1 / 2 := by linarith
    _ = 7 / 4 := by norm_num

end Fig2Example

/-! ### Section VI-D Practical DAM Exponential Power Decay Model -/

section DAMPowerDecay

/-- Practical DAM exponential power decay factor `p_decay = η^{τ̄}` (`bare_jrnl_comsoc.tex`
Section VI-D, line 389). -/
def damDecayFactor (η : ℝ) (τ : ℕ) : ℝ :=
  η ^ τ

theorem damDecayFactor_def (η : ℝ) (τ : ℕ) :
    damDecayFactor η τ = η ^ τ := by
  rfl

@[simp, grind =]
theorem damDecayFactor_apply (η : ℝ) (τ : ℕ) :
    damDecayFactor η τ = η ^ τ := by
  rfl

theorem damDecayFactor_nonneg {η : ℝ} (hη : 0 ≤ η) (τ : ℕ) :
    0 ≤ damDecayFactor η τ :=
  pow_nonneg hη τ

theorem damDecayFactor_le_one {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (τ : ℕ) :
    damDecayFactor η τ ≤ 1 :=
  pow_le_one₀ hη₀ hη₁

theorem damDecayFactor_anti {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) :
    damDecayFactor η τ₂ ≤ damDecayFactor η τ₁ :=
  pow_le_pow_of_le_one hη₀ hη₁ hτ

/-- Effective reflection coefficient `√(η^{τ̄_{k,m}}) φ_{k,m}` incorporating exponential DAM
power decay `p_decay = η^{τ̄}` (`bare_jrnl_comsoc.tex` line 389). -/
noncomputable def attenuatedReflection {K M : ℕ} (η : ℝ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : Fin K → Fin M → ℂ :=
  fun k m ↦ (Real.sqrt (damDecayFactor η (τ k m)) : ℂ) * φ k m

theorem attenuatedReflection_def {K M : ℕ} (η : ℝ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    attenuatedReflection η φ τ =
      fun (k : Fin K) (m : Fin M) ↦ (Real.sqrt (damDecayFactor η (τ k m)) : ℂ) * φ k m := by
  rfl

@[simp, grind =]
theorem attenuatedReflection_apply {K M : ℕ} (η : ℝ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (k : Fin K) (m : Fin M) :
    attenuatedReflection η φ τ k m =
      (Real.sqrt (damDecayFactor η (τ k m)) : ℂ) * φ k m := by
  rfl

/-- Element reflected power scales by `‖√(η^{τ̄}) φ‖² = η^{τ̄}` when `0 ≤ η` and `‖φ‖ = 1`. -/
theorem norm_sq_attenuatedReflection {K M : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {φ : Fin K → Fin M → ℂ} (hφ : ReflectionFeasible φ)
    (τ : Fin K → Fin M → ℕ) (k : Fin K) (m : Fin M) :
    ‖attenuatedReflection η φ τ k m‖ ^ 2 = damDecayFactor η (τ k m) := by
  rw [attenuatedReflection_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hφ k m, mul_one,
    Real.sq_sqrt (damDecayFactor_nonneg hη _)]

/-- Channel frequency response under practical DAM exponential power decay `p_decay = η^{τ̄}`
(`bare_jrnl_comsoc.tex` Section VI-D, line 389). -/
noncomputable def subcarrierCFRAttenuated {K M N : ℕ} (η : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : Fin N → ℂ :=
  subcarrierCFR (N := N) L h (attenuatedReflection η φ τ) τ

theorem subcarrierCFR_attenuated_def {K M N : ℕ} (η : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    subcarrierCFRAttenuated (N := N) η L h φ τ =
      subcarrierCFR (N := N) L h (attenuatedReflection η φ τ) τ := by
  rfl

/-- Under Lemma 1 phase and delay alignment with DAM power decay factor `η`, the composite
CFR remains frequency-flat with amplitude `∑_k |h_k| √(η^{τ̄_k})`. -/
theorem lemma1_subcarrierCFR_attenuated_eq {K Ncp N : ℕ} (η : ℝ)
    {tap : Fin K → ℕ} {amp : Fin K → ℝ} (phase : Fin K → ℝ)
    (hamp : ∀ k : Fin K, 0 ≤ amp k)
    (hNcp : ∀ k : Fin K, tap k + 1 ≤ Ncp) (hN : Ncp ≤ N) (n : Fin N) :
    subcarrierCFRAttenuated η (fun k ↦ tap k + 1) (oneTapChannel tap amp phase)
        (lemma1Reflection phase) (lemma1Delay tap) n =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) *
        ((Finset.univ.sup tap : ℕ) : ℂ) / (N : ℂ)) *
        ∑ k : Fin K,
          ((amp k * Real.sqrt (damDecayFactor η (Finset.univ.sup tap - tap k)) : ℝ) : ℂ) ∧
    ‖subcarrierCFRAttenuated η (fun k ↦ tap k + 1) (oneTapChannel tap amp phase)
        (lemma1Reflection phase) (lemma1Delay tap) n‖ =
      ∑ k : Fin K, amp k * Real.sqrt (damDecayFactor η (Finset.univ.sup tap - tap k)) := by
  let amp' : Fin K → ℝ :=
    fun k ↦ amp k * Real.sqrt (damDecayFactor η (Finset.univ.sup tap - tap k))
  have hchan_eq :
      subcarrierCFRAttenuated η (fun k ↦ tap k + 1) (oneTapChannel tap amp phase)
        (lemma1Reflection phase) (lemma1Delay tap) n =
      subcarrierCFR (fun k ↦ tap k + 1) (oneTapChannel tap amp' phase)
        (lemma1Reflection phase) (lemma1Delay tap) n := by
    rw [subcarrierCFR_attenuated_def, subcarrierCFR_apply, subcarrierCFR_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [compositeCIR_apply, compositeCIR_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      compositeElementCIR_apply, attenuatedReflection_apply, oneTapChannel_apply,
      lemma1Delay_apply]
    have hvec :
        zeroPad (N := N) (oneTapCIR tap amp' phase k) =
        (Real.sqrt (damDecayFactor η (Finset.univ.sup tap - tap k)) : ℂ) •
          zeroPad (N := N) (oneTapCIR tap amp phase k) := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, zeroPad_oneTapCIR_apply, amp']
      split_ifs <;> push_cast <;> ring
    rw [hvec, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hamp' : ∀ k : Fin K, 0 ≤ amp' k := fun k ↦
    mul_nonneg (hamp k) (Real.sqrt_nonneg _)
  have hL1 := (lemma1_coherent_superposition (τMax := Finset.univ.sup tap) (tap := tap)
    (amp := amp') phase hamp' hNcp hN (fun _ ↦ Nat.sub_le _ _)).2.2
  rw [hchan_eq]
  exact ⟨hL1.1 n, hL1.2 n⟩

/-- In the 3-RIS example of Fig. 2 with practical DAM decay factor `η = 4/5 = 0.8`
(`bare_jrnl_comsoc.tex` Section VI-D, line 389), the aligned CFR amplitude across all
subcarriers is `1 · (4/5)^{3/2} + (1/2) · (4/5) + (1/4) · 1 > 1/4`, outperforming the no-DAM
worst-subcarrier CFR magnitude `1/4`. -/
theorem fig2_attenuated_eta_four_fifths (n : Fin 256) :
    ‖subcarrierCFRAttenuated (4 / 5) (fun k ↦ fig2Tap k + 1)
        (oneTapChannel fig2Tap fig2Amp fig2Phase)
        (lemma1Reflection fig2Phase) (lemma1Delay fig2Tap) n‖ =
      1 * (4 / 5 : ℝ) ^ ((3 : ℝ) / 2) + (1 / 2) * (4 / 5) + (1 / 4) * 1 ∧
    (1 / 4 : ℝ) <
      ‖subcarrierCFRAttenuated (4 / 5) (fun k ↦ fig2Tap k + 1)
        (oneTapChannel fig2Tap fig2Amp fig2Phase)
        (lemma1Reflection fig2Phase) (lemma1Delay fig2Tap) n‖ := by
  have hnorm := (lemma1_subcarrierCFR_attenuated_eq (Ncp := 4) (N := 256)
    (tap := fig2Tap) (amp := fig2Amp) (4 / 5) fig2Phase
    (fun k ↦ by fin_cases k <;> simp [fig2Amp])
    (fun k ↦ by fin_cases k <;> simp [fig2Tap])
    (by norm_num) n).2
  rw [hnorm, fig2Tap_sup]
  simp only [Fin.sum_univ_three, fig2Tap, fig2Amp, damDecayFactor_apply]
  have ha0 : ![1, 1 / 2, 1 / 4] (0 : Fin 3) = (1 : ℝ) := rfl
  have ha1 : ![1, 1 / 2, 1 / 4] (1 : Fin 3) = (1 / 2 : ℝ) := rfl
  have ha2 : ![1, 1 / 2, 1 / 4] (2 : Fin 3) = (1 / 4 : ℝ) := rfl
  have ht0 : (![0, 1, 3] : Fin 3 → ℕ) 0 = 0 := rfl
  have ht1 : (![0, 1, 3] : Fin 3 → ℕ) 1 = 1 := rfl
  have ht2 : (![0, 1, 3] : Fin 3 → ℕ) 2 = 3 := rfl
  rw [ha0, ha1, ha2, ht0, ht1, ht2]
  have hterm0 : Real.sqrt ((4 / 5 : ℝ) ^ (3 - 0)) = (4 / 5 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show 3 - 0 = 3 by decide, Real.sqrt_eq_rpow, ← Real.rpow_natCast (4 / 5 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hterm1 : Real.sqrt ((4 / 5 : ℝ) ^ (3 - 1)) = 4 / 5 := by
    rw [show 3 - 1 = 2 by decide, Real.sqrt_sq (by norm_num)]
  have hterm2 : Real.sqrt ((4 / 5 : ℝ) ^ (3 - 3)) = 1 := by
    simp
  rw [hterm0, hterm1, hterm2]
  have hpos : 0 < (4 / 5 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  refine ⟨rfl, ?_⟩
  linarith

end DAMPowerDecay

end Papers.arxiv_2110_09291
