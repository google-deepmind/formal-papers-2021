module

public import Papers.arxiv_2103_13525.OutageProbability
import Papers.arxiv_2103_13525.ChannelModel
import Papers.arxiv_2103_13525.EMMixture
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Statement Discrepancies and Counterexamples for arXiv:2103.13525v2

Formalizes compiling counterexamples for the mathematical discrepancies documented in `README.md`
under `## Formalization Notes` for `Lopez_Martinez_WCL2021-0814.tex` (`arXiv:2103.13525v2`),
matching the compiled source verbatim and demonstrating why the repairs in `ChannelModel.lean`,
`EMMixture.lean`, and `OutageProbability.lean` are necessary.

## Main declarations

* `Papers.arxiv_2103_13525.literalEq12OP`,
  `Papers.arxiv_2103_13525.erratum_eq12_literal_eq_neg_one`,
  `Papers.arxiv_2103_13525.erratum_eq12_literal_pos_rate_neg`: Proposition 1 / compiled Eq. `(12)`
  (`Lopez_Martinez_WCL2021-0814.tex:248-255`) omits the mixture weights `ω_i`, yielding `-1` at
  `R_th ≤ 0` universally and `< 0` even at a strictly positive target rate `R_th = log_2(3/2)`.
* `Papers.arxiv_2103_13525.literalEq10Responsibility`,
  `Papers.arxiv_2103_13525.erratum_eq10_literal_collapses_to_weight`,
  `Papers.arxiv_2103_13525.erratum_eq10_literal_ne_posterior`: compiled Eq. `(10)`
  (`Lopez_Martinez_WCL2021-0814.tex:203-206`) writes `(m_i, Ω_i)` instead of `(m_l, Ω_l)` in the
  denominator, causing every responsibility `τ_{ij}` to collapse identically to the prior weight
  `ω_i` regardless of the sample `h_j` and to disagree with the true Bayesian E-step posterior.
* `Papers.arxiv_2103_13525.literalAlg1Delta`,
  `Papers.arxiv_2103_13525.erratum_alg1_delta_and_shape_negative`,
  `Papers.arxiv_2103_13525.erratum_alg1_delta_second_component_denom_mismatch`: Algorithm 1 line
  233 evaluates `Δ_i^k` using old `Ω_i^k` (which can make `Δ_i < 0` and yield a negative Nakagami
  shape `m_i^{(k+1)} < 0`) and divides by `∑_l τ_{1l}^k` instead of `∑_l τ_{il}^k` (distorting the
  second component whenever `∑_l τ_{0l} ≠ ∑_l τ_{1l}`).
* `Papers.arxiv_2103_13525.erratum_multi_antenna_phase_alignment_obstruction`: for `M ≥ 2`
  transmit antennas, a single RIS phase vector `φ : Fin N → ℝ` cannot simultaneously satisfy
  `φ_n = ∠h_sd^q - ∠g_{qn} - ∠h_{2n}` or align `e^{j φ_n} h_{2n} g_{qn}` with `h_sd^q` across
  all `q = 1, …, M` (`Lopez_Martinez_WCL2021-0814.tex:154`).

## Source correspondence

* Section II (`Lopez_Martinez_WCL2021-0814.tex:154`): multi-antenna RIS phase cancellation.
* Section III-A (`Lopez_Martinez_WCL2021-0814.tex:204,210,230,233`): compiled Eq. `(10)`
  (line 204), compiled Eq. `(11)` (line 210), and Algorithm 1 (lines 219–244).
* Section III-B (`Lopez_Martinez_WCL2021-0814.tex:248-255`): Proposition 1 / compiled Eq. `(12)`
  (line 253).

## Source discrepancies

* All items in this module verify mathematical discrepancies present in the compiled source
  `Lopez_Martinez_WCL2021-0814.tex` (`arXiv:2103.13525v2`).
-/

public section

noncomputable section

open Complex Real Matrix TauCeti.Probability

namespace Papers.arxiv_2103_13525

/-! ### Erratum 1: Compiled Eq. (12) Omitting Mixture Weights `ω_i` -/

section Eq12Erratum

/-- Unweighted two-term Gamma-ratio difference
`1 - ∑_{i=0}^1 Γ(m_i, m_i (2^{R_th} - 1) / (Ω_i (P_T / σSq))) / Γ(m_i)`, omitting the mixture
weights `ω_i`. -/
@[nolint defsWithUnderscore]
def literalEq12OP (m Ω : Fin 2 → ℝ) (P_T σSq R_th : ℝ) : ℝ :=
  1 - ∑ i : Fin 2,
    Real.upperIncompleteGamma (m i)
        (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) /
      Real.Gamma (m i)

/-- Definitional unfolding of `literalEq12OP`. -/
theorem literalEq12OP_def (m Ω : Fin 2 → ℝ) (P_T σSq R_th : ℝ) :
    literalEq12OP m Ω P_T σSq R_th =
      1 - ∑ i : Fin 2,
        Real.upperIncompleteGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) /
          Real.Gamma (m i) :=
  literalEq12OP.eq_def m Ω P_T σSq R_th

/-- For every positive parameter tuple `(m, Ω, P_T, σSq)` and every `R_th ≤ 0` (in particular at
`R_th = 0`), `literalEq12OP` evaluates to `-1`. -/
theorem erratum_eq12_literal_eq_neg_one {m Ω : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    {P_T σSq R_th : ℝ} (hP : 0 < P_T) (hσ : 0 < σSq) (hR : R_th ≤ 0) :
    literalEq12OP m Ω P_T σSq R_th = -1 := by
  rw [literalEq12OP_def]
  have hrpow : (2 : ℝ) ^ R_th ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR
  have hsum :
      ∑ i : Fin 2,
          Real.upperIncompleteGamma (m i)
              (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) /
            Real.Gamma (m i) = 2 := by
    have hterm : ∀ i : Fin 2,
        Real.upperIncompleteGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) /
          Real.Gamma (m i) = 1 := by
      intro i
      have harg : m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hm i).le (sub_nonpos.mpr hrpow))
          (mul_pos (hΩ i) (div_pos hP hσ)).le
      rw [Real.upperIncompleteGamma_of_nonpos (hm i) harg,
        div_self (Real.Gamma_pos_of_pos (hm i)).ne']
    simp [hterm]
  linarith

/-- Concrete positive-rate counterexample (`R_th = log_2(3/2) > 0`, `m = ![1, 1]`, `Ω = ![1, 2]`,
`ω = ![1/2, 1/2]`, `P_T = 1`, `σSq = 1`) where `literalEq12OP` is strictly negative while the true
outage probability `outageProb` is strictly positive. -/
theorem erratum_eq12_literal_pos_rate_neg :
    let ω : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let m : Fin 2 → ℝ := ![1, 1]
    let Ω : Fin 2 → ℝ := ![1, 2]
    let P_T : ℝ := 1
    let σSq : ℝ := 1
    let R_th : ℝ := Real.logb 2 (3 / 2)
    0 < R_th ∧
      literalEq12OP m Ω P_T σSq R_th < 0 ∧
      0 < outageProb ω m Ω P_T σSq R_th ∧
      literalEq12OP m Ω P_T σSq R_th ≠ outageProb ω m Ω P_T σSq R_th := by
  intro ω m Ω P_T σSq R_th
  have hω₀ : ∀ i, 0 ≤ ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hωpos : ∀ i, 0 < ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hω₁ : ∑ i, ω i = 1 := by norm_num [ω, Fin.sum_univ_two]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hΩ : ∀ i, 0 < Ω i := fun i ↦ by fin_cases i <;> norm_num [Ω]
  have hR_pos : 0 < R_th := Real.logb_pos one_lt_two (by norm_num)
  have h2R : (2 : ℝ) ^ R_th = 3 / 2 := Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)
  have hlit_lt : literalEq12OP m Ω P_T σSq R_th < 0 := by
    rw [literalEq12OP_def, Fin.sum_univ_two]
    have h0 :
        Real.upperIncompleteGamma (m 0) (m 0 * ((2 : ℝ) ^ R_th - 1) / (Ω 0 * (P_T / σSq))) /
            Real.Gamma (m 0) = Real.exp (-(1 / 2 : ℝ)) := by
      have hm0 : m 0 = 1 := by simp [m]
      have harg0 : m 0 * ((2 : ℝ) ^ R_th - 1) / (Ω 0 * (P_T / σSq)) = 1 / 2 := by
        rw [h2R]
        norm_num [m, Ω, P_T, σSq]
      rw [harg0, hm0, Real.upperIncompleteGamma_one_left (by norm_num), Real.Gamma_one, div_one]
    have h1 :
        Real.upperIncompleteGamma (m 1) (m 1 * ((2 : ℝ) ^ R_th - 1) / (Ω 1 * (P_T / σSq))) /
            Real.Gamma (m 1) = Real.exp (-(1 / 4 : ℝ)) := by
      have hm1 : m 1 = 1 := by simp [m]
      have harg1 : m 1 * ((2 : ℝ) ^ R_th - 1) / (Ω 1 * (P_T / σSq)) = 1 / 4 := by
        rw [h2R]
        norm_num [m, Ω, P_T, σSq]
      rw [harg1, hm1, Real.upperIncompleteGamma_one_left (by norm_num), Real.Gamma_one, div_one]
    rw [h0, h1]
    have hexp0 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    linarith
  have hop_pos : 0 < outageProb ω m Ω P_T σSq R_th := by
    rw [proposition_1_outageProbability hω₀ hω₁ hm hΩ zero_lt_one zero_lt_one R_th,
      nakagamiMixtureOP_eq_regularizedUpperGamma hm]
    have hx_pos : ∀ i, 0 < m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq)) := by
      intro i
      rw [h2R]
      exact div_pos (mul_pos (hm i) (by norm_num)) (mul_pos (hΩ i) (by norm_num [P_T, σSq]))
    have hlt :
        ∑ i : Fin 2,
            ω i *
              Real.regularizedUpperGamma (m i)
                (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) <
          ∑ i : Fin 2, ω i := by
      refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_univ 0, ?_⟩
      · intro i _
        exact mul_le_of_le_one_right (hω₀ i) (Real.regularizedUpperGamma_le_one _ _)
      · exact mul_lt_of_lt_one_right (hωpos 0)
          (Real.regularizedUpperGamma_lt_one (hm 0) (hx_pos 0))
    linarith
  exact ⟨hR_pos, hlit_lt, hop_pos, (hlit_lt.trans hop_pos).ne⟩

end Eq12Erratum

/-! ### Erratum 2: Compiled Eq. (10) Denominator and Algorithm 1 Line 233 -/

section EMErratum

/-- Uncorrected E-step ratio evaluating every denominator component density at `(m_i, Ω_i)` rather
than `(m_l, Ω_l)`. -/
@[nolint defsWithUnderscore]
def literalEq10Responsibility {t : ℕ} (ω m Ω : Fin 2 → ℝ) (h : Fin t → ℝ) (i : Fin 2)
    (j : Fin t) : ℝ :=
  ω i * nakagamiPDFReal (m i) (Ω i) (h j) /
    ∑ l : Fin 2, ω l * nakagamiPDFReal (m i) (Ω i) (h j)

/-- Definitional unfolding of `literalEq10Responsibility`. -/
theorem literalEq10Responsibility_def {t : ℕ} (ω m Ω : Fin 2 → ℝ) (h : Fin t → ℝ) (i : Fin 2)
    (j : Fin t) :
    literalEq10Responsibility ω m Ω h i j =
      ω i * nakagamiPDFReal (m i) (Ω i) (h j) /
        ∑ l : Fin 2, ω l * nakagamiPDFReal (m i) (Ω i) (h j) :=
  literalEq10Responsibility.eq_def ω m Ω h i j

/-- Under simplex weights `∑ l, ω l = 1` and positive parameters and samples,
`literalEq10Responsibility` collapses identically to the prior weight `ω i`, independent of sample
`h j` and component parameters `(m, Ω)`. -/
theorem erratum_eq10_literal_collapses_to_weight {t : ℕ} {ω m Ω : Fin 2 → ℝ}
    (hω₁ : ∑ l : Fin 2, ω l = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    {h : Fin t → ℝ} {j : Fin t} (hj : 0 < h j) (i : Fin 2) :
    literalEq10Responsibility ω m Ω h i j = ω i := by
  rw [literalEq10Responsibility_def, ← Finset.sum_mul, hω₁, one_mul]
  have hpdf_ne : nakagamiPDFReal (m i) (Ω i) (h j) ≠ 0 :=
    ((nakagamiPDFReal_pos_iff (hm i) (hΩ i)).mpr hj).ne'
  field_simp

/-- Concrete counterexample showing `literalEq10Responsibility` disagrees with the Bayesian E-step
posterior `emResponsibility` for distinct Nakagami components. -/
theorem erratum_eq10_literal_ne_posterior :
    let ω : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let m : Fin 2 → ℝ := ![1, 2]
    let Ω : Fin 2 → ℝ := ![1, 1]
    let samples : Fin 2 → ℝ := ![1, 2]
    literalEq10Responsibility ω m Ω samples 0 0 ≠ emResponsibility ω m Ω samples 0 0 := by
  intro ω m Ω samples hEq
  have hω₁ : ∑ l : Fin 2, ω l = 1 := by norm_num [ω, Fin.sum_univ_two]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hΩ : ∀ i, 0 < Ω i := fun i ↦ by fin_cases i <;> norm_num [Ω]
  have hlit : literalEq10Responsibility ω m Ω samples 0 0 = 1 / 2 := by
    rw [erratum_eq10_literal_collapses_to_weight hω₁ hm hΩ (by norm_num [samples])]
    simp [ω]
  have hpost : emResponsibility ω m Ω samples 0 0 = 1 / 2 := hEq.symm.trans hlit
  rw [emResponsibility_def, Fin.sum_univ_two] at hpost
  have hp0 : nakagamiPDFReal (m 0) (Ω 0) (samples 0) = 2 * Real.exp (-1) := by
    rw [nakagamiPDFReal_of_pos (hm 0) (hΩ 0) (by norm_num [samples])]
    have hm0 : m 0 = 1 := by simp [m]
    have hΩ0 : Ω 0 = 1 := by simp [Ω]
    have hs0 : samples 0 = 1 := by simp [samples]
    rw [hm0, hΩ0, hs0, Real.Gamma_one]
    norm_num
  have hp1 : nakagamiPDFReal (m 1) (Ω 1) (samples 0) = 8 * Real.exp (-2) := by
    rw [nakagamiPDFReal_of_pos (hm 1) (hΩ 1) (by norm_num [samples])]
    have hm1 : m 1 = 2 := by simp [m]
    have hΩ1 : Ω 1 = 1 := by simp [Ω]
    have hs0 : samples 0 = 1 := by simp [samples]
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hm1, hΩ1, hs0, hG2, Real.one_rpow, div_one, div_one, Real.rpow_two]
    ring
  have hden_pos :
      0 < ω 0 * nakagamiPDFReal (m 0) (Ω 0) (samples 0) +
        ω 1 * nakagamiPDFReal (m 1) (Ω 1) (samples 0) := by
    have h0 : 0 < ω 0 * nakagamiPDFReal (m 0) (Ω 0) (samples 0) :=
      mul_pos (by norm_num [ω])
        ((nakagamiPDFReal_pos_iff (hm 0) (hΩ 0)).mpr (by norm_num [samples]))
    have h1 : 0 ≤ ω 1 * nakagamiPDFReal (m 1) (Ω 1) (samples 0) :=
      mul_nonneg (by norm_num [ω]) (nakagamiPDFReal_nonneg _ _ _)
    linarith
  have hcross :
      2 * (ω 0 * nakagamiPDFReal (m 0) (Ω 0) (samples 0)) =
        ω 0 * nakagamiPDFReal (m 0) (Ω 0) (samples 0) +
          ω 1 * nakagamiPDFReal (m 1) (Ω 1) (samples 0) := by
    have h' := (div_eq_iff hden_pos.ne').mp hpost
    linarith
  have hw0 : ω 0 = 1 / 2 := by simp [ω]
  have hw1 : ω 1 = 1 / 2 := by simp [ω]
  rw [hw0, hw1, hp0, hp1] at hcross
  have hexp_eq : Real.exp 1 = 4 := by
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hneg1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hneg2 : Real.exp (-2) = ((Real.exp 1)⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) = (-1) + (-1) by norm_num, Real.exp_add, hneg1, sq]
    rw [hneg1, hneg2] at hcross
    field_simp at hcross
    linarith
  have hexp_lt := Real.exp_one_lt_d9
  linarith

/-- Uncorrected log-moment ratio evaluating `log Ω_old` at an arbitrary prior scale parameter and
dividing by component `0`'s responsibility sum `∑_j τ_{0j}` regardless of `i`. -/
@[nolint defsWithUnderscore]
def literalAlg1Delta {t : ℕ} (τ : Fin 2 → Fin t → ℝ) (Ω_old : ℝ) (h : Fin t → ℝ)
    (i : Fin 2) : ℝ :=
  (∑ j : Fin t, τ i j * (Real.log Ω_old - Real.log (h j ^ 2))) / ∑ j : Fin t, τ 0 j

/-- Definitional unfolding of `literalAlg1Delta`. -/
theorem literalAlg1Delta_def {t : ℕ} (τ : Fin 2 → Fin t → ℝ) (Ω_old : ℝ) (h : Fin t → ℝ)
    (i : Fin 2) :
    literalAlg1Delta τ Ω_old h i =
      (∑ j : Fin t, τ i j * (Real.log Ω_old - Real.log (h j ^ 2))) / ∑ j : Fin t, τ 0 j :=
  literalAlg1Delta.eq_def τ Ω_old h i

/-- Evaluating `literalAlg1Delta` at a prior iterate `Ω_old` rather than `emScaleUpdate` can yield
`literalAlg1Delta < 0` and a strictly negative Nakagami shape estimate `emShapeUpdate < 0` even on
distinct positive samples with uniform responsibilities. -/
theorem erratum_alg1_delta_and_shape_negative :
    let τ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let Ω_old : ℝ := 1
    let samples : Fin 2 → ℝ := ![Real.exp (1 / 6), Real.exp (1 / 3)]
    literalAlg1Delta τ Ω_old samples 0 = -1 / 2 ∧
      emShapeUpdate (literalAlg1Delta τ Ω_old samples 0) < 0 ∧
      0 < emDelta τ (emScaleUpdate τ samples 0) samples 0 ∧
      0 < emShapeUpdate (emDelta τ (emScaleUpdate τ samples 0) samples 0) := by
  intro τ Ω_old samples
  have hlog0 : Real.log (samples 0 ^ 2) = 1 / 3 := by
    have h0 : samples 0 = Real.exp (1 / 6) := by simp [samples]
    rw [h0, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.log_exp]
    norm_num
  have hlog1 : Real.log (samples 1 ^ 2) = 2 / 3 := by
    have h1 : samples 1 = Real.exp (1 / 3) := by simp [samples]
    rw [h1, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.log_exp]
    norm_num
  have hlit : literalAlg1Delta τ Ω_old samples 0 = -1 / 2 := by
    rw [literalAlg1Delta_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hΩlog : Real.log Ω_old = 0 := by simp [Ω_old]
    rw [hΩlog, hlog0, hlog1]
    norm_num [τ]
  have hm_neg : emShapeUpdate (literalAlg1Delta τ Ω_old samples 0) < 0 := by
    rw [hlit, emShapeUpdate_def]
    have hnum_pos : 0 < 1 + √(1 + 4 * (-1 / 2 : ℝ) / 3) := by positivity
    have hden_neg : 4 * (-1 / 2 : ℝ) < 0 := by norm_num
    exact div_neg_of_pos_of_neg hnum_pos hden_neg
  have hτ_nn : ∀ j, 0 ≤ τ 0 j := fun _ ↦ by norm_num [τ]
  have hτ_sum : 0 < ∑ j : Fin 2, τ 0 j := by norm_num [τ, Fin.sum_univ_two]
  have hsamp_pos : ∀ j, 0 < samples j := fun j ↦ by
    fin_cases j <;> exact Real.exp_pos _
  have hne : ∃ j₀ j₁ : Fin 2, 0 < τ 0 j₀ ∧ 0 < τ 0 j₁ ∧ samples j₀ ^ 2 ≠ samples j₁ ^ 2 := by
    refine ⟨0, 1, by norm_num [τ], by norm_num [τ], ?_⟩
    intro heq
    have : Real.log (samples 0 ^ 2) = Real.log (samples 1 ^ 2) := congrArg Real.log heq
    linarith [hlog0, hlog1]
  have hΔ_pos := emDelta_pos_of_exists_ne hτ_nn hτ_sum hsamp_pos hne
  exact ⟨hlit, hm_neg, hΔ_pos, emShapeUpdate_pos hΔ_pos⟩

/-- Dividing by component `0`'s responsibility sum `∑_j τ_{0j}` in `literalAlg1Delta` disagrees
with `emDelta` for component `1` whenever the two components carry unequal total responsibility
mass. -/
theorem erratum_alg1_delta_second_component_denom_mismatch :
    let τ : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 3 / 4], ![1 / 4, 1 / 4]]
    let samples : Fin 2 → ℝ := ![1, 2]
    let Ω_next : ℝ := emScaleUpdate τ samples 1
    literalAlg1Delta τ Ω_next samples 1 ≠ emDelta τ Ω_next samples 1 := by
  intro τ samples Ω_next hEq
  have hτ1_nn : ∀ j, 0 ≤ τ 1 j := fun j ↦ by fin_cases j <;> norm_num [τ]
  have hτ1_sum : ∑ j : Fin 2, τ 1 j = 1 / 2 := by norm_num [τ, Fin.sum_univ_two]
  have hτ0_sum : ∑ j : Fin 2, τ 0 j = 3 / 2 := by norm_num [τ, Fin.sum_univ_two]
  have hsamp_pos : ∀ j, 0 < samples j := fun j ↦ by fin_cases j <;> norm_num [samples]
  have hne : ∃ j₀ j₁ : Fin 2, 0 < τ 1 j₀ ∧ 0 < τ 1 j₁ ∧ samples j₀ ^ 2 ≠ samples j₁ ^ 2 :=
    ⟨0, 1, by norm_num [τ], by norm_num [τ], by norm_num [samples]⟩
  have hΔ_pos : 0 < emDelta τ Ω_next samples 1 :=
    emDelta_pos_of_exists_ne hτ1_nn (by linarith [hτ1_sum]) hsamp_pos hne
  have hnum_pos :
      0 < ∑ j : Fin 2, τ 1 j * (Real.log Ω_next - Real.log (samples j ^ 2)) := by
    rw [emDelta_def, hτ1_sum] at hΔ_pos
    linarith
  rw [literalAlg1Delta_def, emDelta_def, hτ0_sum, hτ1_sum] at hEq
  linarith

end EMErratum

/-! ### Erratum 3: Multi-Antenna Single-Phase Cancellation Obstruction (`line 154`) -/

section PhaseAlignmentErratum

/-- For `M ≥ 2` transmit antennas and `N ≥ 1` RIS elements, there exist nonvanishing channel
realizations `(h₂, G, h_sd)` (with every coefficient of modulus `1`) for which no single RIS
phase vector `φ : Fin N → ℝ` can simultaneously satisfy `φ_n = ∠h_sd^q - ∠g_{qn} - ∠h_{2n}`
across all `q : Fin M`, nor simultaneously phase-align `e^{i φ_n} h_{2n} g_{qn}` with `h_sd^q`
across all `q : Fin M`. -/
theorem erratum_multi_antenna_phase_alignment_obstruction {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) :
    ∃ (h₂ : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (h_sd : Fin M → ℂ),
      (∀ n, h₂ n ≠ 0) ∧ (∀ n q, G n q ≠ 0) ∧ (∀ q, h_sd q ≠ 0) ∧
      (¬ ∃ φ : Fin N → ℝ, ∀ (n : Fin N) (q : Fin M),
          φ n = Complex.arg (h_sd q) - Complex.arg (G n q) - Complex.arg (h₂ n)) ∧
      (¬ ∃ (φ : Fin N → ℝ) (c : Fin M → ℝ), (∀ q, 0 < c q) ∧
          ∀ q, Complex.exp (Complex.I * (φ ⟨0, hN⟩ : ℂ)) * h₂ ⟨0, hN⟩ * G ⟨0, hN⟩ q =
            (c q : ℂ) * h_sd q) := by
  let h₂ : Fin N → ℂ := fun _ ↦ 1
  let G : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun _ _ ↦ 1
  let h_sd : Fin M → ℂ := fun q ↦ if q.val = 0 then (1 : ℂ) else (-1 : ℂ)
  refine ⟨h₂, G, h_sd, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact one_ne_zero
  · intro _ _
    exact one_ne_zero
  · intro q
    by_cases hq : q.val = 0 <;> simp [h_sd, hq]
  · rintro ⟨φ, hφ⟩
    let q0 : Fin M := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hM⟩
    let q1 : Fin M := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hM⟩
    let n0 : Fin N := ⟨0, hN⟩
    have h0 : φ n0 = 0 := by
      simpa [h_sd, G, h₂, q0] using hφ n0 q0
    have h1 : φ n0 = Real.pi := by
      simpa [h_sd, G, h₂, q1] using hφ n0 q1
    linarith [Real.pi_pos]
  · rintro ⟨φ, c, hc, halign⟩
    let q0 : Fin M := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hM⟩
    let q1 : Fin M := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hM⟩
    have h0 : Complex.exp (Complex.I * (φ ⟨0, hN⟩ : ℂ)) = (c q0 : ℂ) := by
      simpa [h_sd, G, h₂, q0] using halign q0
    have h1 : Complex.exp (Complex.I * (φ ⟨0, hN⟩ : ℂ)) = -(c q1 : ℂ) := by
      simpa [h_sd, G, h₂, q1] using halign q1
    have heq : (c q0 : ℂ) = -(c q1 : ℂ) := h0.symm.trans h1
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.neg_re] at hre
    linarith [hc q0, hc q1]

end PhaseAlignmentErratum

end Papers.arxiv_2103_13525
