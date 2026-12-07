module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou, Jun Wang, Yuanwei Liu, Xin Sun,
Anna Li, and Bo Ai, "A Joint Design for STAR-RIS enhanced NOMA-CoMP Networks: A
Simultaneous-Signal-Enhancement-and-Cancellation-based (SSECB) Design", arXiv:2105.00404 (v3),
https://arxiv.org/abs/2105.00404. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2105_00404.SystemModel

/-!
# SINR, Ergodic Achievable Rates, and Numerical Verification for STAR-RIS NOMA-CoMP Networks

This module formalizes the signal-to-interference-plus-noise ratios (SINR), post-SIC
signal-to-noise ratio (SNR), ergodic achievable rates, benchmark comparisons with residual
inter-cell interference, and numerical parameter verification (including the $L = 27$ minimal RIS
element threshold) from Section III (lines 281–314) and Section IV (lines 316–397) of Tianwei Hou,
Jun Wang, Yuanwei Liu, Xin Sun, Anna Li, and Bo Ai, *A Joint Design for STAR-RIS enhanced
NOMA-CoMP Networks: A Simultaneous-Signal-Enhancement-and-Cancellation-based (SSECB) Design*
(`STAR_RIS_CoMP_SSEC_letter.tex`, `arXiv:2105.00404v3`).

## Main declarations

- `Papers.arxiv_2105_00404.IsNomaPowerAllocation`,
  `Papers.arxiv_2105_00404.isNomaPowerAllocation_iff`: NOMA power allocation constraint
  $\gamma_e^2 + \gamma_c^2 = 1$.
- `Papers.arxiv_2105_00404.superimposedCeuChannelGain`,
  `Papers.arxiv_2105_00404.superimposedCeuChannelGain_def`,
  `Papers.arxiv_2105_00404.superimposedCeuChannelGain_nonneg`: superimposed effective channel gain
  $|h|_{1,1,e}$ at the cell-edge user (CEU).
- `Papers.arxiv_2105_00404.ceuSinr`, `Papers.arxiv_2105_00404.ceuSinr_def`,
  `Papers.arxiv_2105_00404.ccuDecodeCeuSinr`, `Papers.arxiv_2105_00404.ccuDecodeCeuSinr_def`,
  `Papers.arxiv_2105_00404.ccuDecodeCeuSinr_eq_ceuSinr`, `Papers.arxiv_2105_00404.ccuSnr`,
  `Papers.arxiv_2105_00404.ccuSnr_def`: CEU decoding SINR, cell-center user (CCU) successive
  interference cancellation (SIC) decoding SINR, and CCU post-SIC SNR under perfect inter-cell
  interference cancellation.
- `Papers.arxiv_2105_00404.ceuSinr_nonneg`, `Papers.arxiv_2105_00404.ceuSinr_pos`,
  `Papers.arxiv_2105_00404.ccuSnr_nonneg`, `Papers.arxiv_2105_00404.ccuSnr_pos`,
  `Papers.arxiv_2105_00404.ceuSinr_le_ccuDecodeCeuSinr_of_channelGain_le`,
  `Papers.arxiv_2105_00404.ceuSinr_lt_powerRatio`,
  `Papers.arxiv_2105_00404.ccuSnr_strictMono_power`,
  `Papers.arxiv_2105_00404.ccuSnr_mono_channelGain`: positivity, SIC decoding ordering when
  $|h|_{1,1,e} \le |h|_{1,1,c}$, the intra-cell NOMA SINR ceiling $\gamma_e^2 / \gamma_c^2$, and
  SNR monotonicity.
- `Papers.arxiv_2105_00404.ccuSnrWithResidualInterference`,
  `Papers.arxiv_2105_00404.ccuSnrWithResidualInterference_def`,
  `Papers.arxiv_2105_00404.ceuSinrWithResidualInterference`,
  `Papers.arxiv_2105_00404.ceuSinrWithResidualInterference_def`,
  `Papers.arxiv_2105_00404.ccuSnrWithResidualInterference_zero`,
  `Papers.arxiv_2105_00404.ceuSinrWithResidualInterference_zero`,
  `Papers.arxiv_2105_00404.ccuSnrWithResidualInterference_lt_ccuSnr`,
  `Papers.arxiv_2105_00404.ceuSinrWithResidualInterference_lt_ceuSinr`: benchmark SNR/SINR under
  non-zero residual inter-cell interference and strict dominance of the interference-free SSECB
  regime.
- `Papers.arxiv_2105_00404.instantaneousRate`, `Papers.arxiv_2105_00404.instantaneousRate_def`,
  `Papers.arxiv_2105_00404.instantaneousRate_zero`,
  `Papers.arxiv_2105_00404.instantaneousRate_nonneg`,
  `Papers.arxiv_2105_00404.instantaneousRate_pos`,
  `Papers.arxiv_2105_00404.instantaneousRate_mono`,
  `Papers.arxiv_2105_00404.instantaneousRate_strictMono`,
  `Papers.arxiv_2105_00404.ergodicCcuRate`, `Papers.arxiv_2105_00404.ergodicCcuRate_def`,
  `Papers.arxiv_2105_00404.ergodicCeuRate`, `Papers.arxiv_2105_00404.ergodicCeuRate_def`,
  `Papers.arxiv_2105_00404.ergodicCcuRate_nonneg`,
  `Papers.arxiv_2105_00404.ergodicCeuRate_nonneg`,
  `Papers.arxiv_2105_00404.ergodicCcuRate_mono`, `Papers.arxiv_2105_00404.ergodicCcuRate_const`,
  `Papers.arxiv_2105_00404.ergodicCeuRate_const`: Shannon instantaneous rate
  $\log_2(1 + \mathrm{SNR})$ and ergodic achievable rates for the CCU and CEU.
- `Papers.arxiv_2105_00404.SimulationParameters`, `Papers.arxiv_2105_00404.table2Parameters`,
  `Papers.arxiv_2105_00404.table2Parameters_powerAlloc_sum`,
  `Papers.arxiv_2105_00404.table2CcuRatioSqrt`, `Papers.arxiv_2105_00404.table2CcuRatioSqrt_def`,
  `Papers.arxiv_2105_00404.table2CeuRatioSqrt`, `Papers.arxiv_2105_00404.table2CeuRatioSqrt_def`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold_def`,
  `Papers.arxiv_2105_00404.table2CeuRatioSqrt_lt_26`,
  `Papers.arxiv_2105_00404.table2CcuRatioSqrt_gt_26`,
  `Papers.arxiv_2105_00404.table2CcuRatioSqrt_lt_27`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold_eq_ccu`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold_gt_26`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold_lt_27`,
  `Papers.arxiv_2105_00404.table2_feasible_numElements_iff`: Table II simulation parameters and
  complete verification that the minimal feasible number of RIS elements for the Table II parameter
  setting is $L = 27$.

## Source correspondence

Source file: `STAR_RIS_CoMP_SSEC_letter.tex` (`arXiv:2105.00404v3`,
Sections III–IV, lines 281–397):

- Eq. (23) and inline CEU channel gain (`STAR_RIS_CoMP_SSEC_letter.tex:282–286`):
  `Papers.arxiv_2105_00404.IsNomaPowerAllocation`,
  `Papers.arxiv_2105_00404.isNomaPowerAllocation_iff`,
  `Papers.arxiv_2105_00404.superimposedCeuChannelGain`,
  `Papers.arxiv_2105_00404.superimposedCeuChannelGain_def`,
  `Papers.arxiv_2105_00404.superimposedCeuChannelGain_nonneg`,
  `Papers.arxiv_2105_00404.ceuSinr`, `Papers.arxiv_2105_00404.ceuSinr_def`,
  `Papers.arxiv_2105_00404.ceuSinr_nonneg`, `Papers.arxiv_2105_00404.ceuSinr_pos`,
  `Papers.arxiv_2105_00404.ceuSinr_lt_powerRatio`.
- Eqs. (24)–(25) (`STAR_RIS_CoMP_SSEC_letter.tex:287–295`; source writes
  $\alpha_e^2, \alpha_c^2$ in Eqs. (24)–(25) for the NOMA power allocation factors denoted
  $\gamma_e^2, \gamma_c^2$ in Eq. (23) and Section IV):
  `Papers.arxiv_2105_00404.ccuDecodeCeuSinr`,
  `Papers.arxiv_2105_00404.ccuDecodeCeuSinr_def`,
  `Papers.arxiv_2105_00404.ccuDecodeCeuSinr_eq_ceuSinr`, `Papers.arxiv_2105_00404.ccuSnr`,
  `Papers.arxiv_2105_00404.ccuSnr_def`, `Papers.arxiv_2105_00404.ccuSnr_nonneg`,
  `Papers.arxiv_2105_00404.ccuSnr_pos`,
  `Papers.arxiv_2105_00404.ceuSinr_le_ccuDecodeCeuSinr_of_channelGain_le`,
  `Papers.arxiv_2105_00404.ccuSnr_strictMono_power`,
  `Papers.arxiv_2105_00404.ccuSnr_mono_channelGain`.
- Eqs. (27)–(28) (`STAR_RIS_CoMP_SSEC_letter.tex:305–314`):
  `Papers.arxiv_2105_00404.instantaneousRate`, `Papers.arxiv_2105_00404.instantaneousRate_def`,
  `Papers.arxiv_2105_00404.instantaneousRate_zero`,
  `Papers.arxiv_2105_00404.instantaneousRate_nonneg`,
  `Papers.arxiv_2105_00404.instantaneousRate_pos`,
  `Papers.arxiv_2105_00404.instantaneousRate_mono`,
  `Papers.arxiv_2105_00404.instantaneousRate_strictMono`,
  `Papers.arxiv_2105_00404.ergodicCcuRate`, `Papers.arxiv_2105_00404.ergodicCcuRate_def`,
  `Papers.arxiv_2105_00404.ergodicCeuRate`, `Papers.arxiv_2105_00404.ergodicCeuRate_def`,
  `Papers.arxiv_2105_00404.ergodicCcuRate_nonneg`,
  `Papers.arxiv_2105_00404.ergodicCeuRate_nonneg`,
  `Papers.arxiv_2105_00404.ergodicCcuRate_mono`, `Papers.arxiv_2105_00404.ergodicCcuRate_const`,
  `Papers.arxiv_2105_00404.ergodicCeuRate_const`.
- Section IV, Table II (`STAR_RIS_CoMP_SSEC_letter.tex:316–356`) and Subsections IV-1 to IV-3
  (Figs. 2–4, `STAR_RIS_CoMP_SSEC_letter.tex:358–397`):
  `Papers.arxiv_2105_00404.SimulationParameters`, `Papers.arxiv_2105_00404.table2Parameters`,
  `Papers.arxiv_2105_00404.table2Parameters_powerAlloc_sum`,
  `Papers.arxiv_2105_00404.table2CcuRatioSqrt`, `Papers.arxiv_2105_00404.table2CcuRatioSqrt_def`,
  `Papers.arxiv_2105_00404.table2CeuRatioSqrt`, `Papers.arxiv_2105_00404.table2CeuRatioSqrt_def`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold_def`,
  `Papers.arxiv_2105_00404.table2CeuRatioSqrt_lt_26`,
  `Papers.arxiv_2105_00404.table2CcuRatioSqrt_gt_26`,
  `Papers.arxiv_2105_00404.table2CcuRatioSqrt_lt_27`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold_eq_ccu`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold_gt_26`,
  `Papers.arxiv_2105_00404.table2FeasibilityThreshold_lt_27`,
  `Papers.arxiv_2105_00404.table2_feasible_numElements_iff`,
  `Papers.arxiv_2105_00404.ccuSnrWithResidualInterference`,
  `Papers.arxiv_2105_00404.ceuSinrWithResidualInterference`,
  `Papers.arxiv_2105_00404.ccuSnrWithResidualInterference_lt_ccuSnr`,
  `Papers.arxiv_2105_00404.ceuSinrWithResidualInterference_lt_ceuSinr`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_00404

/-! ### NOMA power allocation, superimposed CEU channel gain, SINR, and post-SIC SNR -/

/-- NOMA power allocation condition `γe ^ 2 + γc ^ 2 = 1` for cell-edge amplitude factor `γe` and
cell-center amplitude factor `γc`. -/
@[nolint defsWithUnderscore]
def IsNomaPowerAllocation (γe γc : ℝ) : Prop :=
  γe ^ 2 + γc ^ 2 = 1

/-- Definitional iff characterization of `IsNomaPowerAllocation`. -/
@[simp, grind =]
theorem isNomaPowerAllocation_iff (γe γc : ℝ) :
    IsNomaPowerAllocation γe γc ↔ γe ^ 2 + γc ^ 2 = 1 := by
  rfl

/-- Superimposed effective channel gain at the cell-edge user combining the RIS-reflected signal
and the direct BS-CEU signal. -/
@[nolint defsWithUnderscore]
noncomputable def superimposedCeuChannelGain {L : ℕ} (εReflE : ℝ) (h1 re : Fin L → ℂ)
    (β : Fin L → ℝ) (εDirectE : ℝ) (we : ℂ) : ℝ :=
  ‖(Real.sqrt εReflE : ℂ) * (∑ l : Fin L, h1 l * re l * (β l : ℂ)) +
    (Real.sqrt εDirectE : ℂ) * we‖

/-- Definitional unfolding of `superimposedCeuChannelGain`. -/
theorem superimposedCeuChannelGain_def {L : ℕ} (εReflE : ℝ) (h1 re : Fin L → ℂ)
    (β : Fin L → ℝ) (εDirectE : ℝ) (we : ℂ) :
    superimposedCeuChannelGain εReflE h1 re β εDirectE we =
      ‖(Real.sqrt εReflE : ℂ) * (∑ l : Fin L, h1 l * re l * (β l : ℂ)) +
        (Real.sqrt εDirectE : ℂ) * we‖ := by
  rfl

/-- The superimposed CEU effective channel gain is always nonnegative. -/
theorem superimposedCeuChannelGain_nonneg {L : ℕ} (εReflE : ℝ) (h1 re : Fin L → ℂ)
    (β : Fin L → ℝ) (εDirectE : ℝ) (we : ℂ) :
    0 ≤ superimposedCeuChannelGain εReflE h1 re β εDirectE we :=
  norm_nonneg _

/-- Signal-to-interference-plus-noise ratio `hGain ^ 2 * p * γe ^ 2 / (hGain ^ 2 * p * γc ^ 2 +
ρ ^ 2)` at the cell-edge user after inter-cell interference cancellation. -/
noncomputable def ceuSinr (hGain p γe γc ρ : ℝ) : ℝ :=
  hGain ^ 2 * p * γe ^ 2 / (hGain ^ 2 * p * γc ^ 2 + ρ ^ 2)

/-- Definitional unfolding of `ceuSinr`. -/
theorem ceuSinr_def (hGain p γe γc ρ : ℝ) :
    ceuSinr hGain p γe γc ρ = hGain ^ 2 * p * γe ^ 2 / (hGain ^ 2 * p * γc ^ 2 + ρ ^ 2) := by
  rfl

/-- Signal-to-interference-plus-noise ratio at the cell-center user when decoding the cell-edge
user's message during successive interference cancellation. -/
noncomputable def ccuDecodeCeuSinr (hGainC p γe γc ρ : ℝ) : ℝ :=
  hGainC ^ 2 * p * γe ^ 2 / (hGainC ^ 2 * p * γc ^ 2 + ρ ^ 2)

/-- Definitional unfolding of `ccuDecodeCeuSinr`. -/
theorem ccuDecodeCeuSinr_def (hGainC p γe γc ρ : ℝ) :
    ccuDecodeCeuSinr hGainC p γe γc ρ =
      hGainC ^ 2 * p * γe ^ 2 / (hGainC ^ 2 * p * γc ^ 2 + ρ ^ 2) := by
  rfl

/-- `ccuDecodeCeuSinr` has the same functional form as `ceuSinr` evaluated at the CCU effective
channel gain `hGainC`. -/
@[simp, grind =]
theorem ccuDecodeCeuSinr_eq_ceuSinr (hGainC p γe γc ρ : ℝ) :
    ccuDecodeCeuSinr hGainC p γe γc ρ = ceuSinr hGainC p γe γc ρ := by
  rfl

/-- Post-SIC signal-to-noise ratio `hGainC ^ 2 * p * γc ^ 2 / ρ ^ 2` at the cell-center user after
inter-cell interference cancellation and removal of the cell-edge message. -/
noncomputable def ccuSnr (hGainC p γc ρ : ℝ) : ℝ :=
  hGainC ^ 2 * p * γc ^ 2 / ρ ^ 2

/-- Definitional unfolding of `ccuSnr`. -/
theorem ccuSnr_def (hGainC p γc ρ : ℝ) :
    ccuSnr hGainC p γc ρ = hGainC ^ 2 * p * γc ^ 2 / ρ ^ 2 := by
  rfl

/-- The CEU SINR is nonnegative for nonnegative transmit power `p`. -/
theorem ceuSinr_nonneg {p : ℝ} (hp : 0 ≤ p) (hGain γe γc ρ : ℝ) :
    0 ≤ ceuSinr hGain p γe γc ρ := by
  rw [ceuSinr_def]
  positivity

/-- The CEU SINR is strictly positive when the channel gain, transmit power, power allocation
factor `γe`, and noise level `ρ` are non-zero (`0 < p`). -/
theorem ceuSinr_pos {hGain p γe ρ : ℝ} (hh : hGain ≠ 0) (hp : 0 < p) (hγe : γe ≠ 0)
    (hρ : ρ ≠ 0) (γc : ℝ) : 0 < ceuSinr hGain p γe γc ρ := by
  rw [ceuSinr_def]
  positivity

/-- The CCU post-SIC SNR is nonnegative for nonnegative transmit power `p`. -/
theorem ccuSnr_nonneg {p : ℝ} (hp : 0 ≤ p) (hGainC γc ρ : ℝ) :
    0 ≤ ccuSnr hGainC p γc ρ := by
  rw [ccuSnr_def]
  positivity

/-- The CCU post-SIC SNR is strictly positive when the channel gain, transmit power, power
allocation factor `γc`, and noise level `ρ` are non-zero (`0 < p`). -/
theorem ccuSnr_pos {hGainC p γc ρ : ℝ} (hh : hGainC ≠ 0) (hp : 0 < p) (hγc : γc ≠ 0)
    (hρ : ρ ≠ 0) : 0 < ccuSnr hGainC p γc ρ := by
  rw [ccuSnr_def]
  positivity

/-- When the CCU effective channel gain `hGainC` is at least the CEU effective channel gain
`hGainE ≥ 0`, the CCU SIC decoding SINR for the CEU message is at least the CEU's own SINR. -/
theorem ceuSinr_le_ccuDecodeCeuSinr_of_channelGain_le {hGainE hGainC p : ℝ} (hE0 : 0 ≤ hGainE)
    (hEC : hGainE ≤ hGainC) (hp : 0 ≤ p) (γe γc ρ : ℝ) :
    ceuSinr hGainE p γe γc ρ ≤ ccuDecodeCeuSinr hGainC p γe γc ρ := by
  have hsq : hGainE ^ 2 ≤ hGainC ^ 2 := pow_le_pow_left₀ hE0 hEC 2
  have hdenE_nonneg : 0 ≤ hGainE ^ 2 * p * γc ^ 2 + ρ ^ 2 := by positivity
  rcases hdenE_nonneg.eq_or_lt with hden0 | hdenPos
  · rw [ceuSinr_def, ← hden0, div_zero, ccuDecodeCeuSinr_eq_ceuSinr]
    exact ceuSinr_nonneg hp hGainC γe γc ρ
  · have hdenC_pos : 0 < hGainC ^ 2 * p * γc ^ 2 + ρ ^ 2 := by
      refine lt_of_lt_of_le hdenPos ?_
      gcongr
    rw [ceuSinr_def, ccuDecodeCeuSinr_def, div_le_div_iff₀ hdenPos hdenC_pos]
    have hdiff : 0 ≤ (hGainC ^ 2 - hGainE ^ 2) * p * γe ^ 2 * ρ ^ 2 := by
      have : 0 ≤ hGainC ^ 2 - hGainE ^ 2 := sub_nonneg.mpr hsq
      positivity
    linarith

/-- For any nonnegative transmit power `p` and non-zero `γe, γc, ρ`, the CEU SINR is strictly
bounded above by the intra-cell NOMA power allocation ratio `γe ^ 2 / γc ^ 2`. -/
theorem ceuSinr_lt_powerRatio {hGain p γe γc ρ : ℝ} (hp : 0 ≤ p) (hγe : γe ≠ 0) (hγc : γc ≠ 0)
    (hρ : ρ ≠ 0) : ceuSinr hGain p γe γc ρ < γe ^ 2 / γc ^ 2 := by
  have hden : 0 < hGain ^ 2 * p * γc ^ 2 + ρ ^ 2 := by positivity
  have hγc2 : 0 < γc ^ 2 := by positivity
  rw [ceuSinr_def, div_lt_div_iff₀ hden hγc2]
  have hpos : 0 < γe ^ 2 * ρ ^ 2 := by positivity
  linarith

/-- The CCU post-SIC SNR is strictly monotone in the transmit power `p` whenever `hGainC`, `γc`,
and `ρ` are non-zero. -/
theorem ccuSnr_strictMono_power {hGainC γc ρ p₁ p₂ : ℝ} (hh : hGainC ≠ 0) (hγc : γc ≠ 0)
    (hρ : ρ ≠ 0) (hp : p₁ < p₂) : ccuSnr hGainC p₁ γc ρ < ccuSnr hGainC p₂ γc ρ := by
  rw [ccuSnr_def, ccuSnr_def]
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hGainPos : 0 < hGainC ^ 2 := by positivity
  have hγc2 : 0 < γc ^ 2 := by positivity
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp hGainPos) hγc2) hρ2

/-- The CCU post-SIC SNR is monotone in the effective channel gain `hGainC ≥ 0` for nonnegative
transmit power `p`. -/
theorem ccuSnr_mono_channelGain {h₁ h₂ p : ℝ} (h₀ : 0 ≤ h₁) (hh : h₁ ≤ h₂) (hp : 0 ≤ p)
    (γc ρ : ℝ) : ccuSnr h₁ p γc ρ ≤ ccuSnr h₂ p γc ρ := by
  rw [ccuSnr_def, ccuSnr_def]
  gcongr

/-! ### Comparison with residual inter-cell interference benchmarks -/

/-- Post-SIC SINR at the cell-center user in the presence of residual inter-cell interference
amplitude `IRes` (modeling SEB, without-RIS, or under-provisioned RIS benchmarks). -/
noncomputable def ccuSnrWithResidualInterference (hGainC p γc IRes ρ : ℝ) : ℝ :=
  hGainC ^ 2 * p * γc ^ 2 / (IRes ^ 2 * p + ρ ^ 2)

/-- Definitional unfolding of `ccuSnrWithResidualInterference`. -/
theorem ccuSnrWithResidualInterference_def (hGainC p γc IRes ρ : ℝ) :
    ccuSnrWithResidualInterference hGainC p γc IRes ρ =
      hGainC ^ 2 * p * γc ^ 2 / (IRes ^ 2 * p + ρ ^ 2) := by
  rfl

/-- SINR at the cell-edge user in the presence of residual inter-cell interference amplitude
`IRes`. -/
noncomputable def ceuSinrWithResidualInterference (hGainE p γe γc IRes ρ : ℝ) : ℝ :=
  hGainE ^ 2 * p * γe ^ 2 / (hGainE ^ 2 * p * γc ^ 2 + IRes ^ 2 * p + ρ ^ 2)

/-- Definitional unfolding of `ceuSinrWithResidualInterference`. -/
theorem ceuSinrWithResidualInterference_def (hGainE p γe γc IRes ρ : ℝ) :
    ceuSinrWithResidualInterference hGainE p γe γc IRes ρ =
      hGainE ^ 2 * p * γe ^ 2 / (hGainE ^ 2 * p * γc ^ 2 + IRes ^ 2 * p + ρ ^ 2) := by
  rfl

/-- When residual inter-cell interference vanishes (`IRes = 0`), `ccuSnrWithResidualInterference`
reduces to the interference-free `ccuSnr`. -/
@[simp, grind =]
theorem ccuSnrWithResidualInterference_zero (hGainC p γc ρ : ℝ) :
    ccuSnrWithResidualInterference hGainC p γc 0 ρ = ccuSnr hGainC p γc ρ := by
  simp [ccuSnrWithResidualInterference_def, ccuSnr_def]

/-- When residual inter-cell interference vanishes (`IRes = 0`), `ceuSinrWithResidualInterference`
reduces to the interference-free `ceuSinr`. -/
@[simp, grind =]
theorem ceuSinrWithResidualInterference_zero (hGainE p γe γc ρ : ℝ) :
    ceuSinrWithResidualInterference hGainE p γe γc 0 ρ = ceuSinr hGainE p γe γc ρ := by
  simp [ceuSinrWithResidualInterference_def, ceuSinr_def]

/-- Non-zero residual inter-cell interference strictly degrades the CCU post-SIC SNR compared to
perfect SSECB interference cancellation. -/
theorem ccuSnrWithResidualInterference_lt_ccuSnr {hGainC p γc IRes ρ : ℝ} (hh : hGainC ≠ 0)
    (hp : 0 < p) (hγc : γc ≠ 0) (hI : IRes ≠ 0) (hρ : ρ ≠ 0) :
    ccuSnrWithResidualInterference hGainC p γc IRes ρ < ccuSnr hGainC p γc ρ := by
  rw [ccuSnrWithResidualInterference_def, ccuSnr_def]
  have hnum : 0 < hGainC ^ 2 * p * γc ^ 2 := by positivity
  have hden : 0 < ρ ^ 2 := by positivity
  have hIpos : 0 < IRes ^ 2 * p := by positivity
  exact div_lt_div_of_pos_left hnum hden (by linarith)

/-- Non-zero residual inter-cell interference strictly degrades the CEU SINR compared to perfect
SSECB interference cancellation. -/
theorem ceuSinrWithResidualInterference_lt_ceuSinr {hGainE p γe γc IRes ρ : ℝ} (hh : hGainE ≠ 0)
    (hp : 0 < p) (hγe : γe ≠ 0) (hI : IRes ≠ 0) (hρ : ρ ≠ 0) :
    ceuSinrWithResidualInterference hGainE p γe γc IRes ρ < ceuSinr hGainE p γe γc ρ := by
  rw [ceuSinrWithResidualInterference_def, ceuSinr_def]
  have hnum : 0 < hGainE ^ 2 * p * γe ^ 2 := by positivity
  have hden : 0 < hGainE ^ 2 * p * γc ^ 2 + ρ ^ 2 := by positivity
  have hIpos : 0 < IRes ^ 2 * p := by positivity
  exact div_lt_div_of_pos_left hnum hden (by linarith)

/-! ### Instantaneous and ergodic achievable rates -/

/-- Instantaneous achievable spectral efficiency `log₂ (1 + snr)` in bits/s/Hz. -/
noncomputable def instantaneousRate (snr : ℝ) : ℝ :=
  Real.logb 2 (1 + snr)

/-- Definitional unfolding of `instantaneousRate`. -/
theorem instantaneousRate_def (snr : ℝ) : instantaneousRate snr = Real.logb 2 (1 + snr) := by
  rfl

/-- At zero SNR, the instantaneous achievable rate is zero. -/
@[simp, grind =]
theorem instantaneousRate_zero : instantaneousRate 0 = 0 := by
  simp [instantaneousRate_def]

/-- For nonnegative SNR, the instantaneous achievable rate is nonnegative. -/
theorem instantaneousRate_nonneg {snr : ℝ} (h : 0 ≤ snr) : 0 ≤ instantaneousRate snr := by
  rw [instantaneousRate_def]
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- For strictly positive SNR, the instantaneous achievable rate is strictly positive. -/
theorem instantaneousRate_pos {snr : ℝ} (h : 0 < snr) : 0 < instantaneousRate snr := by
  rw [instantaneousRate_def]
  exact Real.logb_pos one_lt_two (by linarith)

/-- The instantaneous achievable rate is monotone on `[0, ∞)`. -/
theorem instantaneousRate_mono {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    instantaneousRate s₁ ≤ instantaneousRate s₂ := by
  rw [instantaneousRate_def, instantaneousRate_def, Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg one_le_two)

/-- The instantaneous achievable rate is strictly monotone on `[0, ∞)`. -/
theorem instantaneousRate_strictMono {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h : s₁ < s₂) :
    instantaneousRate s₁ < instantaneousRate s₂ := by
  rw [instantaneousRate_def, instantaneousRate_def, Real.logb, Real.logb]
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (by linarith) (by linarith)) (Real.log_pos one_lt_two)

/-- Ergodic achievable rate of the cell-center user `𝔼[log₂(1 + snrC)]` with respect to fading
measure `μ`. -/
noncomputable def ergodicCcuRate {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (snrC : Ω → ℝ) : ℝ :=
  ∫ ω, instantaneousRate (snrC ω) ∂μ

/-- Definitional unfolding of `ergodicCcuRate`. -/
theorem ergodicCcuRate_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (snrC : Ω → ℝ) : ergodicCcuRate μ snrC = ∫ ω, instantaneousRate (snrC ω) ∂μ := by
  rfl

/-- Ergodic achievable rate of the cell-edge user `𝔼[log₂(1 + sinrE)]` with respect to fading
measure `μ`. -/
noncomputable def ergodicCeuRate {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (sinrE : Ω → ℝ) : ℝ :=
  ∫ ω, instantaneousRate (sinrE ω) ∂μ

/-- Definitional unfolding of `ergodicCeuRate`. -/
theorem ergodicCeuRate_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (sinrE : Ω → ℝ) : ergodicCeuRate μ sinrE = ∫ ω, instantaneousRate (sinrE ω) ∂μ := by
  rfl

/-- The ergodic CCU rate is nonnegative whenever the SNR process is pointwise nonnegative. -/
theorem ergodicCcuRate_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {snrC : Ω → ℝ} (h : ∀ ω, 0 ≤ snrC ω) : 0 ≤ ergodicCcuRate μ snrC := by
  rw [ergodicCcuRate_def]
  exact MeasureTheory.integral_nonneg fun ω ↦ instantaneousRate_nonneg (h ω)

/-- The ergodic CEU rate is nonnegative whenever the SINR process is pointwise nonnegative. -/
theorem ergodicCeuRate_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {sinrE : Ω → ℝ} (h : ∀ ω, 0 ≤ sinrE ω) : 0 ≤ ergodicCeuRate μ sinrE := by
  rw [ergodicCeuRate_def]
  exact MeasureTheory.integral_nonneg fun ω ↦ instantaneousRate_nonneg (h ω)

/-- Pointwise dominance of integrable nonnegative SNR processes implies dominance of ergodic CCU
rates. -/
theorem ergodicCcuRate_mono {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {s₁ s₂ : Ω → ℝ} (h0 : ∀ ω, 0 ≤ s₁ ω) (hle : ∀ ω, s₁ ω ≤ s₂ ω)
    (hInt₁ : MeasureTheory.Integrable (fun ω ↦ instantaneousRate (s₁ ω)) μ)
    (hInt₂ : MeasureTheory.Integrable (fun ω ↦ instantaneousRate (s₂ ω)) μ) :
    ergodicCcuRate μ s₁ ≤ ergodicCcuRate μ s₂ := by
  rw [ergodicCcuRate_def, ergodicCcuRate_def]
  exact MeasureTheory.integral_mono hInt₁ hInt₂ fun ω ↦ instantaneousRate_mono (h0 ω) (hle ω)

/-- Over a probability measure, the ergodic CCU rate of a deterministic constant SNR `c` equals
`instantaneousRate c`. -/
@[simp]
theorem ergodicCcuRate_const {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (c : ℝ) :
    ergodicCcuRate μ (fun _ ↦ c) = instantaneousRate c := by
  simp [ergodicCcuRate_def]

/-- Over a probability measure, the ergodic CEU rate of a deterministic constant SINR `c` equals
`instantaneousRate c`. -/
@[simp]
theorem ergodicCeuRate_const {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (c : ℝ) :
    ergodicCeuRate μ (fun _ ↦ c) = instantaneousRate c := by
  simp [ergodicCeuRate_def]

/-! ### Section IV simulation parameters (Table II) and minimal RIS element count `L = 27` -/

/-- Network simulation parameter record corresponding to Table II and Section IV. -/
structure SimulationParameters where
  /-- Distance (in meters) of BS1-CCU1 and BS2-CCU2 links. -/
  dBsCcu : ℝ
  /-- Distance (in meters) of BS1-CEU1 and BS2-CEU2 links. -/
  dBsCeu : ℝ
  /-- Distance (in meters) of BS1-RIS1 and BS2-RIS2 links. -/
  dBsRis : ℝ
  /-- Distance (in meters) of RIS1-CEU1 and RIS2-CEU2 links. -/
  dRisCeu : ℝ
  /-- Distance (in meters) of RIS1-CCU1 and RIS2-CCU2 links. -/
  dRisCcu : ℝ
  /-- Distance (in meters) of inter-cell BS1-CCU2 and BS2-CCU1 links. -/
  dIntCcu : ℝ
  /-- Distance (in meters) of inter-cell BS1-CEU2 and BS2-CEU1 links. -/
  dIntCeu : ℝ
  /-- Path-loss exponent `α₁` of direct BS-user links. -/
  α1 : ℝ
  /-- Path-loss exponent `α₂` of BS-RIS links. -/
  α2 : ℝ
  /-- Path-loss exponent `α_{3,e}` of RIS-CEU links. -/
  α3e : ℝ
  /-- Path-loss exponent `α_{3,c}` of RIS-CCU links. -/
  α3c : ℝ
  /-- Path-loss exponent `α₄` of inter-cell interference links. -/
  α4 : ℝ
  /-- Rician fading factor `K₁` for reflected RIS links. -/
  K1 : ℝ
  /-- Rician fading factor `K₂` for transmitted RIS links. -/
  K2 : ℝ
  /-- Transmission bandwidth `B` (in Hz). -/
  bandwidth : ℝ
  /-- Power allocation factor `γ_e^2` for the cell-edge user. -/
  powerAllocE : ℝ
  /-- Power allocation factor `γ_c^2` for the cell-center user. -/
  powerAllocC : ℝ

/-- Concrete simulation parameters specified in Table II and Section IV (`B = 1` MHz,
`γ_e^2 = 0.6`, `γ_c^2 = 0.4`). -/
@[expose]
noncomputable def table2Parameters : SimulationParameters where
  dBsCcu := 30
  dBsCeu := 60
  dBsRis := 70
  dRisCeu := 15
  dRisCcu := 50
  dIntCcu := 120
  dIntCeu := 90
  α1 := 3
  α2 := 3
  α3e := 12 / 5
  α3c := 27 / 10
  α4 := 7 / 2
  K1 := 2
  K2 := 3
  bandwidth := 10 ^ 6
  powerAllocE := 3 / 5
  powerAllocC := 2 / 5

/-- The NOMA power allocation factors `0.6` and `0.4` in `table2Parameters` sum to `1`. -/
@[simp, grind =]
theorem table2Parameters_powerAlloc_sum :
    table2Parameters.powerAllocE + table2Parameters.powerAllocC = 1 := by
  norm_num [table2Parameters]

/-- CCU interference-cancellation path-loss ratio square root `√(ε_{2,1,c} / ε_{2,T,c})` evaluated
at the Table II simulation parameters. -/
noncomputable def table2CcuRatioSqrt : ℝ :=
  pathLossRatioSqrt
    (directPathLoss table2Parameters.dIntCcu table2Parameters.α4)
    (cascadedPathLoss table2Parameters.dBsRis table2Parameters.α2
      table2Parameters.dRisCcu table2Parameters.α3c)

/-- Definitional unfolding of `table2CcuRatioSqrt`. -/
theorem table2CcuRatioSqrt_def :
    table2CcuRatioSqrt =
      pathLossRatioSqrt
        (directPathLoss table2Parameters.dIntCcu table2Parameters.α4)
        (cascadedPathLoss table2Parameters.dBsRis table2Parameters.α2
          table2Parameters.dRisCcu table2Parameters.α3c) := by
  rfl

/-- CEU interference-cancellation path-loss ratio square root `√(ε_{2,1,e} / ε_{2,T,e})` evaluated
at the Table II simulation parameters. -/
noncomputable def table2CeuRatioSqrt : ℝ :=
  pathLossRatioSqrt
    (directPathLoss table2Parameters.dIntCeu table2Parameters.α4)
    (cascadedPathLoss table2Parameters.dBsRis table2Parameters.α2
      table2Parameters.dRisCeu table2Parameters.α3e)

/-- Definitional unfolding of `table2CeuRatioSqrt`. -/
theorem table2CeuRatioSqrt_def :
    table2CeuRatioSqrt =
      pathLossRatioSqrt
        (directPathLoss table2Parameters.dIntCeu table2Parameters.α4)
        (cascadedPathLoss table2Parameters.dBsRis table2Parameters.α2
          table2Parameters.dRisCeu table2Parameters.α3e) := by
  rfl

/-- Minimal RIS element feasibility threshold
`max(√(ε_{2,1,c}/ε_{2,T,c}), √(ε_{2,1,e}/ε_{2,T,e}))` for the Table II simulation parameters. -/
noncomputable def table2FeasibilityThreshold : ℝ :=
  max table2CcuRatioSqrt table2CeuRatioSqrt

/-- Definitional unfolding of `table2FeasibilityThreshold`. -/
theorem table2FeasibilityThreshold_def :
    table2FeasibilityThreshold = max table2CcuRatioSqrt table2CeuRatioSqrt := by
  rfl

private theorem rpow_ten_nat {x a : ℝ} (hx : 0 ≤ x) :
    (x ^ a) ^ (10 : ℕ) = x ^ (a * 10) := by
  rw [← Real.rpow_natCast (x ^ a) 10, ← Real.rpow_mul hx]
  norm_num

/-- For the Table II simulation parameters, the CEU path-loss ratio square root is strictly less
than `26` (numerically `≈ 5.742`). -/
theorem table2CeuRatioSqrt_lt_26 : table2CeuRatioSqrt < 26 := by
  rw [table2CeuRatioSqrt, pathLossRatioSqrt_def, directPathLoss_def, cascadedPathLoss_def,
    table2Parameters]
  dsimp only
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26)]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hpow :
      ((90 : ℝ) ^ (-(7 / 2 : ℝ)) / ((70 : ℝ) ^ (-(3 : ℝ)) * (15 : ℝ) ^ (-(12 / 5 : ℝ)))) ^
        (10 : ℕ) < ((26 : ℝ) ^ 2) ^ (10 : ℕ) := by
    rw [div_pow, mul_pow,
      rpow_ten_nat (by norm_num : (0 : ℝ) ≤ 90),
      rpow_ten_nat (by norm_num : (0 : ℝ) ≤ 70),
      rpow_ten_nat (by norm_num : (0 : ℝ) ≤ 15)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow

/-- For the Table II simulation parameters, the CCU path-loss ratio square root is strictly greater
than `26` (numerically `≈ 26.466`). -/
theorem table2CcuRatioSqrt_gt_26 : 26 < table2CcuRatioSqrt := by
  rw [table2CcuRatioSqrt, pathLossRatioSqrt_def, directPathLoss_def, cascadedPathLoss_def,
    table2Parameters]
  dsimp only
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26)]
  refine Real.sqrt_lt_sqrt (by norm_num) ?_
  have hpow :
      ((26 : ℝ) ^ 2) ^ (10 : ℕ) <
        ((120 : ℝ) ^ (-(7 / 2 : ℝ)) / ((70 : ℝ) ^ (-(3 : ℝ)) * (50 : ℝ) ^ (-(27 / 10 : ℝ)))) ^
          (10 : ℕ) := by
    rw [div_pow, mul_pow,
      rpow_ten_nat (by norm_num : (0 : ℝ) ≤ 120),
      rpow_ten_nat (by norm_num : (0 : ℝ) ≤ 70),
      rpow_ten_nat (by norm_num : (0 : ℝ) ≤ 50)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow

/-- For the Table II simulation parameters, the CCU path-loss ratio square root is strictly less
than `27` (numerically `≈ 26.466`). -/
theorem table2CcuRatioSqrt_lt_27 : table2CcuRatioSqrt < 27 := by
  rw [table2CcuRatioSqrt, pathLossRatioSqrt_def, directPathLoss_def, cascadedPathLoss_def,
    table2Parameters]
  dsimp only
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 27)]
  have hpow :
      ((120 : ℝ) ^ (-(7 / 2 : ℝ)) / ((70 : ℝ) ^ (-(3 : ℝ)) * (50 : ℝ) ^ (-(27 / 10 : ℝ)))) ^
        (10 : ℕ) < ((27 : ℝ) ^ 2) ^ (10 : ℕ) := by
    rw [div_pow, mul_pow,
      rpow_ten_nat (by norm_num : (0 : ℝ) ≤ 120),
      rpow_ten_nat (by norm_num : (0 : ℝ) ≤ 70),
      rpow_ten_nat (by norm_num : (0 : ℝ) ≤ 50)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow

/-- For the Table II simulation parameters, the feasibility threshold is governed by the CCU
constraint (`table2FeasibilityThreshold = table2CcuRatioSqrt`). -/
theorem table2FeasibilityThreshold_eq_ccu :
    table2FeasibilityThreshold = table2CcuRatioSqrt :=
  max_eq_left (table2CeuRatioSqrt_lt_26.trans table2CcuRatioSqrt_gt_26).le

/-- The Table II feasibility threshold is strictly greater than `26`. -/
theorem table2FeasibilityThreshold_gt_26 : 26 < table2FeasibilityThreshold := by
  rw [table2FeasibilityThreshold_eq_ccu]
  exact table2CcuRatioSqrt_gt_26

/-- The Table II feasibility threshold is strictly less than `27`. -/
theorem table2FeasibilityThreshold_lt_27 : table2FeasibilityThreshold < 27 := by
  rw [table2FeasibilityThreshold_eq_ccu]
  exact table2CcuRatioSqrt_lt_27

/-- A natural number `L` of RIS elements satisfies the strict feasibility condition
`table2FeasibilityThreshold < L` for the Table II parameters if and only if `27 ≤ L`, confirming
the minimal required RIS element count `L = 27` reported in Section IV.2 and Fig. 3. -/
theorem table2_feasible_numElements_iff (L : ℕ) :
    table2FeasibilityThreshold < (L : ℝ) ↔ 27 ≤ L := by
  constructor
  · intro hL
    have h26 : (26 : ℝ) < (L : ℝ) := table2FeasibilityThreshold_gt_26.trans hL
    exact_mod_cast (by exact_mod_cast h26 : 26 < L)
  · intro hL
    have h27 : (27 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact table2FeasibilityThreshold_lt_27.trans_le h27

attribute [nolint defsWithUnderscore]
  ceuSinr
  ccuDecodeCeuSinr
  ccuSnr
  ccuSnrWithResidualInterference
  ceuSinrWithResidualInterference
  instantaneousRate
  ergodicCcuRate
  ergodicCeuRate
  SimulationParameters.dBsCcu
  SimulationParameters.dBsCeu
  SimulationParameters.dBsRis
  SimulationParameters.dRisCeu
  SimulationParameters.dRisCcu
  SimulationParameters.dIntCcu
  SimulationParameters.dIntCeu
  SimulationParameters.α1
  SimulationParameters.α2
  SimulationParameters.α3e
  SimulationParameters.α3c
  SimulationParameters.α4
  SimulationParameters.K1
  SimulationParameters.K2
  SimulationParameters.bandwidth
  SimulationParameters.powerAllocE
  SimulationParameters.powerAllocC
  table2Parameters
  table2CcuRatioSqrt
  table2CeuRatioSqrt
  table2FeasibilityThreshold

end Papers.arxiv_2105_00404
