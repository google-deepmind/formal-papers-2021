module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# System Model, Cascaded Fading Distribution, and Ring Path-Loss Distribution

Formalization of Section II ("System model and preliminaries") of Kong, Kisseleff, Chatzinotas,
Ottersten, and Erol-Kantarci, *Effective Rate of RIS-aided Networks with Location and Phase
Estimation Uncertainty* (`arXiv:2112.08985v2`), covering:

1. **Physical signal and instantaneous SNR model (Eq. (1)–(2))**: general complex RIS reflection
   `u_l = w_l(θ_l) exp(j θ_l)` (`reflectionCoeff`, `cascadedChannelComplexSum`,
   `receivedSignalEnvelopeGeneral`), reducing for `w_l = 1` to `cascadedChannelSum`,
   `receivedSignalEnvelope`, `receivedSignal`, `transmitSNR`, `avgFirstHopSNR`, `cascadedGain`,
   `secondHopPathLoss`, and `instantaneousSNR`.
2. **Cascaded RIS fading distribution (Eq. (4)–(5))**: `cascadedGainCDF` `F_X`, `cascadedGainPDF`
   `f_X`, Bessel derivative `F_X' = f_X`, positivity, limits, normalization, CDF integral recovery
   on `Ioc 0 x` and `Iic x`, and global bound `f_X(x) ≤ 1 / (4 (L - 1))` for `1 < L`.
3. **Annular distance and path-loss distributions (Eq. (6)–(7))**: `ringCoverageArea`,
   `ringDistancePDF`, and `pathLossPDF` on `[R₁, R₂]` and `[R₁^δ, R₂^δ]` for `0 ≤ R₁ < R₂`
   (including `R₁ = 0`), Jacobian identity, normalization, and power moments.

## Source correspondence

* `ER_RIS_WCNC.tex` (Section II):
  - Eq. (1) and Eq. (2): `reflectionCoeff`, `complexFadingCoeff`,
    `cascadedChannelComplexSum`, `phaseError`, `cascadedChannelSum`,
    `receivedSignalEnvelopeGeneral`, `receivedSignalEnvelope`, `receivedSignal`, `instantaneousSNR`,
    `normSq_receivedSignal_div_eq_instantaneousSNR`.
  - Eq. (4) and Eq. (5): `cascadedGainCDF`,
    `cascadedGainPDF`, `hasDerivAt_cascadedGainCDF`, `integral_cascadedGainPDF`,
    `integral_Ioc_cascadedGainPDF`, `integral_Iic_cascadedGainPDF`.
  - Eq. (6) and Eq. (7) (where `R_1^δ ≤ r ≤ R_2^δ` denotes `R_1^δ ≤ y ≤ R_2^δ`):
    `ringCoverageArea`, `ringDistancePDF`, `pathLossPDF`, `pathLossPDF_rpow_mul_jacobian`,
    `integral_ringDistancePDF`, `integral_pathLossPDF`, `integral_rpow_mul_pathLossPDF`.

## Formalization Notes

None (see `README.md#formalization-notes` for Remark 2).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Papers.arxiv_2112_08985

/-! ### Section 1: Signal and Instantaneous SNR Model -/

/-- Residual phase estimation error `ε = θ - φ - ψ` at an RIS reflecting element. -/
def phaseError (θ φ ψ : ℝ) : ℝ := θ - φ - ψ

@[simp, grind =]
theorem phaseError_def (θ φ ψ : ℝ) : phaseError θ φ ψ = θ - φ - ψ := by rfl

/-- RIS reflection coefficient `u_l = w_l(θ_l) exp(j θ_l)` (`w = 1` for ideal phase shifts). -/
def reflectionCoeff (w θ : ℝ) : ℂ := (w : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

theorem reflectionCoeff_def (w θ : ℝ) :
    reflectionCoeff w θ = (w : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- Complex Rayleigh fading coefficient `amp * exp(-j * phase)` on a single RIS hop. -/
def complexFadingCoeff (amp phase : ℝ) : ℂ := (amp : ℂ) * Complex.exp (-Complex.I * (phase : ℂ))

theorem complexFadingCoeff_def (amp phase : ℝ) :
    complexFadingCoeff amp phase = (amp : ℂ) * Complex.exp (-Complex.I * (phase : ℂ)) := by rfl

/-- Complex cascaded RIS channel sum `∑_{l=1}^L h_l g_l exp(j ε_l)`. -/
def cascadedChannelSum {L : ℕ} (h g ε : Fin L → ℝ) : ℂ :=
  ∑ l : Fin L, (h l : ℂ) * (g l : ℂ) * Complex.exp (Complex.I * (ε l : ℂ))

theorem cascadedChannelSum_def {L : ℕ} (h g ε : Fin L → ℝ) :
    cascadedChannelSum h g ε =
      ∑ l : Fin L, (h l : ℂ) * (g l : ℂ) * Complex.exp (Complex.I * (ε l : ℂ)) := by rfl

/-- General complex cascaded RIS channel sum `∑_{l=1}^L h_l u_l g_l` from Eq. (1). -/
def cascadedChannelComplexSum {L : ℕ} (h g w θ φ ψ : Fin L → ℝ) : ℂ :=
  ∑ l : Fin L,
    complexFadingCoeff (h l) (φ l) * reflectionCoeff (w l) (θ l) * complexFadingCoeff (g l) (ψ l)

theorem cascadedChannelComplexSum_def {L : ℕ} (h g w θ φ ψ : Fin L → ℝ) :
    cascadedChannelComplexSum h g w θ φ ψ = ∑ l : Fin L,
      complexFadingCoeff (h l) (φ l) * reflectionCoeff (w l) (θ l) *
        complexFadingCoeff (g l) (ψ l) := by rfl

/-- When `w_l = 1` (ideal unit-modulus reflection), `cascadedChannelComplexSum` reduces to
`cascadedChannelSum h g (fun l ↦ phaseError (θ l) (φ l) (ψ l))`. -/
theorem cascadedChannelComplexSum_ideal {L : ℕ} (h g w θ φ ψ : Fin L → ℝ)
    (hw : ∀ l, w l = 1) :
    cascadedChannelComplexSum h g w θ φ ψ =
      cascadedChannelSum h g (fun l ↦ phaseError (θ l) (φ l) (ψ l)) := by
  rw [cascadedChannelComplexSum_def, cascadedChannelSum_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [complexFadingCoeff_def, reflectionCoeff_def, complexFadingCoeff_def, hw l,
    Complex.ofReal_one, one_mul, phaseError_def]
  have hexp : Complex.exp (-Complex.I * (φ l : ℂ)) * Complex.exp (Complex.I * (θ l : ℂ)) *
      Complex.exp (-Complex.I * (ψ l : ℂ)) =
      Complex.exp (Complex.I * ((θ l - φ l - ψ l : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc (h l : ℂ) * Complex.exp (-Complex.I * (φ l : ℂ)) * Complex.exp (Complex.I * (θ l : ℂ)) *
        ((g l : ℂ) * Complex.exp (-Complex.I * (ψ l : ℂ)))
      = (h l : ℂ) * (g l : ℂ) * (Complex.exp (-Complex.I * (φ l : ℂ)) *
          Complex.exp (Complex.I * (θ l : ℂ)) * Complex.exp (-Complex.I * (ψ l : ℂ))) := by ring
    _ = (h l : ℂ) * (g l : ℂ) * Complex.exp (Complex.I * ((θ l - φ l - ψ l : ℝ) : ℂ)) := by
        rw [hexp]

/-- General Eq. (1) received signal envelope `y_D = √P |∑_{l=1}^L h_l u_l g_l| s + n_D`. -/
def receivedSignalEnvelopeGeneral {L : ℕ} (P : ℝ) (h g w θ φ ψ : Fin L → ℝ) (s n_D : ℂ) : ℂ :=
  ((Real.sqrt P * ‖cascadedChannelComplexSum h g w θ φ ψ‖ : ℝ) : ℂ) * s + n_D

theorem receivedSignalEnvelopeGeneral_def {L : ℕ} (P : ℝ) (h g w θ φ ψ : Fin L → ℝ)
    (s n_D : ℂ) :
    receivedSignalEnvelopeGeneral P h g w θ φ ψ s n_D =
      ((Real.sqrt P * ‖cascadedChannelComplexSum h g w θ φ ψ‖ : ℝ) : ℂ) * s + n_D := by rfl

/-- Baseband received signal envelope `y_D = √P |∑_{l=1}^L h_l u_l g_l| s + n_D` with unit-modulus
reflection coefficients `u_l = exp(j θ_l)` before large-scale path-loss scaling. -/
def receivedSignalEnvelope {L : ℕ} (P : ℝ) (h g θ φ ψ : Fin L → ℝ) (s n_D : ℂ) : ℂ :=
  ((Real.sqrt P * ‖cascadedChannelSum h g (fun l ↦ phaseError (θ l) (φ l) (ψ l))‖ : ℝ) : ℂ) * s +
    n_D

theorem receivedSignalEnvelope_def {L : ℕ} (P : ℝ) (h g θ φ ψ : Fin L → ℝ) (s n_D : ℂ) :
    receivedSignalEnvelope P h g θ φ ψ s n_D =
      ((Real.sqrt P *
          ‖cascadedChannelSum h g (fun l ↦ phaseError (θ l) (φ l) (ψ l))‖ : ℝ) : ℂ) * s +
        n_D := by rfl

/-- Reduction of `receivedSignalEnvelopeGeneral` to `receivedSignalEnvelope` for ideal phase
shifts `w_l = 1`. -/
theorem receivedSignalEnvelopeGeneral_ideal {L : ℕ} (P : ℝ) (h g w θ φ ψ : Fin L → ℝ)
    (hw : ∀ l, w l = 1) (s n_D : ℂ) :
    receivedSignalEnvelopeGeneral P h g w θ φ ψ s n_D =
      receivedSignalEnvelope P h g θ φ ψ s n_D := by
  rw [receivedSignalEnvelopeGeneral_def, receivedSignalEnvelope_def,
    cascadedChannelComplexSum_ideal h g w θ φ ψ hw]

/-- Baseband received signal at the destination node `D` incorporating path loss
`(√(d_{SR}^δ) * √(d_{RD}^δ))⁻¹`. -/
def receivedSignal {L : ℕ} (P d_SR d_RD δ : ℝ) (h g θ φ ψ : Fin L → ℝ) (x n_D : ℂ) : ℂ :=
  ((Real.sqrt P / (Real.sqrt (d_SR ^ δ) * Real.sqrt (d_RD ^ δ)) : ℝ) : ℂ) *
    cascadedChannelSum h g (fun l ↦ phaseError (θ l) (φ l) (ψ l)) * x + n_D

theorem receivedSignal_def {L : ℕ} (P d_SR d_RD δ : ℝ) (h g θ φ ψ : Fin L → ℝ) (x n_D : ℂ) :
    receivedSignal P d_SR d_RD δ h g θ φ ψ x n_D =
      ((Real.sqrt P / (Real.sqrt (d_SR ^ δ) * Real.sqrt (d_RD ^ δ)) : ℝ) : ℂ) *
        cascadedChannelSum h g (fun l ↦ phaseError (θ l) (φ l) (ψ l)) * x + n_D := by rfl

/-- Transmit signal-to-noise ratio `ρ = P / σ²` for transmit power `P` and noise variance `σ²`. -/
def transmitSNR (P σSq : ℝ) : ℝ := P / σSq

@[simp, grind =]
theorem transmitSNR_def (P σSq : ℝ) : transmitSNR P σSq = P / σSq := by rfl

theorem transmitSNR_nonneg {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    0 ≤ transmitSNR P σSq := div_nonneg hP hσ

theorem transmitSNR_pos {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) :
    0 < transmitSNR P σSq := div_pos hP hσ

/-- Average first-hop SNR parameter `γ̄ = ρ / d_{SR}^δ`. -/
def avgFirstHopSNR (ρ d_SR δ : ℝ) : ℝ := ρ / d_SR ^ δ

@[simp, grind =]
theorem avgFirstHopSNR_def (ρ d_SR δ : ℝ) : avgFirstHopSNR ρ d_SR δ = ρ / d_SR ^ δ := by rfl

theorem avgFirstHopSNR_nonneg {ρ d_SR δ : ℝ} (hρ : 0 ≤ ρ) (hd : 0 ≤ d_SR) :
    0 ≤ avgFirstHopSNR ρ d_SR δ := div_nonneg hρ (Real.rpow_nonneg hd δ)

theorem avgFirstHopSNR_pos {ρ d_SR : ℝ} (hρ : 0 < ρ) (hd : 0 < d_SR) (δ : ℝ) :
    0 < avgFirstHopSNR ρ d_SR δ := div_pos hρ (Real.rpow_pos_of_pos hd δ)

/-- Cascaded RIS fading power gain `X = |∑_{l=1}^L h_l g_l exp(j ε_l)|²`. -/
def cascadedGain {L : ℕ} (h g ε : Fin L → ℝ) : ℝ := Complex.normSq (cascadedChannelSum h g ε)

theorem cascadedGain_def {L : ℕ} (h g ε : Fin L → ℝ) :
    cascadedGain h g ε = Complex.normSq (cascadedChannelSum h g ε) := by rfl

theorem cascadedGain_nonneg {L : ℕ} (h g ε : Fin L → ℝ) : 0 ≤ cascadedGain h g ε :=
  Complex.normSq_nonneg _

/-- Second-hop path-loss random variable `Y = d_{RD}^δ`. -/
def secondHopPathLoss (d_RD δ : ℝ) : ℝ := d_RD ^ δ

@[simp, grind =]
theorem secondHopPathLoss_def (d_RD δ : ℝ) : secondHopPathLoss d_RD δ = d_RD ^ δ := by rfl

theorem secondHopPathLoss_nonneg {d_RD δ : ℝ} (hd : 0 ≤ d_RD) :
    0 ≤ secondHopPathLoss d_RD δ := Real.rpow_nonneg hd δ

theorem secondHopPathLoss_pos {d_RD : ℝ} (hd : 0 < d_RD) (δ : ℝ) :
    0 < secondHopPathLoss d_RD δ := Real.rpow_pos_of_pos hd δ

/-- Instantaneous destination SNR `γ_D = γ̄ * (X / Y)`. -/
def instantaneousSNR (γBar X Y : ℝ) : ℝ := γBar * (X / Y)

@[simp, grind =]
theorem instantaneousSNR_def (γBar X Y : ℝ) : instantaneousSNR γBar X Y = γBar * (X / Y) := by rfl

theorem instantaneousSNR_nonneg {γBar X Y : ℝ} (hγ : 0 ≤ γBar) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ instantaneousSNR γBar X Y := mul_nonneg hγ (div_nonneg hX hY)

/-- Algebraic equivalence between `(ρ / (d_{SR}^δ d_{RD}^δ)) * X` and `γ_D = γ̄ * (X / Y)`. -/
theorem instantaneousSNR_eq_physical {L : ℕ} (P σSq d_SR d_RD δ : ℝ) (h g ε : Fin L → ℝ) :
    (transmitSNR P σSq / (d_SR ^ δ * d_RD ^ δ)) * cascadedGain h g ε =
      instantaneousSNR (avgFirstHopSNR (transmitSNR P σSq) d_SR δ)
        (cascadedGain h g ε) (secondHopPathLoss d_RD δ) := by
  simp only [transmitSNR_def, avgFirstHopSNR_def, secondHopPathLoss_def, instantaneousSNR_def]
  ring

/-- Nonnegativity of the physical destination SNR for `0 ≤ P`, `0 ≤ σSq`, `0 ≤ d_SR`, `0 ≤ d_RD`.
-/
theorem instantaneousSNR_physical_nonneg {L : ℕ} {P σSq d_SR d_RD : ℝ} (δ : ℝ)
    (hP : 0 ≤ P) (hσ : 0 ≤ σSq) (hd_SR : 0 ≤ d_SR) (hd_RD : 0 ≤ d_RD) (h g ε : Fin L → ℝ) :
    0 ≤ instantaneousSNR (avgFirstHopSNR (transmitSNR P σSq) d_SR δ)
      (cascadedGain h g ε) (secondHopPathLoss d_RD δ) :=
  instantaneousSNR_nonneg (avgFirstHopSNR_nonneg (transmitSNR_nonneg hP hσ) hd_SR)
    (cascadedGain_nonneg h g ε) (secondHopPathLoss_nonneg hd_RD)

/-- For `0 ≤ P`, `0 < d_SR`, `0 < d_RD`, and `Complex.normSq x = 1`, the noiseless received
signal power divided by `σSq` equals the instantaneous destination SNR `γ_D`. -/
theorem normSq_receivedSignal_div_eq_instantaneousSNR {L : ℕ} {P σSq d_SR d_RD δ : ℝ}
    (hP : 0 ≤ P) (hd_SR : 0 < d_SR) (hd_RD : 0 < d_RD) (h g θ φ ψ : Fin L → ℝ) {x : ℂ}
    (hx : Complex.normSq x = 1) :
    Complex.normSq (receivedSignal P d_SR d_RD δ h g θ φ ψ x 0) / σSq =
      instantaneousSNR (avgFirstHopSNR (transmitSNR P σSq) d_SR δ)
        (cascadedGain h g (fun l ↦ phaseError (θ l) (φ l) (ψ l)))
        (secondHopPathLoss d_RD δ) := by
  have hd1 : 0 < d_SR ^ δ := Real.rpow_pos_of_pos hd_SR δ
  have hd2 : 0 < d_RD ^ δ := Real.rpow_pos_of_pos hd_RD δ
  rw [receivedSignal_def, add_zero, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    hx, mul_one, ← cascadedGain_def, ← instantaneousSNR_eq_physical]
  have hsq : Real.sqrt P / (Real.sqrt (d_SR ^ δ) * Real.sqrt (d_RD ^ δ)) *
      (Real.sqrt P / (Real.sqrt (d_SR ^ δ) * Real.sqrt (d_RD ^ δ))) =
      P / (d_SR ^ δ * d_RD ^ δ) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hP, mul_mul_mul_comm,
      Real.mul_self_sqrt hd1.le, Real.mul_self_sqrt hd2.le]
  rw [hsq, transmitSNR_def]; ring

/-! ### Section 2: Cascaded Fading Distribution -/

/-- Cumulative distribution function of the cascaded RIS fading gain `X`:
`F_X(x) = 1 - 2^{1 - L} / Γ(L) * (√x)^L * K_L(√x)` for `x > 0`, and `0` for `x ≤ 0`. -/
def cascadedGainCDF (L x : ℝ) : ℝ :=
  if 0 < x then
    1 - (2 : ℝ) ^ (1 - L) / Real.Gamma L * (Real.sqrt x) ^ L * Real.besselK L (Real.sqrt x)
  else 0

theorem cascadedGainCDF_def (L x : ℝ) :
    cascadedGainCDF L x =
      if 0 < x then
        1 - (2 : ℝ) ^ (1 - L) / Real.Gamma L * (Real.sqrt x) ^ L * Real.besselK L (Real.sqrt x)
      else 0 := by rfl

@[simp, grind =]
theorem cascadedGainCDF_of_pos {L x : ℝ} (hx : 0 < x) :
    cascadedGainCDF L x =
      1 - (2 : ℝ) ^ (1 - L) / Real.Gamma L * (Real.sqrt x) ^ L * Real.besselK L (Real.sqrt x) := by
  rw [cascadedGainCDF_def, ite_eq_left hx]

@[simp, grind =]
theorem cascadedGainCDF_of_nonpos {L x : ℝ} (hx : x ≤ 0) :
    cascadedGainCDF L x = 0 := by
  rw [cascadedGainCDF_def, ite_eq_right (not_lt.mpr hx)]

/-- Probability density function of the cascaded RIS fading gain `X`:
`f_X(x) = (1 / (2^L Γ(L))) * (√x)^{L - 1} * K_{L - 1}(√x)` for `x > 0`, and `0` for `x ≤ 0`. -/
def cascadedGainPDF (L x : ℝ) : ℝ :=
  if 0 < x then
    (1 / ((2 : ℝ) ^ L * Real.Gamma L)) * (Real.sqrt x) ^ (L - 1) *
      Real.besselK (L - 1) (Real.sqrt x)
  else 0

theorem cascadedGainPDF_def (L x : ℝ) :
    cascadedGainPDF L x =
      if 0 < x then
        (1 / ((2 : ℝ) ^ L * Real.Gamma L)) * (Real.sqrt x) ^ (L - 1) *
          Real.besselK (L - 1) (Real.sqrt x)
      else 0 := by rfl

@[simp, grind =]
theorem cascadedGainPDF_of_pos {L x : ℝ} (hx : 0 < x) :
    cascadedGainPDF L x =
      (1 / ((2 : ℝ) ^ L * Real.Gamma L)) * (Real.sqrt x) ^ (L - 1) *
        Real.besselK (L - 1) (Real.sqrt x) := by
  rw [cascadedGainPDF_def, ite_eq_left hx]

@[simp, grind =]
theorem cascadedGainPDF_of_nonpos {L x : ℝ} (hx : x ≤ 0) :
    cascadedGainPDF L x = 0 := by
  rw [cascadedGainPDF_def, ite_eq_right (not_lt.mpr hx)]

private lemma measurable_ite_Ioi_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    Measurable fun x ↦ if 0 < x then f x else 0 :=
  hf.measurable_piecewise (g := 0) continuousOn_const measurableSet_Ioi

/-- Measurability of `cascadedGainCDF L`. -/
@[fun_prop]
theorem measurable_cascadedGainCDF (L : ℝ) : Measurable (cascadedGainCDF L) := by
  unfold cascadedGainCDF
  refine measurable_ite_Ioi_of_continuousOn (continuousOn_const.sub ((continuousOn_const.mul
    (Real.continuous_sqrt.continuousOn.rpow_const fun _ (hx : 0 < _) ↦
      Or.inl (Real.sqrt_pos.mpr hx).ne')).mul
    ((Real.contDiffOn_besselK_Ioi L).continuousOn.comp Real.continuous_sqrt.continuousOn
      fun _ (hx : 0 < _) ↦ Real.sqrt_pos.mpr hx)))

/-- Measurability of `cascadedGainPDF L`. -/
@[fun_prop]
theorem measurable_cascadedGainPDF (L : ℝ) : Measurable (cascadedGainPDF L) := by
  unfold cascadedGainPDF
  refine measurable_ite_Ioi_of_continuousOn ((continuousOn_const.mul
    (Real.continuous_sqrt.continuousOn.rpow_const fun _ (hx : 0 < _) ↦
      Or.inl (Real.sqrt_pos.mpr hx).ne')).mul
    ((Real.contDiffOn_besselK_Ioi (L - 1)).continuousOn.comp Real.continuous_sqrt.continuousOn
      fun _ (hx : 0 < _) ↦ Real.sqrt_pos.mpr hx))

/-- Modified Bessel derivative identity `d/dz [z^L K_L(z)] = -z^L K_{L - 1}(z)` for `0 < z`
(Gradshteyn–Ryzhik 8.486.14). -/
theorem hasDerivAt_rpow_mul_besselK {L z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun w : ℝ ↦ w ^ L * Real.besselK L w) (-z ^ L * Real.besselK (L - 1) z) z := by
  have hd1 : HasDerivAt (fun w : ℝ ↦ w ^ L) (L * z ^ (L - 1)) z := by
    simpa using (Real.hasDerivAt_rpow_const (p := L) (Or.inl hz.ne'))
  have hd2 := Real.hasDerivAt_besselK L hz
  have hrec := Real.besselK_add_one_sub_besselK_sub_one L hz
  have hpow : z ^ (L - 1) * z = z ^ L := by
    rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
  refine (hd1.mul hd2).congr_deriv ?_
  have hpow' : z ^ (L - 1) = z ^ L / z := by
    rw [← hpow, mul_div_cancel_right₀ _ hz.ne']
  rw [hpow']
  field_simp [hz.ne'] at hrec ⊢
  linarith

/-- Differentiation of the cascaded fading CDF yields the cascaded fading PDF:
for `0 < L` and `0 < x`, `HasDerivAt (cascadedGainCDF L) (cascadedGainPDF L x) x`. -/
theorem hasDerivAt_cascadedGainCDF {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    HasDerivAt (cascadedGainCDF L) (cascadedGainPDF L x) x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hG : Real.Gamma L ≠ 0 := (Real.Gamma_pos_of_pos hL).ne'
  have hd_inner : HasDerivAt (fun w : ℝ ↦ (Real.sqrt w) ^ L * Real.besselK L (Real.sqrt w))
      ((-(Real.sqrt x) ^ L * Real.besselK (L - 1) (Real.sqrt x)) *
        (1 / (2 * Real.sqrt x))) x :=
    (hasDerivAt_rpow_mul_besselK hsq).comp x (Real.hasDerivAt_sqrt hx.ne')
  have hd_formula : HasDerivAt
      (fun w : ℝ ↦ 1 - (2 : ℝ) ^ (1 - L) / Real.Gamma L *
        ((Real.sqrt w) ^ L * Real.besselK L (Real.sqrt w)))
      (cascadedGainPDF L x) x := by
    refine ((hd_inner.const_mul ((2 : ℝ) ^ (1 - L) / Real.Gamma L)).const_sub 1).congr_deriv ?_
    rw [cascadedGainPDF_of_pos hx]
    have h2 : (2 : ℝ) ^ (1 - L) = 2 / (2 : ℝ) ^ L := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_neg zero_le_two,
        div_eq_mul_inv]
    have hpow : (Real.sqrt x) ^ L = (Real.sqrt x) ^ (L - 1) * Real.sqrt x := by
      rw [← Real.rpow_add_one hsq.ne', sub_add_cancel]
    rw [h2, hpow]
    field_simp [hsq.ne', hG]
  refine hd_formula.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with w hw
  rw [cascadedGainCDF_of_pos hw, mul_assoc]

/-- Strict positivity of the cascaded fading PDF `f_X(x) > 0` for `0 < L` and `0 < x`. -/
theorem cascadedGainPDF_pos {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    0 < cascadedGainPDF L x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [cascadedGainPDF_of_pos hx]
  exact mul_pos
    (mul_pos (div_pos one_pos (mul_pos (Real.rpow_pos_of_pos two_pos L) (Real.Gamma_pos_of_pos hL)))
      (Real.rpow_pos_of_pos hsq (L - 1)))
    (Real.besselK_pos (L - 1) hsq)

/-- Nonnegativity of the cascaded fading PDF `f_X(x) ≥ 0` for `0 < L` and all `x : ℝ`. -/
theorem cascadedGainPDF_nonneg {L x : ℝ} (hL : 0 < L) :
    0 ≤ cascadedGainPDF L x := by
  rcases lt_or_ge 0 x with hx | hx
  · exact (cascadedGainPDF_pos hL hx).le
  · rw [cascadedGainPDF_of_nonpos hx]

private lemma tendsto_sqrt_nhdsGT_zero :
    Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt ?_ ?_
  · simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.sqrt_pos.mpr hx

/-- Right boundary limit `F_X(x) → 0` as `x → 0⁺` for `0 < L`. -/
theorem tendsto_cascadedGainCDF_nhdsGT_zero {L : ℝ} (hL : 0 < L) :
    Tendsto (cascadedGainCDF L) (𝓝[>] 0) (𝓝 0) := by
  have hK := (Real.tendsto_rpow_mul_besselK_nhdsGT_zero hL).comp tendsto_sqrt_nhdsGT_zero
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hK.const_mul ((2 : ℝ) ^ (1 - L) / Real.Gamma L))
  have hval : 1 - (2 : ℝ) ^ (1 - L) / Real.Gamma L * ((2 : ℝ) ^ (L - 1) * Real.Gamma L) = 0 := by
    have h2 : (2 : ℝ) ^ (1 - L) * (2 : ℝ) ^ (L - 1) = 1 := by
      rw [← Real.rpow_add two_pos, show 1 - L + (L - 1) = 0 by ring, Real.rpow_zero]
    have hG : Real.Gamma L ≠ 0 := (Real.Gamma_pos_of_pos hL).ne'
    calc 1 - (2 : ℝ) ^ (1 - L) / Real.Gamma L * ((2 : ℝ) ^ (L - 1) * Real.Gamma L)
        = 1 - ((2 : ℝ) ^ (1 - L) * (2 : ℝ) ^ (L - 1)) * (Real.Gamma L / Real.Gamma L) := by ring
      _ = 0 := by rw [h2, div_self hG, mul_one, sub_self]
  rw [hval] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [cascadedGainCDF_of_pos hx, mul_assoc]; rfl

private lemma continuousWithinAt_cascadedGainCDF_Ici_zero {L : ℝ} (hL : 0 < L) :
    ContinuousWithinAt (cascadedGainCDF L) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  simpa [ContinuousWithinAt, cascadedGainCDF_of_nonpos le_rfl] using
    tendsto_cascadedGainCDF_nhdsGT_zero hL

private lemma tendsto_rpow_mul_besselK_atTop (L : ℝ) :
    Tendsto (fun z : ℝ ↦ z ^ L * Real.besselK L z) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (L - 1 / 2) 1 zero_lt_one
  have hprod := (h1.const_mul (Real.sqrt (π / 2))).mul (Real.tendsto_sqrt_mul_exp_mul_besselK L)
  rw [mul_zero, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hsq : Real.sqrt (π / 2) * Real.sqrt (2 * z / π) = Real.sqrt z := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ π / 2)]; congr 1; field_simp [Real.pi_ne_zero]
  have hpow : z ^ (L - 1 / 2) * Real.sqrt z = z ^ L := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hz, sub_add_cancel]
  have hexp : Real.exp (-1 * z) * Real.exp z = 1 := by
    rw [← Real.exp_add, show -1 * z + z = 0 by ring, Real.exp_zero]
  calc Real.sqrt (π / 2) * (z ^ (L - 1 / 2) * Real.exp (-1 * z)) *
        (Real.sqrt (2 * z / π) * Real.exp z * Real.besselK L z)
      = (z ^ (L - 1 / 2) * (Real.sqrt (π / 2) * Real.sqrt (2 * z / π))) *
          (Real.exp (-1 * z) * Real.exp z) * Real.besselK L z := by ring
    _ = z ^ L * Real.besselK L z := by rw [hsq, hpow, hexp, mul_one]

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop.mpr fun b ↦ by
    filter_upwards [eventually_ge_atTop (max 0 b ^ 2)] with x hx
    calc b ≤ max 0 b := le_max_right 0 b
      _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

/-- Upper tail limit `F_X(x) → 1` as `x → ∞` for all `L : ℝ`. -/
theorem tendsto_cascadedGainCDF_atTop (L : ℝ) :
    Tendsto (cascadedGainCDF L) atTop (𝓝 1) := by
  have hK := (tendsto_rpow_mul_besselK_atTop L).comp tendsto_sqrt_atTop
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hK.const_mul ((2 : ℝ) ^ (1 - L) / Real.Gamma L))
  rw [mul_zero, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [cascadedGainCDF_of_pos hx, mul_assoc]; rfl

/-- Integrability of the cascaded fading PDF `f_X` on `(0, ∞)` for `0 < L`. -/
theorem integrableOn_cascadedGainPDF {L : ℝ} (hL : 0 < L) :
    IntegrableOn (cascadedGainPDF L) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_cascadedGainCDF_Ici_zero hL)
    (fun _ hx ↦ hasDerivAt_cascadedGainCDF hL hx) (fun _ _ ↦ cascadedGainPDF_nonneg hL)
    (tendsto_cascadedGainCDF_atTop L)

/-- Normalization of the cascaded fading PDF: `∫ x in Ioi 0, f_X(x) = 1` for `0 < L`. -/
theorem integral_cascadedGainPDF {L : ℝ} (hL : 0 < L) :
    ∫ x in Ioi (0 : ℝ), cascadedGainPDF L x = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_cascadedGainCDF_Ici_zero hL)
    (fun _ hx ↦ hasDerivAt_cascadedGainCDF hL hx) (fun _ _ ↦ cascadedGainPDF_nonneg hL)
    (tendsto_cascadedGainCDF_atTop L)
  simpa [cascadedGainCDF_of_nonpos le_rfl] using h

/-- Integrating the cascaded fading PDF `f_X` over `(0, x]` recovers the CDF `F_X(x)` for
`0 < L` and `0 < x`. -/
theorem integral_Ioc_cascadedGainPDF {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    ∫ t in Ioc 0 x, cascadedGainPDF L t = cascadedGainCDF L x := by
  have hcont : ContinuousOn (cascadedGainCDF L) (Icc 0 x) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact (continuousWithinAt_cascadedGainCDF_Ici_zero hL).mono Icc_subset_Ici_self
    · exact (hasDerivAt_cascadedGainCDF hL ht0).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (cascadedGainPDF L) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
      ((integrableOn_cascadedGainPDF hL).mono_set Ioc_subset_Ioi_self)
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hcont
      (fun t ht ↦ hasDerivAt_cascadedGainCDF hL ht.1) hint,
    cascadedGainCDF_of_nonpos le_rfl, sub_zero]

/-- Integrating the cascaded fading PDF `f_X` over `(-∞, x]` recovers `F_X(x)` for all `x : ℝ`.
-/
theorem integral_Iic_cascadedGainPDF {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ∫ t in Iic x, cascadedGainPDF L t = cascadedGainCDF L x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [cascadedGainCDF_of_nonpos hx]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ≤ x) ↦
      cascadedGainPDF_of_nonpos (ht.trans hx)
  · have hi1 : IntegrableOn (cascadedGainPDF L) (Iic 0) :=
      integrableOn_zero.congr_fun
        (fun t (ht : t ≤ 0) ↦ (cascadedGainPDF_of_nonpos ht).symm) measurableSet_Iic
    rw [← Iic_union_Ioc_eq_Iic hx.le, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hi1 ((integrableOn_cascadedGainPDF hL).mono_set Ioc_subset_Ioi_self),
      setIntegral_eq_zero_of_forall_eq_zero (fun t (ht : t ≤ 0) ↦ cascadedGainPDF_of_nonpos ht),
      zero_add, integral_Ioc_cascadedGainPDF hL hx]

/-- Strict monotonicity of the cascaded fading CDF `F_X` on `(0, ∞)` for `0 < L`. -/
theorem strictMonoOn_cascadedGainCDF {L : ℝ} (hL : 0 < L) :
    StrictMonoOn (cascadedGainCDF L) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_cascadedGainCDF hL hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hasDerivAt_cascadedGainCDF hL hx).deriv]
  exact cascadedGainPDF_pos hL hx

/-- Strict positivity of the cascaded fading CDF `0 < F_X(x)` for `0 < L` and `0 < x`. -/
theorem cascadedGainCDF_pos {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    0 < cascadedGainCDF L x := by
  rw [← integral_Ioc_cascadedGainPDF hL hx, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioc 0 x ⊆ Function.support (cascadedGainPDF L) := fun t ht ↦
      (cascadedGainPDF_pos hL ht.1).ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)
  · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun _ _ ↦
      cascadedGainPDF_nonneg hL
  · exact (integrableOn_cascadedGainPDF hL).mono_set Ioc_subset_Ioi_self

/-- Strict upper bound `F_X(x) < 1` for the cascaded fading CDF when `0 < L` and `0 < x`. -/
theorem cascadedGainCDF_lt_one {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    cascadedGainCDF L x < 1 := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [cascadedGainCDF_of_pos hx]
  have hpos : 0 < (2 : ℝ) ^ (1 - L) / Real.Gamma L * (Real.sqrt x) ^ L *
      Real.besselK L (Real.sqrt x) :=
    mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos two_pos (1 - L)) (Real.Gamma_pos_of_pos hL))
      (Real.rpow_pos_of_pos hsq L)) (Real.besselK_pos L hsq)
  linarith

/-- Right boundary limit of the cascaded fading PDF for `1 < L`:
`f_X(x) → 1 / (4 (L - 1))` as `x → 0⁺`. -/
theorem tendsto_cascadedGainPDF_nhdsGT_zero {L : ℝ} (hL : 1 < L) :
    Tendsto (cascadedGainPDF L) (𝓝[>] 0) (𝓝 (1 / (4 * (L - 1)))) := by
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hK := (Real.tendsto_rpow_mul_besselK_nhdsGT_zero hL1).comp tendsto_sqrt_nhdsGT_zero
  have h1 := hK.const_mul (1 / ((2 : ℝ) ^ L * Real.Gamma L))
  have hval : (1 / ((2 : ℝ) ^ L * Real.Gamma L)) *
      ((2 : ℝ) ^ (L - 1 - 1) * Real.Gamma (L - 1)) = 1 / (4 * (L - 1)) := by
    have hG : Real.Gamma L = (L - 1) * Real.Gamma (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by ring, Real.Gamma_add_one hL1.ne']
    have h2 : (2 : ℝ) ^ L = 4 * (2 : ℝ) ^ (L - 1 - 1) := by
      conv_lhs => rw [show L = 2 + (L - 1 - 1) by ring, Real.rpow_add two_pos]; norm_num
    rw [hG, h2]
    field_simp [(Real.Gamma_pos_of_pos hL1).ne', (Real.rpow_pos_of_pos two_pos _).ne', hL1.ne']
  rw [hval] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [cascadedGainPDF_of_pos hx, mul_assoc]; rfl

/-- Antitonicity of `z ↦ z^ν * K_ν(z)` on `(0, ∞)` for every order `ν : ℝ`. -/
theorem antitoneOn_rpow_mul_besselK (ν : ℝ) :
    AntitoneOn (fun z : ℝ ↦ z ^ ν * Real.besselK ν z) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun z hz ↦ (hasDerivAt_rpow_mul_besselK hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [interior_Ioi] at hz
    exact (hasDerivAt_rpow_mul_besselK hz).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hz; rw [(hasDerivAt_rpow_mul_besselK hz).deriv]
    have hpos : 0 < z ^ ν * Real.besselK (ν - 1) z :=
      mul_pos (Real.rpow_pos_of_pos hz ν) (Real.besselK_pos (ν - 1) hz)
    linarith

/-- Global upper bound `f_X(x) ≤ 1 / (4 (L - 1))` for the cascaded fading PDF when `1 < L`. -/
theorem cascadedGainPDF_le {L x : ℝ} (hL : 1 < L) :
    cascadedGainPDF L x ≤ 1 / (4 * (L - 1)) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [cascadedGainPDF_of_nonpos hx]; positivity
  · refine ge_of_tendsto (tendsto_cascadedGainPDF_nhdsGT_zero hL) ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds hx).filter_mono nhdsWithin_le_nhds] with y hy hyx
    rw [cascadedGainPDF_of_pos hx, cascadedGainPDF_of_pos hy, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact antitoneOn_rpow_mul_besselK (L - 1) (Real.sqrt_pos.mpr hy) (Real.sqrt_pos.mpr hx)
      (Real.sqrt_le_sqrt hyx)

/-! ### Section 3: Ring Distance and Path-Loss Distributions -/

/-- Area `π (R₂² - R₁²)` of the annular destination deployment region between inner radius `R₁`
and outer radius `R₂`. -/
def ringCoverageArea (R₁ R₂ : ℝ) : ℝ :=
  π * (R₂ ^ 2 - R₁ ^ 2)

@[simp, grind =]
theorem ringCoverageArea_def (R₁ R₂ : ℝ) :
    ringCoverageArea R₁ R₂ = π * (R₂ ^ 2 - R₁ ^ 2) := by rfl

/-- Strict positivity of `ringCoverageArea` for `0 ≤ R₁ < R₂`. -/
theorem ringCoverageArea_pos {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    0 < ringCoverageArea R₁ R₂ := by
  rw [ringCoverageArea_def]
  exact mul_pos Real.pi_pos (sub_pos.mpr (by nlinarith))

/-- Radial distance probability density function `f_d(r) = 2 r / (R₂² - R₁²)` on `[R₁, R₂]`
for a destination node uniformly distributed over the annulus `[R₁, R₂]`. -/
def ringDistancePDF (R₁ R₂ r : ℝ) : ℝ :=
  if r ∈ Icc R₁ R₂ then 2 * r / (R₂ ^ 2 - R₁ ^ 2) else 0

theorem ringDistancePDF_def (R₁ R₂ r : ℝ) :
    ringDistancePDF R₁ R₂ r = if r ∈ Icc R₁ R₂ then 2 * r / (R₂ ^ 2 - R₁ ^ 2) else 0 := by rfl

@[simp, grind =]
theorem ringDistancePDF_of_mem {R₁ R₂ r : ℝ} (hr : r ∈ Icc R₁ R₂) :
    ringDistancePDF R₁ R₂ r = 2 * r / (R₂ ^ 2 - R₁ ^ 2) := by
  rw [ringDistancePDF_def, ite_eq_left hr]

@[simp, grind =]
theorem ringDistancePDF_of_notMem {R₁ R₂ r : ℝ} (hr : r ∉ Icc R₁ R₂) :
    ringDistancePDF R₁ R₂ r = 0 := by
  rw [ringDistancePDF_def, ite_eq_right hr]

/-- Strict positivity of `ringDistancePDF` on `[R₁, R₂]` for `0 < R₁ < R₂`. -/
theorem ringDistancePDF_pos {R₁ R₂ r : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hr : r ∈ Icc R₁ R₂) :
    0 < ringDistancePDF R₁ R₂ r := by
  rw [ringDistancePDF_of_mem hr]
  have hr_pos : 0 < r := hR₁.trans_le hr.1
  exact div_pos (by linarith) (by nlinarith)

/-- Nonnegativity of `ringDistancePDF` for `0 ≤ R₁ < R₂`. -/
theorem ringDistancePDF_nonneg {R₁ R₂ r : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    0 ≤ ringDistancePDF R₁ R₂ r := by
  by_cases hr : r ∈ Icc R₁ R₂
  · rw [ringDistancePDF_of_mem hr]
    have hr_nn : 0 ≤ r := hR₁.trans hr.1
    exact div_nonneg (by linarith) (by nlinarith)
  · rw [ringDistancePDF_of_notMem hr]

/-- Measurability of `ringDistancePDF R₁ R₂`. -/
@[fun_prop]
theorem measurable_ringDistancePDF (R₁ R₂ : ℝ) : Measurable (ringDistancePDF R₁ R₂) := by
  unfold ringDistancePDF
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

/-- Second-hop path-loss probability density function
`f_Y(y) = 2 y^{2 / δ - 1} / (δ (R₂² - R₁²))` on `[R₁^δ, R₂^δ]` for `Y = d_{RD}^δ`. -/
def pathLossPDF (R₁ R₂ δ y : ℝ) : ℝ :=
  if y ∈ Icc (R₁ ^ δ) (R₂ ^ δ) then 2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)) else 0

theorem pathLossPDF_def (R₁ R₂ δ y : ℝ) :
    pathLossPDF R₁ R₂ δ y =
      if y ∈ Icc (R₁ ^ δ) (R₂ ^ δ) then 2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)) else 0 := by
  rfl

@[simp, grind =]
theorem pathLossPDF_of_mem {R₁ R₂ δ y : ℝ} (hy : y ∈ Icc (R₁ ^ δ) (R₂ ^ δ)) :
    pathLossPDF R₁ R₂ δ y = 2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)) := by
  rw [pathLossPDF_def, ite_eq_left hy]

@[simp, grind =]
theorem pathLossPDF_of_notMem {R₁ R₂ δ y : ℝ} (hy : y ∉ Icc (R₁ ^ δ) (R₂ ^ δ)) :
    pathLossPDF R₁ R₂ δ y = 0 := by
  rw [pathLossPDF_def, ite_eq_right hy]

/-- Measurability of `pathLossPDF R₁ R₂ δ`. -/
@[fun_prop]
theorem measurable_pathLossPDF (R₁ R₂ δ : ℝ) : Measurable (pathLossPDF R₁ R₂ δ) := by
  unfold pathLossPDF
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

/-- Strict positivity of `pathLossPDF` on `(R₁^δ, R₂^δ]` (and `[R₁^δ, R₂^δ]` when `y > 0`)
for `0 ≤ R₁ < R₂` and `0 < δ`. -/
theorem pathLossPDF_pos_of_pos {R₁ R₂ δ y : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) (hδ : 0 < δ)
    (hy0 : 0 < y) (hy : y ∈ Icc (R₁ ^ δ) (R₂ ^ δ)) :
    0 < pathLossPDF R₁ R₂ δ y := by
  rw [pathLossPDF_of_mem hy]
  have hsq : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos hy0 _)) (mul_pos hδ hsq)

/-- Strict positivity of `pathLossPDF` on `[R₁^δ, R₂^δ]` for `0 < R₁ < R₂` and `0 < δ`. -/
theorem pathLossPDF_pos {R₁ R₂ δ y : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hδ : 0 < δ)
    (hy : y ∈ Icc (R₁ ^ δ) (R₂ ^ δ)) :
    0 < pathLossPDF R₁ R₂ δ y :=
  pathLossPDF_pos_of_pos hR₁.le hR hδ ((Real.rpow_pos_of_pos hR₁ δ).trans_le hy.1) hy

/-- Nonnegativity of `pathLossPDF` for `0 ≤ R₁ < R₂` and `0 < δ`. -/
theorem pathLossPDF_nonneg {R₁ R₂ δ y : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) (hδ : 0 < δ) :
    0 ≤ pathLossPDF R₁ R₂ δ y := by
  by_cases hy : y ∈ Icc (R₁ ^ δ) (R₂ ^ δ)
  · rw [pathLossPDF_of_mem hy]
    have hy0 : 0 ≤ y := (Real.rpow_nonneg hR₁ δ).trans hy.1
    have hsq : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
    exact div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hy0 _)) (mul_pos hδ hsq).le
  · rw [pathLossPDF_of_notMem hy]

/-- Normalization of the radial distance PDF on `[R₁, R₂]`:
`∫ r in Icc R₁ R₂, ringDistancePDF R₁ R₂ r = 1` for `0 ≤ R₁ < R₂`. -/
theorem integral_ringDistancePDF {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    ∫ r in Icc R₁ R₂, ringDistancePDF R₁ R₂ r = 1 := by
  have hsq : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R₂ ^ 2 - R₁ ^ 2).ne'
  have hcongr : ∫ r in Icc R₁ R₂, ringDistancePDF R₁ R₂ r =
      ∫ r in Icc R₁ R₂, 2 * r / (R₂ ^ 2 - R₁ ^ 2) :=
    setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ringDistancePDF_of_mem hr
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le]
  let F : ℝ → ℝ := fun r ↦ r ^ 2 / (R₂ ^ 2 - R₁ ^ 2)
  have hderiv : ∀ r ∈ uIcc R₁ R₂, HasDerivAt F (2 * r / (R₂ ^ 2 - R₁ ^ 2)) r := fun r _ ↦
    ((hasDerivAt_pow 2 r).div_const (R₂ ^ 2 - R₁ ^ 2)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun r : ℝ ↦ 2 * r / (R₂ ^ 2 - R₁ ^ 2)) volume R₁ R₂ :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * r / (R₂ ^ 2 - R₁ ^ 2)).intervalIntegrable R₁ R₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; rw [← sub_div, div_self hsq]

/-- Change-of-variables Jacobian relation `f_Y(r^δ) * (δ * r^{δ - 1}) = f_d(r)` for
`0 ≤ R₁ < R₂`, `0 < δ`, `0 < r`, and `r ∈ [R₁, R₂]`. -/
theorem pathLossPDF_rpow_mul_jacobian {R₁ R₂ δ r : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hδ : 0 < δ) (hr0 : 0 < r) (hr : r ∈ Icc R₁ R₂) :
    pathLossPDF R₁ R₂ δ (r ^ δ) * (δ * r ^ (δ - 1)) = ringDistancePDF R₁ R₂ r := by
  have hsq : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R₂ ^ 2 - R₁ ^ 2).ne'
  have hry : r ^ δ ∈ Icc (R₁ ^ δ) (R₂ ^ δ) :=
    ⟨Real.rpow_le_rpow hR₁ hr.1 hδ.le, Real.rpow_le_rpow hr0.le hr.2 hδ.le⟩
  rw [pathLossPDF_of_mem hry, ringDistancePDF_of_mem hr, ← Real.rpow_mul hr0.le]
  have hpow : r ^ (δ * (2 / δ - 1)) * r ^ (δ - 1) = r := by
    rw [← Real.rpow_add hr0]
    have hexp : δ * (2 / δ - 1) + (δ - 1) = 1 := by field_simp [hδ.ne']; ring
    rw [hexp, Real.rpow_one]
  calc 2 * r ^ (δ * (2 / δ - 1)) / (δ * (R₂ ^ 2 - R₁ ^ 2)) * (δ * r ^ (δ - 1))
      = 2 * (r ^ (δ * (2 / δ - 1)) * r ^ (δ - 1)) * δ / (δ * (R₂ ^ 2 - R₁ ^ 2)) := by ring
    _ = 2 * r * δ / (δ * (R₂ ^ 2 - R₁ ^ 2)) := by rw [hpow]
    _ = 2 * r / (R₂ ^ 2 - R₁ ^ 2) := by field_simp [hδ.ne', hsq]

/-- Exact power moment of the second-hop path-loss distribution `f_Y`: for `0 ≤ R₁ < R₂`,
`0 < δ`, and `0 < 2 + δ * s`,
`∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), y ^ s * pathLossPDF R₁ R₂ δ y =
  2 * (R₂ ^ (2 + δ * s) - R₁ ^ (2 + δ * s)) / ((2 + δ * s) * (R₂ ^ 2 - R₁ ^ 2))`. -/
theorem integral_rpow_mul_pathLossPDF {R₁ R₂ δ s : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hδ : 0 < δ) (hs : 0 < 2 + δ * s) :
    ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), y ^ s * pathLossPDF R₁ R₂ δ y =
      2 * (R₂ ^ (2 + δ * s) - R₁ ^ (2 + δ * s)) / ((2 + δ * s) * (R₂ ^ 2 - R₁ ^ 2)) := by
  have hR₂ : 0 < R₂ := hR₁.trans_lt hR
  have hle : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁ hR.le hδ.le
  let p : ℝ := (2 + δ * s) / δ
  have hp : 0 < p := div_pos hs hδ
  have hcongr : ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), y ^ s * pathLossPDF R₁ R₂ δ y =
      ∫ y in Ioc (R₁ ^ δ) (R₂ ^ δ), (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * y ^ (p - 1) := by
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hy_pos : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
    rw [pathLossPDF_of_mem ⟨hy.1.le, hy.2⟩]
    have hexp : s + (2 / δ - 1) = p - 1 := by dsimp only [p]; field_simp [hδ.ne']; ring
    calc y ^ s * (2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)))
        = (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (y ^ s * y ^ (2 / δ - 1)) := by ring
      _ = (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * y ^ (p - 1) := by
          rw [← Real.rpow_add hy_pos, hexp]
  rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hle,
    integral_rpow (Or.inl (by linarith))]
  have hpow₁ : (R₁ ^ δ) ^ (p - 1 + 1) = R₁ ^ (2 + δ * s) := by
    rw [sub_add_cancel, ← Real.rpow_mul hR₁]; dsimp only [p]; rw [mul_div_cancel₀ _ hδ.ne']
  have hpow₂ : (R₂ ^ δ) ^ (p - 1 + 1) = R₂ ^ (2 + δ * s) := by
    rw [sub_add_cancel, ← Real.rpow_mul hR₂.le]; dsimp only [p]; rw [mul_div_cancel₀ _ hδ.ne']
  rw [hpow₁, hpow₂, sub_add_cancel]; dsimp only [p]; field_simp [hδ.ne', hs.ne']

/-- Normalization of the second-hop path-loss PDF on `[R₁^δ, R₂^δ]`:
`∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), pathLossPDF R₁ R₂ δ y = 1` for `0 ≤ R₁ < R₂` and `0 < δ`. -/
theorem integral_pathLossPDF {R₁ R₂ δ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) (hδ : 0 < δ) :
    ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), pathLossPDF R₁ R₂ δ y = 1 := by
  have h0 := integral_rpow_mul_pathLossPDF hR₁ hR hδ (s := 0) (by simp)
  have hsq : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R₂ ^ 2 - R₁ ^ 2).ne'
  simp only [Real.rpow_zero, one_mul, mul_zero, add_zero, Real.rpow_two] at h0
  rw [h0]; field_simp [hsq]

end Papers.arxiv_2112_08985

end
