module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2112_08985.DestinationSNR
public import Papers.arxiv_2112_08985.DestinationSNRLaw

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Density

/-!
# Effective Rate Characterization and Special Cases

Formalization of Section III ("Effective rate": Eq. (9), Bochner expectation bridges to the
destination SNR laws, Proposition 2 Eq. (10)  and Eq. (12)
, and Remark 1 Eq. (13) ) of Kong, Kisseleff,
Chatzinotas, Ottersten, and Erol-Kantarci, *Effective Rate of RIS-aided Networks with Location and
Phase Estimation Uncertainty* (`arXiv:2112.08985v2`). Note that in Eq. (9) of the source paper,
the subscripted SNR symbol `\gamma_M` denotes the instantaneous destination SNR `\gamma_D`.

## Main declarations

* `Papers.arxiv_2112_08985.delayExponent`, `Papers.arxiv_2112_08985.effectiveRateFromMoment`,
  `Papers.arxiv_2112_08985.expectedEffectiveRateMoment`,
  `Papers.arxiv_2112_08985.expectedEffectiveRate`,
  `Papers.arxiv_2112_08985.effectiveRateMomentIntegral`,
  `Papers.arxiv_2112_08985.effectiveRateIntegral`: delay-QoS exponent $A = \theta T B / \ln 2$,
  normalized effective rate functional $\mathcal{R} = -(1/A) \log_2 \mathcal{M}$, Bochner
  expectation $\mathbb{E}[(1 + \gamma_D)^{-A}]$, and density integral $\mathcal{M}$ (Eq. (9)).
* `Papers.arxiv_2112_08985.effectiveRateW`,
  `Papers.arxiv_2112_08985.effectiveRateMomentClosedForm`,
  `Papers.arxiv_2112_08985.effectiveRateClosedForm`,
  `Papers.arxiv_2112_08985.effectiveRateMomentIntegral_eq_meijerG_integral`,
  `Papers.arxiv_2112_08985.effectiveRateMomentIntegral_eq_closedForm`,
  `Papers.arxiv_2112_08985.effectiveRateIntegral_eq_closedForm`,
  `Papers.arxiv_2112_08985.expectedEffectiveRate_eq_closedForm`,
  `Papers.arxiv_2112_08985.expectedEffectiveRate_quotient_eq_closedForm`,
  `Papers.arxiv_2112_08985.effectiveRateMomentClosedForm_pos`,
  `Papers.arxiv_2112_08985.effectiveRateMomentClosedForm_lt_one`,
  `Papers.arxiv_2112_08985.effectiveRateClosedForm_pos`: Proposition 2 (Eq. (10)
   and Eq. (12) ) proving the exact closed-form
  Meijer-$G_{2,4}^{3,2}$ expression for the effective rate under location and phase uncertainty
  for $0 \le R_1 < R_2$, its probabilistic realization under $\gamma_D = \bar{\gamma} X / Y$,
  and $0 < \mathcal{M} < 1$, $0 < \mathcal{R}$.
* `Papers.arxiv_2112_08985.effectiveRatePhaseErrorMomentIntegral`,
  `Papers.arxiv_2112_08985.effectiveRatePhaseErrorIntegral`,
  `Papers.arxiv_2112_08985.effectiveRatePhaseErrorMomentClosedForm`,
  `Papers.arxiv_2112_08985.effectiveRatePhaseErrorClosedForm`,
  `Papers.arxiv_2112_08985.effectiveRatePhaseErrorMomentIntegral_eq_closedForm`,
  `Papers.arxiv_2112_08985.effectiveRatePhaseErrorIntegral_eq_closedForm`,
  `Papers.arxiv_2112_08985.expectedEffectiveRate_fixedDistance_eq_closedForm`,
  `Papers.arxiv_2112_08985.effectiveRatePhaseErrorClosedForm_pos`: Remark 1 (Eq. (13)
  ) proving the exact closed-form Meijer-$G_{1,3}^{3,1}$ expression for the
  effective rate under phase estimation error alone.

## Source correspondence

* `ER_RIS_WCNC.tex`:
  - Section III, Eq. (9) (lines 160–165): `Papers.arxiv_2112_08985.delayExponent`,
    `Papers.arxiv_2112_08985.effectiveRateFromMoment`,
    `Papers.arxiv_2112_08985.expectedEffectiveRateMoment`,
    `Papers.arxiv_2112_08985.expectedEffectiveRate`,
    `Papers.arxiv_2112_08985.effectiveRateMomentIntegral`,
    `Papers.arxiv_2112_08985.effectiveRateIntegral`.
  - Section III, Proposition 2, Eq. (10) (lines 167–183) and Eq. (12)
    (lines 196–212): `Papers.arxiv_2112_08985.effectiveRateW`,
    `Papers.arxiv_2112_08985.effectiveRateMomentClosedForm`,
    `Papers.arxiv_2112_08985.effectiveRateClosedForm`,
    `Papers.arxiv_2112_08985.effectiveRateMomentIntegral_eq_meijerG_integral`,
    `Papers.arxiv_2112_08985.effectiveRateMomentIntegral_eq_closedForm`,
    `Papers.arxiv_2112_08985.effectiveRateIntegral_eq_closedForm`,
    `Papers.arxiv_2112_08985.expectedEffectiveRate_eq_closedForm`,
    `Papers.arxiv_2112_08985.effectiveRateClosedForm_pos`.
  - Section III, Remark 1, Eq. (13) (lines 213–228, where `L-1.0,A-1` in
    the lower parameter list of $G_{1,3}^{3,1}$ denotes the three parameters $L-1, 0, A-1$):
    `Papers.arxiv_2112_08985.effectiveRatePhaseErrorMomentClosedForm`,
    `Papers.arxiv_2112_08985.effectiveRatePhaseErrorClosedForm`,
    `Papers.arxiv_2112_08985.effectiveRatePhaseErrorMomentIntegral_eq_closedForm`,
    `Papers.arxiv_2112_08985.effectiveRatePhaseErrorIntegral_eq_closedForm`,
    `Papers.arxiv_2112_08985.expectedEffectiveRate_fixedDistance_eq_closedForm`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Remark 2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped Topology Real

namespace Papers.arxiv_2112_08985

/-! ### 1. Normalized Effective Rate, Delay-QoS Exponent, and Bochner Expectation -/

/-- Delay-QoS exponent $A = \frac{\theta T B}{\ln 2}$, where $\theta$ is the asymptotic buffer
occupancy decay rate, $T$ is the block length, and $B$ is the system bandwidth. -/
def delayExponent (θ T B : ℝ) : ℝ :=
  θ * T * B / Real.log 2

@[simp, grind =]
theorem delayExponent_def (θ T B : ℝ) :
    delayExponent θ T B = θ * T * B / Real.log 2 := by rfl

/-- Strict positivity of `delayExponent` for $\theta > 0$, $T > 0$, and $B > 0$. -/
theorem delayExponent_pos {θ T B : ℝ} (hθ : 0 < θ) (hT : 0 < T) (hB : 0 < B) :
    0 < delayExponent θ T B :=
  div_pos (mul_pos (mul_pos hθ hT) hB) (Real.log_pos one_lt_two)

/-- Strict monotonicity of $\theta \mapsto A(\theta, T, B)$ for $T > 0$ and $B > 0$. -/
theorem delayExponent_strictMono_left {T B : ℝ} (hT : 0 < T) (hB : 0 < B) :
    StrictMono (fun θ : ℝ ↦ delayExponent θ T B) := by
  intro θ₁ θ₂ hθ
  dsimp only
  rw [delayExponent_def, delayExponent_def]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hθ hT) hB)
    (Real.log_pos one_lt_two)

/-- Normalized effective rate functional $\mathcal{R} = -\frac{1}{A} \log_2 \mathcal{M}$
(in bit/s/Hz) for delay exponent $A$ and moment $\mathcal{M} = \mathbb{E}[(1 + \gamma_D)^{-A}]$. -/
def effectiveRateFromMoment (A M : ℝ) : ℝ :=
  -(1 / A) * Real.logb 2 M

@[simp, grind =]
theorem effectiveRateFromMoment_def (A M : ℝ) :
    effectiveRateFromMoment A M = -(1 / A) * Real.logb 2 M := by rfl

/-- Strict positivity of `effectiveRateFromMoment A M` when $0 < A$ and $0 < M < 1$. -/
theorem effectiveRateFromMoment_pos {A M : ℝ} (hA : 0 < A) (hM0 : 0 < M) (hM1 : M < 1) :
    0 < effectiveRateFromMoment A M := by
  rw [effectiveRateFromMoment_def, neg_mul, neg_pos]
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr hA) (Real.logb_neg one_lt_two hM0 hM1)

/-- Bochner expectation moment $\mathcal{M} = \mathbb{E}_P[(1 + \gamma_D)^{-A}]$ (Eq. (9)) for an
arbitrary probability space `(Ω, P)` and random SNR `γD : Ω → ℝ`. -/
def expectedEffectiveRateMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γD : Ω → ℝ) (A : ℝ) : ℝ :=
  ∫ ω, (1 + γD ω) ^ (-A) ∂P

theorem expectedEffectiveRateMoment_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γD : Ω → ℝ) (A : ℝ) :
    expectedEffectiveRateMoment P γD A = ∫ ω, (1 + γD ω) ^ (-A) ∂P := by rfl

/-- Normalized effective rate $\mathcal{R} = -\frac{1}{A} \log_2 \mathbb{E}_P[(1 + \gamma_D)^{-A}]$
(Eq. (9)) computed directly from the Bochner expectation moment. -/
def expectedEffectiveRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γD : Ω → ℝ)
    (A : ℝ) : ℝ :=
  effectiveRateFromMoment A (expectedEffectiveRateMoment P γD A)

theorem expectedEffectiveRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γD : Ω → ℝ)
    (A : ℝ) :
    expectedEffectiveRate P γD A =
      effectiveRateFromMoment A (expectedEffectiveRateMoment P γD A) := by rfl

/-- Expected moment integral $\mathcal{M} = \int_0^\infty (1 + \gamma)^{-A} f_D(\gamma) \, d\gamma$
under location and phase estimation uncertainty. -/
def effectiveRateMomentIntegral (A L δ γBar R₁ R₂ : ℝ) : ℝ :=
  ∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * destinationSNRPDF L δ γBar R₁ R₂ γ

theorem effectiveRateMomentIntegral_def (A L δ γBar R₁ R₂ : ℝ) :
    effectiveRateMomentIntegral A L δ γBar R₁ R₂ =
      ∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * destinationSNRPDF L δ γBar R₁ R₂ γ := by rfl

/-- Expected normalized effective rate $\mathcal{R} = -\frac{1}{A} \log_2 \mathcal{M}$ defined via
the expectation integral `effectiveRateMomentIntegral`. -/
def effectiveRateIntegral (A L δ γBar R₁ R₂ : ℝ) : ℝ :=
  effectiveRateFromMoment A (effectiveRateMomentIntegral A L δ γBar R₁ R₂)

theorem effectiveRateIntegral_def (A L δ γBar R₁ R₂ : ℝ) :
    effectiveRateIntegral A L δ γBar R₁ R₂ =
      effectiveRateFromMoment A (effectiveRateMomentIntegral A L δ γBar R₁ R₂) := by rfl

/-- Bridge from Bochner expectation `expectedEffectiveRateMoment P γD A` to the density integral
`effectiveRateMomentIntegral A L δ γBar R₁ R₂` when `γD` follows the destination SNR law. -/
theorem expectedEffectiveRateMoment_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γD : Ω → ℝ} {A L δ γBar R₁ R₂ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar)
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hγD : HasLaw γD
      (volume.withDensity fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ)) P) :
    expectedEffectiveRateMoment P γD A = effectiveRateMomentIntegral A L δ γBar R₁ R₂ := by
  have hmeas_g : Measurable fun γ : ℝ ↦ (1 + γ) ^ (-A) := by fun_prop
  have hnn : 0 ≤ᵐ[volume] destinationSNRPDF L δ γBar R₁ R₂ :=
    ae_of_all _ fun _ ↦ destinationSNRPDF_nonneg hL hδ hγBar hR₁ hR _
  have hind_eq : (Ioi (0 : ℝ)).indicator (fun γ : ℝ ↦ (1 + γ) ^ (-A) *
        destinationSNRPDF L δ γBar R₁ R₂ γ) =
      fun γ : ℝ ↦ (1 + γ) ^ (-A) * destinationSNRPDF L δ γBar R₁ R₂ γ := by
    ext γ
    by_cases hγ : 0 < γ
    · rw [Set.indicator_of_mem hγ]
    · rw [Set.indicator_of_notMem hγ, destinationSNRPDF_of_nonpos (not_lt.mp hγ), mul_zero]
  rw [expectedEffectiveRateMoment_def, ← integral_map hγD.aemeasurable hmeas_g.aestronglyMeasurable,
    hγD.map_eq,
    integral_withDensity_ofReal (measurable_destinationSNRPDF L δ γBar R₁ R₂).aemeasurable hnn,
    effectiveRateMomentIntegral_def, ← integral_indicator measurableSet_Ioi, hind_eq]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-! ### 2. Proposition 2: Closed-Form Effective Rate under Location and Phase Uncertainty -/

/-- Auxiliary Meijer-$G_{2,4}^{3,2}$ difference $\mathcal{W}$ in Proposition 2:
$$\mathcal{W} = R_2^{2+\delta} G_{2,4}^{3,2}\left(\frac{R_2^\delta}{4\bar{\gamma}} \,\middle|\,
    \begin{smallmatrix}-2/\delta, 0\\ L-1, 0, A-1, -1-2/\delta\end{smallmatrix}\right)
  - R_1^{2+\delta} G_{2,4}^{3,2}\left(\frac{R_1^\delta}{4\bar{\gamma}} \,\middle|\,
    \begin{smallmatrix}-2/\delta, 0\\ L-1, 0, A-1, -1-2/\delta\end{smallmatrix}\right).$$ -/
def effectiveRateW (A L δ γBar R₁ R₂ : ℝ) : ℝ :=
  R₂ ^ (2 + δ) * meijerG2432 (1 + 2 / δ) A (L - 1) 0 (R₂ ^ δ / (4 * γBar)) -
    R₁ ^ (2 + δ) * meijerG2432 (1 + 2 / δ) A (L - 1) 0 (R₁ ^ δ / (4 * γBar))

theorem effectiveRateW_def (A L δ γBar R₁ R₂ : ℝ) :
    effectiveRateW A L δ γBar R₁ R₂ =
      R₂ ^ (2 + δ) * meijerG2432 (1 + 2 / δ) A (L - 1) 0 (R₂ ^ δ / (4 * γBar)) -
        R₁ ^ (2 + δ) * meijerG2432 (1 + 2 / δ) A (L - 1) 0 (R₁ ^ δ / (4 * γBar)) := by rfl

/-- Closed-form Meijer-$G_{2,4}^{3,2}$ expression for the moment
$\mathcal{M} = \frac{\mathcal{W}}{2\delta \bar{\gamma} \Gamma(L) \Gamma(A) (R_2^2 - R_1^2)}$. -/
def effectiveRateMomentClosedForm (A L δ γBar R₁ R₂ : ℝ) : ℝ :=
  effectiveRateW A L δ γBar R₁ R₂ /
    (2 * δ * γBar * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - R₁ ^ 2))

theorem effectiveRateMomentClosedForm_def (A L δ γBar R₁ R₂ : ℝ) :
    effectiveRateMomentClosedForm A L δ γBar R₁ R₂ =
      effectiveRateW A L δ γBar R₁ R₂ /
        (2 * δ * γBar * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - R₁ ^ 2)) := by rfl

/-- Closed-form Meijer-$G_{2,4}^{3,2}$ expression for the normalized effective rate $\mathcal{R}$
under location and phase estimation uncertainty (Proposition 2):
$$\mathcal{R} = -\frac{1}{A} \log_2 \left[
  \frac{\mathcal{W}}{2\delta \bar{\gamma} \Gamma(L) \Gamma(A) (R_2^2 - R_1^2)} \right].$$ -/
def effectiveRateClosedForm (A L δ γBar R₁ R₂ : ℝ) : ℝ :=
  effectiveRateFromMoment A (effectiveRateMomentClosedForm A L δ γBar R₁ R₂)

theorem effectiveRateClosedForm_def (A L δ γBar R₁ R₂ : ℝ) :
    effectiveRateClosedForm A L δ γBar R₁ R₂ =
      effectiveRateFromMoment A (effectiveRateMomentClosedForm A L δ γBar R₁ R₂) := by rfl

/-- Intermediate Meijer-$G$ integral representation of $\mathcal{M}$ in the proof of Proposition 2
(Eq. (12) ): for $0 < A$,
$$\mathcal{M} = \frac{1}{2\delta \bar{\gamma} \Gamma(L) \Gamma(A) (R_2^2 - R_1^2)}
  \int_0^\infty G_{1,1}^{1,1}\left(\gamma \,\middle|\,
    \begin{smallmatrix}1-A\\ 0\end{smallmatrix}\right)
  \left[ R_2^{2+\delta} G_{1,3}^{2,1}\left(\frac{R_2^\delta \gamma}{4\bar{\gamma}}\right)
    - R_1^{2+\delta} G_{1,3}^{2,1}\left(\frac{R_1^\delta \gamma}{4\bar{\gamma}}\right) \right]
  d\gamma.$$ -/
theorem effectiveRateMomentIntegral_eq_meijerG_integral {A : ℝ} (hA : 0 < A)
    (L δ γBar R₁ R₂ : ℝ) :
    effectiveRateMomentIntegral A L δ γBar R₁ R₂ =
      (1 / (2 * δ * γBar * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - R₁ ^ 2))) *
        ∫ γ in Ioi (0 : ℝ), meijerG1111 A γ *
          (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₂ ^ δ * γ / (4 * γBar)) -
            R₁ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₁ ^ δ * γ / (4 * γBar))) := by
  rw [effectiveRateMomentIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
  rw [one_add_rpow_neg_eq_meijerG1111 hA hγ, destinationSNRPDF_of_pos hγ]
  have hconst : (1 / Real.Gamma A) * (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) =
      1 / (2 * δ * γBar * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - R₁ ^ 2)) := by
    rw [one_div_mul_one_div]; congr 1; ring
  calc 1 / Real.Gamma A * meijerG1111 A γ *
        (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) *
          (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₂ ^ δ * γ / (4 * γBar)) -
            R₁ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₁ ^ δ * γ / (4 * γBar))))
      = ((1 / Real.Gamma A) * (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)))) *
          (meijerG1111 A γ *
            (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₂ ^ δ * γ / (4 * γBar)) -
              R₁ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₁ ^ δ * γ / (4 * γBar)))) := by
        ring
    _ = 1 / (2 * δ * γBar * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - R₁ ^ 2)) *
          (meijerG1111 A γ *
            (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₂ ^ δ * γ / (4 * γBar)) -
              R₁ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₁ ^ δ * γ / (4 * γBar)))) := by
        rw [hconst]

/-- Exact evaluation of the expected moment integral $\mathcal{M} = \mathbb{E}[(1 + \gamma_D)^{-A}]$
in closed form in terms of Meijer's $G_{2,4}^{3,2}$ for $0 < A$, $0 < L$, $0 < \delta$,
$0 < \bar{\gamma}$, and $0 \le R_1 < R_2$. -/
theorem effectiveRateMomentIntegral_eq_closedForm {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    effectiveRateMomentIntegral A L δ γBar R₁ R₂ =
      effectiveRateMomentClosedForm A L δ γBar R₁ R₂ := by
  have hR₂ : 0 < R₂ := hR₁.trans_lt hR
  have hw₂ : 0 < R₂ ^ δ / (4 * γBar) :=
    div_pos (Real.rpow_pos_of_pos hR₂ δ) (mul_pos (by norm_num) hγBar)
  have h1 : -(L - 1) < (1 : ℝ) := by linarith
  have h2 : -(0 : ℝ) < (1 : ℝ) := by norm_num
  have hα : (1 : ℝ) < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  have hmin1 : -(L - 1) < min (1 + 2 / δ) 1 := lt_min (h1.trans hα) h1
  have hmin2 : -(0 : ℝ) < min (1 + 2 / δ) 1 := lt_min (h2.trans hα) h2
  have hAα : 1 - A < 1 + 2 / δ := by linarith
  rw [effectiveRateMomentIntegral_eq_meijerG_integral hA,
    effectiveRateMomentClosedForm_def, effectiveRateW_def]
  rcases eq_or_lt_of_le hR₁ with rfl | hR₁pos
  · have hcongr : (∫ γ in Ioi (0 : ℝ), meijerG1111 A γ *
          (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₂ ^ δ * γ / (4 * γBar)) -
            (0 : ℝ) ^ (2 + δ) *
              meijerG1321 (1 + 2 / δ) (L - 1) 0 ((0 : ℝ) ^ δ * γ / (4 * γBar)))) =
        ∫ γ in Ioi (0 : ℝ), R₂ ^ (2 + δ) * (meijerG1111 A γ *
          meijerG1321 (1 + 2 / δ) (L - 1) 0 ((R₂ ^ δ / (4 * γBar)) * γ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
      rw [Real.zero_rpow (by positivity), zero_mul, sub_zero,
        show R₂ ^ δ * γ / (4 * γBar) = (R₂ ^ δ / (4 * γBar)) * γ by ring]
      ring
    rw [hcongr, integral_const_mul, ← meijerG2432_of_pos hA hmin1 hmin2 hAα hw₂,
      Real.zero_rpow (by positivity), zero_mul, sub_zero, one_div_mul_eq_div]
  · have hw₁ : 0 < R₁ ^ δ / (4 * γBar) :=
      div_pos (Real.rpow_pos_of_pos hR₁pos δ) (mul_pos (by norm_num) hγBar)
    have hint_mg : ∀ {w : ℝ}, 0 < w →
        IntegrableOn (fun γ : ℝ ↦ meijerG1111 A γ *
          meijerG1321 (1 + 2 / δ) (L - 1) 0 (w * γ)) (Ioi 0) := by
      intro w hw
      have hsub : (fun x : ℝ ↦ w * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext z; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨γ, hγ, hγz⟩ ↦ hγz ▸ mul_pos hw hγ,
          fun hz ↦ ⟨z / w, div_pos hz hw, mul_div_cancel₀ z hw.ne'⟩⟩
      have hderiv : ∀ x : ℝ, HasDerivWithinAt (fun t : ℝ ↦ w * t) w (Ioi 0) x := fun x ↦
        (((hasDerivAt_id x).const_mul w).congr_deriv (by ring)).hasDerivWithinAt
      have hinj : InjOn (fun t : ℝ ↦ w * t) (Ioi 0) := fun _ _ _ _ h ↦ mul_left_cancel₀ hw.ne' h
      have hint_z : IntegrableOn (meijerG1321 (1 + 2 / δ) (L - 1) 0) (Ioi 0) :=
        IntegrableOn.congr_fun (integrableOn_rpow_mul_meijerG1321 h1 h2 hα)
          (fun z _ ↦ by rw [sub_self, Real.rpow_zero, one_mul]) measurableSet_Ioi
      have hint_w : IntegrableOn
          (fun γ : ℝ ↦ |w| • meijerG1321 (1 + 2 / δ) (L - 1) 0 (w * γ)) (Ioi 0) := by
        rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
          (fun x _ ↦ hderiv x) hinj, hsub]
        exact hint_z
      have hint_unscaled :
          IntegrableOn (fun γ : ℝ ↦ meijerG1321 (1 + 2 / δ) (L - 1) 0 (w * γ)) (Ioi 0) :=
        IntegrableOn.congr_fun (hint_w.const_mul w⁻¹)
          (fun γ _ ↦ by rw [smul_eq_mul, abs_of_pos hw, inv_mul_cancel_left₀ hw.ne'])
          measurableSet_Ioi
      refine (hint_unscaled.const_mul (Real.Gamma A)).mono'
        ((by fun_prop : Measurable fun γ : ℝ ↦ meijerG1111 A γ *
          meijerG1321 (1 + 2 / δ) (L - 1) 0 (w * γ)).aestronglyMeasurable) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with γ (hγ : 0 < γ)
      have hmg1_nn := meijerG1321_nonneg (1 + 2 / δ) (L - 1) 0 (w * γ)
      have hmg11_nn : 0 ≤ meijerG1111 A γ := meijerG1111_nonneg A γ
      rw [Real.norm_of_nonneg (mul_nonneg hmg11_nn hmg1_nn), meijerG1111_of_pos hA hγ]
      have hle : (1 + γ) ^ (-A) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hA.le)
      calc Real.Gamma A * (1 + γ) ^ (-A) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (w * γ)
          ≤ Real.Gamma A * 1 * meijerG1321 (1 + 2 / δ) (L - 1) 0 (w * γ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle (Real.Gamma_pos_of_pos hA).le) hmg1_nn
        _ = Real.Gamma A * meijerG1321 (1 + 2 / δ) (L - 1) 0 (w * γ) := by ring
    have hint₁ := (hint_mg hw₁).const_mul (R₁ ^ (2 + δ))
    have hint₂ := (hint_mg hw₂).const_mul (R₂ ^ (2 + δ))
    have hcongr : (∫ γ in Ioi (0 : ℝ), meijerG1111 A γ *
          (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₂ ^ δ * γ / (4 * γBar)) -
            R₁ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₁ ^ δ * γ / (4 * γBar)))) =
        ∫ γ in Ioi (0 : ℝ),
          (R₂ ^ (2 + δ) * (meijerG1111 A γ *
              meijerG1321 (1 + 2 / δ) (L - 1) 0 ((R₂ ^ δ / (4 * γBar)) * γ)) -
            R₁ ^ (2 + δ) * (meijerG1111 A γ *
              meijerG1321 (1 + 2 / δ) (L - 1) 0 ((R₁ ^ δ / (4 * γBar)) * γ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
      rw [show R₂ ^ δ * γ / (4 * γBar) = (R₂ ^ δ / (4 * γBar)) * γ by ring,
        show R₁ ^ δ * γ / (4 * γBar) = (R₁ ^ δ / (4 * γBar)) * γ by ring]
      ring
    rw [hcongr, integral_sub hint₂ hint₁, integral_const_mul, integral_const_mul,
      ← meijerG2432_of_pos hA hmin1 hmin2 hAα hw₂,
      ← meijerG2432_of_pos hA hmin1 hmin2 hAα hw₁, one_div_mul_eq_div]

/-- Exact equivalence between the integral-defined effective rate `effectiveRateIntegral` and the
closed-form Meijer-$G_{2,4}^{3,2}$ expression `effectiveRateClosedForm` (Proposition 2, Eq. (10)
) for $0 < A$, $0 < L$, $0 < \delta$, $0 < \bar{\gamma}$, and
$0 \le R_1 < R_2$. -/
theorem effectiveRateIntegral_eq_closedForm {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    effectiveRateIntegral A L δ γBar R₁ R₂ = effectiveRateClosedForm A L δ γBar R₁ R₂ := by
  rw [effectiveRateIntegral_def, effectiveRateClosedForm_def,
    effectiveRateMomentIntegral_eq_closedForm hA hL hδ hγBar hR₁ hR]

/-- Closed-form evaluation of the Bochner expectation moment `expectedEffectiveRateMoment P γD A`
when `γD` follows the destination SNR law (Eq. (9)–(10)). -/
theorem expectedEffectiveRateMoment_eq_closedForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γD : Ω → ℝ} {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar)
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hγD : HasLaw γD
      (volume.withDensity fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ)) P) :
    expectedEffectiveRateMoment P γD A = effectiveRateMomentClosedForm A L δ γBar R₁ R₂ := by
  rw [expectedEffectiveRateMoment_eq_integral hL hδ hγBar hR₁ hR hγD,
    effectiveRateMomentIntegral_eq_closedForm hA hL hδ hγBar hR₁ hR]

/-- Closed-form evaluation of `expectedEffectiveRate P γD A` when `γD` follows the destination SNR
law (Proposition 2, Eq. (9)–(10)). -/
theorem expectedEffectiveRate_eq_closedForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γD : Ω → ℝ} {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar)
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hγD : HasLaw γD
      (volume.withDensity fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ)) P) :
    expectedEffectiveRate P γD A = effectiveRateClosedForm A L δ γBar R₁ R₂ := by
  rw [expectedEffectiveRate_def, effectiveRateClosedForm_def,
    expectedEffectiveRateMoment_eq_closedForm hA hL hδ hγBar hR₁ hR hγD]

/-- End-to-end network effective rate evaluation directly from independent cascaded fading gain `X`
and second-hop path loss `Y` (`γ_D = γBar * X / Y`). -/
theorem expectedEffectiveRate_quotient_eq_closedForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hX : HasLaw X (cascadedGainMeasure L) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) P)
    (hind : IndepFun X Y P) :
    expectedEffectiveRate P (fun ω ↦ γBar * (X ω / Y ω)) A =
      effectiveRateClosedForm A L δ γBar R₁ R₂ :=
  expectedEffectiveRate_eq_closedForm hA hL hδ hγBar hR₁ hR
    (hasLaw_instantaneousSNR hL hδ hγBar hR₁ hR hX hY hind)

/-- Integrability of $\gamma \mapsto (1 + \gamma)^{-A} f_D(\gamma)$ on $(0, \infty)$ for $0 < A$,
$0 < L$, $0 < \delta$, $0 < \bar{\gamma}$, and $0 \le R_1 < R_2$. -/
theorem integrableOn_one_add_rpow_mul_destinationSNRPDF {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    IntegrableOn (fun γ : ℝ ↦ (1 + γ) ^ (-A) * destinationSNRPDF L δ γBar R₁ R₂ γ) (Ioi 0) := by
  refine (integrableOn_destinationSNRPDF hL hδ hγBar hR₁ hR).mono'
    ((by fun_prop : Measurable fun γ : ℝ ↦
      (1 + γ) ^ (-A) * destinationSNRPDF L δ γBar R₁ R₂ γ).aestronglyMeasurable) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with γ (hγ : 0 < γ)
  have hpdf_nn := destinationSNRPDF_nonneg hL hδ hγBar hR₁ hR γ
  have hrpow_nn : 0 ≤ (1 + γ) ^ (-A) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (mul_nonneg hrpow_nn hpdf_nn)]
  have hle : (1 + γ) ^ (-A) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hA.le)
  calc (1 + γ) ^ (-A) * destinationSNRPDF L δ γBar R₁ R₂ γ
      ≤ 1 * destinationSNRPDF L δ γBar R₁ R₂ γ := mul_le_mul_of_nonneg_right hle hpdf_nn
    _ = destinationSNRPDF L δ γBar R₁ R₂ γ := one_mul _

/-- Strict positivity of the closed-form moment $\mathcal{M}_{\mathrm{cf}} > 0$ for $0 < A$,
$0 < L$, $0 < \delta$, $0 < \bar{\gamma}$, and $0 \le R_1 < R_2$. -/
theorem effectiveRateMomentClosedForm_pos {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    0 < effectiveRateMomentClosedForm A L δ γBar R₁ R₂ := by
  rw [← effectiveRateMomentIntegral_eq_closedForm hA hL hδ hγBar hR₁ hR,
    effectiveRateMomentIntegral_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support
        (fun γ : ℝ ↦ (1 + γ) ^ (-A) * destinationSNRPDF L δ γBar R₁ R₂ γ) := by
      intro γ (hγ : 0 < γ)
      exact (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
        (destinationSNRPDF_pos hL hδ hγBar hR₁ hR hγ)).ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]
    exact ENNReal.coe_lt_top
  · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (destinationSNRPDF_nonneg hL hδ hγBar hR₁ hR γ)
  · exact integrableOn_one_add_rpow_mul_destinationSNRPDF hA hL hδ hγBar hR₁ hR

/-- Strict positivity of $\mathcal{W} > 0$ in Proposition 2 for $0 < A$, $0 < L$, $0 < \delta$,
$0 < \bar{\gamma}$, and $0 \le R_1 < R_2$. -/
theorem effectiveRateW_pos {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    0 < effectiveRateW A L δ γBar R₁ R₂ := by
  have hM := effectiveRateMomentClosedForm_pos hA hL hδ hγBar hR₁ hR
  rw [effectiveRateMomentClosedForm_def] at hM
  have hsq : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have hden : 0 < 2 * δ * γBar * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - R₁ ^ 2) :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hδ) hγBar)
      (Real.Gamma_pos_of_pos hL)) (Real.Gamma_pos_of_pos hA)) hsq
  exact (div_pos_iff_of_pos_right hden).mp hM

/-- Strict upper bound $\mathcal{M}_{\mathrm{cf}} < 1$ for $0 < A$, $0 < L$, $0 < \delta$,
$0 < \bar{\gamma}$, and $0 \le R_1 < R_2$. -/
theorem effectiveRateMomentClosedForm_lt_one {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    effectiveRateMomentClosedForm A L δ γBar R₁ R₂ < 1 := by
  rw [← effectiveRateMomentIntegral_eq_closedForm hA hL hδ hγBar hR₁ hR,
    effectiveRateMomentIntegral_def]
  conv_rhs => rw [← integral_destinationSNRPDF hL hδ hγBar hR₁ hR]
  rw [← sub_pos,
    ← integral_sub (integrableOn_destinationSNRPDF hL hδ hγBar hR₁ hR)
      (integrableOn_one_add_rpow_mul_destinationSNRPDF hA hL hδ hγBar hR₁ hR),
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support
        (fun γ : ℝ ↦ destinationSNRPDF L δ γBar R₁ R₂ γ -
          (1 + γ) ^ (-A) * destinationSNRPDF L δ γBar R₁ R₂ γ) := by
      intro γ (hγ : 0 < γ)
      have hlt : (1 + γ) ^ (-A) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hA)
      have hpdf := destinationSNRPDF_pos hL hδ hγBar hR₁ hR hγ
      have hdiff : 0 < (1 - (1 + γ) ^ (-A)) * destinationSNRPDF L δ γBar R₁ R₂ γ :=
        mul_pos (sub_pos.mpr hlt) hpdf
      rw [sub_mul, one_mul] at hdiff
      exact hdiff.ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]
    exact ENNReal.coe_lt_top
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦ ?_
    have hle : (1 + γ) ^ (-A) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hA.le)
    have hpdf := destinationSNRPDF_nonneg hL hδ hγBar hR₁ hR γ
    have hdiff : 0 ≤ (1 - (1 + γ) ^ (-A)) * destinationSNRPDF L δ γBar R₁ R₂ γ :=
      mul_nonneg (sub_nonneg.mpr hle) hpdf
    rw [sub_mul, one_mul] at hdiff
    exact hdiff
  · exact (integrableOn_destinationSNRPDF hL hδ hγBar hR₁ hR).sub
      (integrableOn_one_add_rpow_mul_destinationSNRPDF hA hL hδ hγBar hR₁ hR)

/-- Strict positivity of the closed-form effective rate $\mathcal{R} > 0$ under location and phase
estimation uncertainty for $0 < A$, $0 < L$, $0 < \delta$, $0 < \bar{\gamma}$, and
$0 \le R_1 < R_2$. -/
theorem effectiveRateClosedForm_pos {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    0 < effectiveRateClosedForm A L δ γBar R₁ R₂ :=
  effectiveRateFromMoment_pos hA
    (effectiveRateMomentClosedForm_pos hA hL hδ hγBar hR₁ hR)
    (effectiveRateMomentClosedForm_lt_one hA hL hδ hγBar hR₁ hR)

/-! ### 3. Remark 1: Effective Rate with Phase Estimation Error Alone -/

/-- Expected moment integral $\mathcal{M}_{\mathrm{err}} = \int_0^\infty (1 + \gamma)^{-A}
f_D(\gamma) \, d\gamma$ under phase estimation error alone with fixed distances. -/
def effectiveRatePhaseErrorMomentIntegral (A L γBar : ℝ) : ℝ :=
  ∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * fixedDistanceSNRPDF L γBar γ

theorem effectiveRatePhaseErrorMomentIntegral_def (A L γBar : ℝ) :
    effectiveRatePhaseErrorMomentIntegral A L γBar =
      ∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * fixedDistanceSNRPDF L γBar γ := by rfl

/-- Expected effective rate under phase estimation error alone defined via the expectation integral
`effectiveRatePhaseErrorMomentIntegral`. -/
def effectiveRatePhaseErrorIntegral (A L γBar : ℝ) : ℝ :=
  effectiveRateFromMoment A (effectiveRatePhaseErrorMomentIntegral A L γBar)

theorem effectiveRatePhaseErrorIntegral_def (A L γBar : ℝ) :
    effectiveRatePhaseErrorIntegral A L γBar =
      effectiveRateFromMoment A (effectiveRatePhaseErrorMomentIntegral A L γBar) := by rfl

/-- Closed-form Meijer-$G_{1,3}^{3,1}$ expression for the moment under phase estimation error alone
(Remark 1, Eq. (13) ):
$$\mathcal{M}_{\mathrm{err}} = \frac{1}{4\bar{\gamma} \Gamma(A) \Gamma(L)}
  G_{1,3}^{3,1}\left(\frac{1}{4\bar{\gamma}} \,\middle|\,
    \begin{smallmatrix}0\\ L-1, 0, A-1\end{smallmatrix}\right).$$ -/
def effectiveRatePhaseErrorMomentClosedForm (A L γBar : ℝ) : ℝ :=
  (1 / (4 * γBar * Real.Gamma A * Real.Gamma L)) * meijerG1331 A (L - 1) 0 (1 / (4 * γBar))

theorem effectiveRatePhaseErrorMomentClosedForm_def (A L γBar : ℝ) :
    effectiveRatePhaseErrorMomentClosedForm A L γBar =
      (1 / (4 * γBar * Real.Gamma A * Real.Gamma L)) * meijerG1331 A (L - 1) 0 (1 / (4 * γBar)) :=
  by rfl

/-- Closed-form Meijer-$G_{1,3}^{3,1}$ expression for the effective rate under phase estimation
error alone (Remark 1, Eq. (13) ):
$$\mathcal{R}_{\mathrm{err}} = -\frac{1}{A} \log_2 \left[
  \frac{1}{4\bar{\gamma} \Gamma(A) \Gamma(L)}
  G_{1,3}^{3,1}\left(\frac{1}{4\bar{\gamma}} \,\middle|\,
    \begin{smallmatrix}0\\ L-1, 0, A-1\end{smallmatrix}\right) \right].$$ -/
def effectiveRatePhaseErrorClosedForm (A L γBar : ℝ) : ℝ :=
  effectiveRateFromMoment A (effectiveRatePhaseErrorMomentClosedForm A L γBar)

theorem effectiveRatePhaseErrorClosedForm_def (A L γBar : ℝ) :
    effectiveRatePhaseErrorClosedForm A L γBar =
      effectiveRateFromMoment A (effectiveRatePhaseErrorMomentClosedForm A L γBar) := by rfl

/-- Exact evaluation of `effectiveRatePhaseErrorMomentIntegral` in closed form in terms of Meijer's
$G_{1,3}^{3,1}$ for $0 < A$, $0 < L$, and $0 < \bar{\gamma}$. -/
theorem effectiveRatePhaseErrorMomentIntegral_eq_closedForm {A L γBar : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hγBar : 0 < γBar) :
    effectiveRatePhaseErrorMomentIntegral A L γBar =
      effectiveRatePhaseErrorMomentClosedForm A L γBar := by
  have hw : 0 < 1 / (4 * γBar) := one_div_pos.mpr (mul_pos (by norm_num) hγBar)
  have h1 : -(L - 1) < (1 : ℝ) := by linarith
  have h2 : -(0 : ℝ) < (1 : ℝ) := by norm_num
  rw [effectiveRatePhaseErrorMomentIntegral_def, effectiveRatePhaseErrorMomentClosedForm_def]
  have hcongr : (∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * fixedDistanceSNRPDF L γBar γ) =
      (1 / (4 * γBar * Real.Gamma L)) *
        ∫ γ in Ioi (0 : ℝ), (1 + γ) ^ (-A) * meijerG0220 (L - 1) 0 ((1 / (4 * γBar)) * γ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    rw [fixedDistanceSNRPDF_eq_meijerG0220, show γ / (4 * γBar) = (1 / (4 * γBar)) * γ by ring]
    ring
  rw [hcongr, integral_one_add_rpow_mul_meijerG0220 hA h1 h2 hw, ← mul_assoc, one_div_mul_one_div]
  congr 2; ring

/-- Exact equivalence between the integral-defined effective rate `effectiveRatePhaseErrorIntegral`
and the closed-form Meijer-$G_{1,3}^{3,1}$ expression `effectiveRatePhaseErrorClosedForm`
(Remark 1, Eq. (13) ) for $0 < A$, $0 < L$, and $0 < \bar{\gamma}$. -/
theorem effectiveRatePhaseErrorIntegral_eq_closedForm {A L γBar : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hγBar : 0 < γBar) :
    effectiveRatePhaseErrorIntegral A L γBar = effectiveRatePhaseErrorClosedForm A L γBar := by
  rw [effectiveRatePhaseErrorIntegral_def, effectiveRatePhaseErrorClosedForm_def,
    effectiveRatePhaseErrorMomentIntegral_eq_closedForm hA hL hγBar]

/-- Closed-form evaluation of `expectedEffectiveRateMoment P γD A` under fixed-distance phase
error alone (Remark 1, Eq. (13)–(14)). -/
theorem expectedEffectiveRateMoment_fixedDistance_eq_closedForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γD : Ω → ℝ} {A L γBar : ℝ} (hA : 0 < A) (hL : 0 < L) (hγBar : 0 < γBar)
    (hγD : HasLaw γD
      (volume.withDensity fun γ ↦ ENNReal.ofReal (fixedDistanceSNRPDF L γBar γ)) P) :
    expectedEffectiveRateMoment P γD A = effectiveRatePhaseErrorMomentClosedForm A L γBar := by
  have hmeas_g : Measurable fun γ : ℝ ↦ (1 + γ) ^ (-A) := by fun_prop
  have hnn : 0 ≤ᵐ[volume] fixedDistanceSNRPDF L γBar :=
    ae_of_all _ fun _ ↦ fixedDistanceSNRPDF_nonneg hL hγBar _
  have hind_eq : (Ioi (0 : ℝ)).indicator (fun γ : ℝ ↦ (1 + γ) ^ (-A) *
        fixedDistanceSNRPDF L γBar γ) =
      fun γ : ℝ ↦ (1 + γ) ^ (-A) * fixedDistanceSNRPDF L γBar γ := by
    ext γ
    by_cases hγ : 0 < γ
    · rw [Set.indicator_of_mem hγ]
    · have hγ0 : γ / γBar ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hγ) hγBar.le
      rw [Set.indicator_of_notMem hγ, fixedDistanceSNRPDF_def, cascadedGainPDF_of_nonpos hγ0,
        mul_zero, mul_zero]
  rw [expectedEffectiveRateMoment_def, ← integral_map hγD.aemeasurable hmeas_g.aestronglyMeasurable,
    hγD.map_eq,
    integral_withDensity_ofReal (measurable_fixedDistanceSNRPDF L γBar).aemeasurable hnn,
    ← effectiveRatePhaseErrorMomentIntegral_eq_closedForm hA hL hγBar,
    effectiveRatePhaseErrorMomentIntegral_def, ← integral_indicator measurableSet_Ioi, hind_eq]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Closed-form evaluation of `expectedEffectiveRate P γD A` under fixed-distance phase error
alone (Remark 1, Eq. (13)–(14)). -/
theorem expectedEffectiveRate_fixedDistance_eq_closedForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γD : Ω → ℝ} {A L γBar : ℝ} (hA : 0 < A) (hL : 0 < L) (hγBar : 0 < γBar)
    (hγD : HasLaw γD
      (volume.withDensity fun γ ↦ ENNReal.ofReal (fixedDistanceSNRPDF L γBar γ)) P) :
    expectedEffectiveRate P γD A = effectiveRatePhaseErrorClosedForm A L γBar := by
  rw [expectedEffectiveRate_def, effectiveRatePhaseErrorClosedForm_def,
    expectedEffectiveRateMoment_fixedDistance_eq_closedForm hA hL hγBar hγD]

/-- Direct evaluation of `expectedEffectiveRate P (fun ω ↦ γBar * X ω) A` from
`X ~ cascadedGainMeasure L` (Remark 1, Eq. (13)). -/
theorem expectedEffectiveRate_mul_eq_phaseErrorClosedForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {A L γBar : ℝ} (hA : 0 < A) (hL : 0 < L) (hγBar : 0 < γBar)
    (hX : HasLaw X (cascadedGainMeasure L) P) :
    expectedEffectiveRate P (fun ω ↦ γBar * X ω) A =
      effectiveRatePhaseErrorClosedForm A L γBar :=
  expectedEffectiveRate_fixedDistance_eq_closedForm hA hL hγBar (hasLaw_fixedDistanceSNR hγBar hX)

/-- Strict positivity of `effectiveRatePhaseErrorMomentClosedForm` for $0 < A$, $0 < L$, and
$0 < \bar{\gamma}$. -/
theorem effectiveRatePhaseErrorMomentClosedForm_pos {A L γBar : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hγBar : 0 < γBar) :
    0 < effectiveRatePhaseErrorMomentClosedForm A L γBar := by
  have hw : 0 < 1 / (4 * γBar) := one_div_pos.mpr (mul_pos (by norm_num) hγBar)
  have h1 : -(L - 1) < (1 : ℝ) := by linarith
  have h2 : -(0 : ℝ) < (1 : ℝ) := by norm_num
  rw [effectiveRatePhaseErrorMomentClosedForm_def]
  exact mul_pos
    (one_div_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hγBar)
      (Real.Gamma_pos_of_pos hA)) (Real.Gamma_pos_of_pos hL)))
    (meijerG1331_pos hA h1 h2 hw)

/-- Strict upper bound `effectiveRatePhaseErrorMomentClosedForm A L γBar < 1` for $0 < A$,
$0 < L$, and $0 < \bar{\gamma}$. -/
theorem effectiveRatePhaseErrorMomentClosedForm_lt_one {A L γBar : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hγBar : 0 < γBar) :
    effectiveRatePhaseErrorMomentClosedForm A L γBar < 1 := by
  have hmeas_rpow : Measurable (fun γ : ℝ ↦ (1 + γ) ^ (-A)) := by fun_prop
  have hint_prod : IntegrableOn
      (fun γ : ℝ ↦ (1 + γ) ^ (-A) * fixedDistanceSNRPDF L γBar γ) (Ioi 0) := by
    refine (integrableOn_fixedDistanceSNRPDF hL hγBar).mono'
      (hmeas_rpow.aestronglyMeasurable.mul
        (integrableOn_fixedDistanceSNRPDF hL hγBar).aestronglyMeasurable) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with γ (hγ : 0 < γ)
    have hpdf_nn := fixedDistanceSNRPDF_nonneg hL hγBar γ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hpdf_nn)]
    have hle : (1 + γ) ^ (-A) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hA.le)
    calc (1 + γ) ^ (-A) * fixedDistanceSNRPDF L γBar γ
        ≤ 1 * fixedDistanceSNRPDF L γBar γ := mul_le_mul_of_nonneg_right hle hpdf_nn
      _ = fixedDistanceSNRPDF L γBar γ := one_mul _
  rw [← effectiveRatePhaseErrorMomentIntegral_eq_closedForm hA hL hγBar,
    effectiveRatePhaseErrorMomentIntegral_def]
  conv_rhs => rw [← integral_fixedDistanceSNRPDF hL hγBar]
  rw [← sub_pos,
    ← integral_sub (integrableOn_fixedDistanceSNRPDF hL hγBar) hint_prod,
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support
        (fun γ : ℝ ↦ fixedDistanceSNRPDF L γBar γ -
          (1 + γ) ^ (-A) * fixedDistanceSNRPDF L γBar γ) := by
      intro γ (hγ : 0 < γ)
      have hlt : (1 + γ) ^ (-A) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hA)
      have hdiff : 0 < (1 - (1 + γ) ^ (-A)) * fixedDistanceSNRPDF L γBar γ :=
        mul_pos (sub_pos.mpr hlt) (fixedDistanceSNRPDF_pos hL hγBar hγ)
      rw [sub_mul, one_mul] at hdiff; exact hdiff.ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]; exact ENNReal.coe_lt_top
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦ ?_
    have hle : (1 + γ) ^ (-A) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hA.le)
    have hdiff : 0 ≤ (1 - (1 + γ) ^ (-A)) * fixedDistanceSNRPDF L γBar γ :=
      mul_nonneg (sub_nonneg.mpr hle) (fixedDistanceSNRPDF_nonneg hL hγBar γ)
    rw [sub_mul, one_mul] at hdiff
    exact hdiff
  · exact (integrableOn_fixedDistanceSNRPDF hL hγBar).sub hint_prod

/-- Strict positivity of `effectiveRatePhaseErrorClosedForm` for $0 < A$, $0 < L$, and
$0 < \bar{\gamma}$. -/
theorem effectiveRatePhaseErrorClosedForm_pos {A L γBar : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hγBar : 0 < γBar) :
    0 < effectiveRatePhaseErrorClosedForm A L γBar :=
  effectiveRateFromMoment_pos hA
    (effectiveRatePhaseErrorMomentClosedForm_pos hA hL hγBar)
    (effectiveRatePhaseErrorMomentClosedForm_lt_one hA hL hγBar)

end Papers.arxiv_2112_08985

end
