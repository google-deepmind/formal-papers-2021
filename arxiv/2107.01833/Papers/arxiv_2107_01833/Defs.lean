module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Queueing.SlottedBernoulli
public import TauCeti.Probability.MarkovChain.Stationary
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Kernel.Invariance

/-!
# Relay-Assisted Status Updating Systems: Parameters, Carriers, Sums, and Moments

This module formalizes the foundational system parameters, canonical countable Markov state-space
carriers, microscopic Bernoulli channel-outcome weights, bridges to `ProbabilityTheory.Kernel`
(`innovationKernel`, `Kernel.Invariant`, `TauCeti.Probability.markovChainLaw`), `PMF`, Bochner
expectation, and `ProbabilityTheory.variance`, together with finite geometric and
arithmetico-geometric summation identities and infinite power-series moment identities used across
all sections of `arXiv:2107.01833v2` under standard Lean axioms.

## Main declarations

* System parameters and positivity bounds:
  `delta`, `eta`, `delta₁`, `delta₃`, `denomSBP`, `delta_pos`, `delta_lt_one`, `eta_pos`,
  `delta₁_pos`, `delta₁_lt_one`, `denomSBP_pos`.
* Microscopic channel outcomes and canonical Markov state spaces:
  `channelOutcomeProb`, `channelOutcomeWeight`, `channelOutcomeWeightsValid`,
  `IsValidState1D`, `instDecidableIsValidState1D`, `State1D`, `IsValidState2D`,
  `instDecidableIsValidState2D`, `State2D`, `IsValidState3D`, `instDecidableIsValidState3D`,
  `State3D`.
* Canonical `PMF`, `Kernel.Invariant`, `markovChainLaw`, expectation, and variance bridges:
  `pmfOfWeights`, `invariant_innovationKernel_iff_tsum`,
  `invariant_innovationKernel_pmfOfWeights_iff`, `eq_toMeasure_pmfOfWeights_of_invariant`,
  `aoiPMFOfSeries`, `eq_map_pmfOfWeights_of_tsum_ite`,
  `aoiMean`, `aoiSecondMoment`, `aoiVariance`,
  `integral_aoiPMFOfSeries_eq_aoiMean`, `integral_sq_aoiPMFOfSeries_eq_aoiSecondMoment`,
  `variance_aoiPMFOfSeries_eq_aoiVariance`.
* Finite geometric, homogeneous convolution (distinct and resonant), and arithmetico-geometric sums:
  `sum_geom_Ico_one`, `sum_pow_mul_pow_range`, `sum_pow_mul_pow_range_eq`,
  `sum_mul_geom_Ico_one`, `sum_sub_one_mul_geom_Ico_two`, `sum_nat_Ico_one`, `sum_sub_Ico_one`.
* Infinite falling-factorial and power-series moment identities:
  `hasSum_descFactorial_pow_sub`, `tsum_descFactorial_pow_sub`,
  `hasSum_pow_of_abs_lt_one`, `hasSum_succ_mul_pow`, `hasSum_succ_sq_mul_pow`,
  `hasSum_succ_mul_nat_mul_pow_sub_one`, `hasSum_succ_sq_mul_nat_mul_pow_sub_one`,
  `hasSum_succ_cube_mul_pow`.

## Source correspondence

* Sections II–IV and Appendices A–E of `arXiv:2107.01833v2`: system parameters $\delta$, $\eta$,
  $\delta_1$, $\delta_3$, valid age-state spaces, microscopic slot outcomes, and finite geometric
  and arithmetico-geometric sum identities.
* Section V and Appendix F of `arXiv:2107.01833v2`: falling-factorial power series and discrete Age
  of Information expectation, second moment, and variance.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### System Parameters and Algebraic Identities -/

/-- The composite non-refresh probability $\delta = 1 - p (P_1 + P_2 - P_1 P_2)$ that neither the
direct link nor the source-to-relay link receives a fresh status packet in a slot. -/
def delta (p P₁ P₂ : ℝ) : ℝ := 1 - p * (P₁ + P₂ - P₁ * P₂)

/-- Definitional unfolding of `delta`. -/
lemma delta_def (p P₁ P₂ : ℝ) : delta p P₁ P₂ = 1 - p * (P₁ + P₂ - P₁ * P₂) := by rfl

/-- Equivalent decomposition $\delta = (1 - p) + p (1 - P_1) (1 - P_2)$ separating no-generation
slots from simultaneous direct-link and source-to-relay transmission failures. -/
lemma delta_eq (p P₁ P₂ : ℝ) : delta p P₁ P₂ = (1 - p) + p * (1 - P₁) * (1 - P₂) := by
  unfold delta; ring

/-- The probability $\eta = p (1 - P_1) P_2$ that a newly generated packet fails on the direct
source-to-destination link but succeeds on the source-to-relay link. -/
def eta (p P₁ P₂ : ℝ) : ℝ := p * (1 - P₁) * P₂

/-- Definitional unfolding of `eta`. -/
lemma eta_def (p P₁ P₂ : ℝ) : eta p P₁ P₂ = p * (1 - P₁) * P₂ := by rfl

/-- The joint probability $\delta_1 = (1 - P_3) \delta$ that neither the source nor the relay
delivers an update when the relay-to-destination link also fails. -/
def delta₁ (p P₁ P₂ P₃ : ℝ) : ℝ := (1 - P₃) * delta p P₁ P₂

/-- Definitional unfolding of `delta₁`. -/
lemma delta₁_def (p P₁ P₂ P₃ : ℝ) : delta₁ p P₁ P₂ P₃ = (1 - P₃) * delta p P₁ P₂ := by rfl

/-- Expanded form $\delta_1 = (1 - p)(1 - P_3) + p(1 - P_1)(1 - P_2)(1 - P_3)$. -/
lemma delta₁_eq (p P₁ P₂ P₃ : ℝ) :
    delta₁ p P₁ P₂ P₃ = (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃) := by
  unfold delta₁ delta; ring

/-- The joint probability $\delta_3 = P_3 \delta$ that the relay-to-destination link succeeds while
no fresh packet arrives from the source at either the destination or the relay. -/
def delta₃ (p P₁ P₂ P₃ : ℝ) : ℝ := P₃ * delta p P₁ P₂

/-- Definitional unfolding of `delta₃`. -/
lemma delta₃_def (p P₁ P₂ P₃ : ℝ) : delta₃ p P₁ P₂ P₃ = P₃ * delta p P₁ P₂ := by rfl

/-- Expanded form $\delta_3 = (1 - p) P_3 + p (1 - P_1) (1 - P_2) P_3$. -/
lemma delta₃_eq (p P₁ P₂ P₃ : ℝ) :
    delta₃ p P₁ P₂ P₃ = (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃ := by
  unfold delta₃ delta; ring

/-- The denominator $(1 - \delta)[1 - \delta(1 - P_3)]^2 - \delta \eta P_3 (1 - \delta)(1 - P_3)$
appearing in the empty-relay marginal $S$ of the size-1 buffer model. -/
def denomSBP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  (1 - delta p P₁ P₂) * (1 - delta₁ p P₁ P₂ P₃) ^ 2 -
    delta p P₁ P₂ * eta p P₁ P₂ * P₃ * (1 - delta p P₁ P₂) * (1 - P₃)

/-- Definitional unfolding of `denomSBP`. -/
lemma denomSBP_def (p P₁ P₂ P₃ : ℝ) :
    denomSBP p P₁ P₂ P₃ =
      (1 - delta p P₁ P₂) * (1 - delta₁ p P₁ P₂ P₃) ^ 2 -
        delta p P₁ P₂ * eta p P₁ P₂ * P₃ * (1 - delta p P₁ P₂) * (1 - P₃) := by rfl

/-- The sum $\delta + \eta$ equals the direct-link non-update probability $1 - p P_1$. -/
lemma delta_add_eta (p P₁ P₂ : ℝ) : delta p P₁ P₂ + eta p P₁ P₂ = 1 - p * P₁ := by
  unfold delta eta; ring

/-- The complement $1 - \delta$ decomposes as $p P_1 + \eta$. -/
lemma one_sub_delta (p P₁ P₂ : ℝ) : 1 - delta p P₁ P₂ = p * P₁ + eta p P₁ P₂ := by
  unfold delta eta; ring

/-- The difference $(1 - p P_1) - \delta$ equals $\eta$. -/
lemma one_sub_p_mul_sub_delta (p P₁ P₂ : ℝ) : 1 - p * P₁ - delta p P₁ P₂ = eta p P₁ P₂ := by
  unfold delta eta; ring

/-- Algebraic identity $\delta - (1 - p P_1)(1 - P_3) = (1 - p P_1) P_3 - \eta$. -/
lemma delta_sub_one_sub_mul (p P₁ P₂ P₃ : ℝ) :
    delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) = (1 - p * P₁) * P₃ - eta p P₁ P₂ := by
  unfold delta eta; ring

/-- Algebraic identity $\delta_1 + \eta (1 - P_3) = (1 - p P_1)(1 - P_3)$. -/
lemma delta₁_add_eta_mul (p P₁ P₂ P₃ : ℝ) :
    delta₁ p P₁ P₂ P₃ + eta p P₁ P₂ * (1 - P₃) = (1 - p * P₁) * (1 - P₃) := by
  unfold delta₁ delta eta; ring

/-- Total probability partition $\delta + \eta + p P_1 = 1$ for the three-way outcome at the
source-to-destination and source-to-relay links. -/
lemma delta_add_eta_add_mul (p P₁ P₂ : ℝ) : delta p P₁ P₂ + eta p P₁ P₂ + p * P₁ = 1 := by
  unfold delta eta; ring

/-- Total probability partition $\delta_1 + \delta_3 + \eta(1 - P_3) + \eta P_3 + p P_1 = 1$
incorporating the relay-to-destination outcome. -/
lemma delta₁_add_delta₃_add_eta_add_mul (p P₁ P₂ P₃ : ℝ) :
    delta₁ p P₁ P₂ P₃ + delta₃ p P₁ P₂ P₃ + eta p P₁ P₂ * (1 - P₃) +
      eta p P₁ P₂ * P₃ + p * P₁ = 1 := by
  unfold delta₁ delta₃ delta eta; ring

/-! ### Positivity and Unit-Interval Bounds -/

/-- Under $0 < p < 1$, $P_1 < 1$, and $P_2 < 1$, the parameter $\delta$ is strictly positive. -/
lemma delta_pos {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1) (hP₂₁ : P₂ < 1) :
    0 < delta p P₁ P₂ := by
  rw [delta_eq]
  exact add_pos (sub_pos.mpr hp₁) (mul_pos (mul_pos hp₀ (sub_pos.mpr hP₁₁)) (sub_pos.mpr hP₂₁))

/-- Under $0 < p$, $0 < P_1 < 1$, and $0 < P_2$, the complement $1 - \delta$ is strictly
positive. -/
lemma one_sub_delta_pos {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) : 0 < 1 - delta p P₁ P₂ := by
  rw [one_sub_delta, eta_def]
  exact add_pos (mul_pos hp₀ hP₁₀) (mul_pos (mul_pos hp₀ (sub_pos.mpr hP₁₁)) hP₂₀)

/-- Under $0 < p$, $0 < P_1 < 1$, and $0 < P_2$, the parameter $\delta$ is strictly less than
$1$. -/
lemma delta_lt_one {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) :
    delta p P₁ P₂ < 1 :=
  sub_pos.mp (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀)

/-- Under $0 < p < 1$, $0 < P_1 < 1$, and $0 < P_2 < 1$, $|\delta| < 1$. -/
lemma abs_delta_lt_one {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) : |delta p P₁ P₂| < 1 := by
  rw [abs_of_pos (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)]
  exact delta_lt_one hp₀ hP₁₀ hP₁₁ hP₂₀

/-- Under $0 < p$, $P_1 < 1$, and $0 < P_2$, the parameter $\eta$ is strictly positive. -/
lemma eta_pos {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) :
    0 < eta p P₁ P₂ := by
  rw [eta_def]
  exact mul_pos (mul_pos hp₀ (sub_pos.mpr hP₁₁)) hP₂₀

/-- Under $0 < p < 1$, $0 < P_1 < 1$, and $P_2 < 1$, the parameter $\eta$ is strictly less than
$1$. -/
lemma eta_lt_one {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₁ : P₂ < 1) : eta p P₁ P₂ < 1 := by
  have h : 1 - eta p P₁ P₂ = delta p P₁ P₂ + p * P₁ := by
    unfold delta eta; ring
  have hpos : 0 < 1 - eta p P₁ P₂ := by
    rw [h]
    exact add_pos (delta_pos hp₀ hp₁ hP₁₁ hP₂₁) (mul_pos hp₀ hP₁₀)
  exact sub_pos.mp hpos

/-- Under $0 < p < 1$ and $P_1 < 1$, the direct-link non-update factor $1 - p P_1$ is strictly
positive. -/
lemma one_sub_p_mul_pos {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1) :
    0 < 1 - p * P₁ := by
  have h : 1 - p * P₁ = (1 - p) + p * (1 - P₁) := by ring
  rw [h]
  exact add_pos (sub_pos.mpr hp₁) (mul_pos hp₀ (sub_pos.mpr hP₁₁))

/-- Under $0 < p$ and $0 < P_1$, the direct-link non-update factor $1 - p P_1$ is strictly less
than $1$. -/
lemma one_sub_p_mul_lt_one {p P₁ : ℝ} (hp₀ : 0 < p) (hP₁₀ : 0 < P₁) :
    1 - p * P₁ < 1 :=
  sub_lt_self 1 (mul_pos hp₀ hP₁₀)

/-- Under $0 < p < 1$ and $0 < P_1 < 1$, $|1 - p P_1| < 1$. -/
lemma abs_one_sub_p_mul_lt_one {p P₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) : |1 - p * P₁| < 1 := by
  rw [abs_of_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁)]
  exact one_sub_p_mul_lt_one hp₀ hP₁₀

/-- Under $0 < p < 1$, $P_1 < 1$, $P_2 < 1$, and $P_3 < 1$, the parameter $\delta_1$ is strictly
positive. -/
lemma delta₁_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1) (hP₂₁ : P₂ < 1)
    (hP₃₁ : P₃ < 1) : 0 < delta₁ p P₁ P₂ P₃ := by
  rw [delta₁_def]
  exact mul_pos (sub_pos.mpr hP₃₁) (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)

/-- Under $0 < p$, $0 < P_1 < 1$, $0 < P_2$, and $0 < P_3 < 1$, the complement $1 - \delta_1$ is
strictly positive. -/
lemma one_sub_delta₁_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : 0 < 1 - delta₁ p P₁ P₂ P₃ := by
  have h : 1 - delta₁ p P₁ P₂ P₃ = P₃ + (1 - P₃) * (1 - delta p P₁ P₂) := by
    unfold delta₁; ring
  rw [h]
  exact add_pos hP₃₀ (mul_pos (sub_pos.mpr hP₃₁) (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀))

/-- Under $0 < p$, $0 < P_1 < 1$, $0 < P_2$, and $0 < P_3 < 1$, $\delta_1 < 1$. -/
lemma delta₁_lt_one {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : delta₁ p P₁ P₂ P₃ < 1 :=
  sub_pos.mp (one_sub_delta₁_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁)

/-- Under $0 < p < 1$, $0 < P_1 < 1$, $0 < P_2 < 1$, and $0 < P_3 < 1$, $|\delta_1| < 1$. -/
lemma abs_delta₁_lt_one {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    |delta₁ p P₁ P₂ P₃| < 1 := by
  rw [abs_of_pos (delta₁_pos hp₀ hp₁ hP₁₁ hP₂₁ hP₃₁)]
  exact delta₁_lt_one hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁

/-- Under $0 < p < 1$, $P_1 < 1$, $P_2 < 1$, and $0 < P_3$, $\delta_3 > 0$. -/
lemma delta₃_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) : 0 < delta₃ p P₁ P₂ P₃ := by
  rw [delta₃_def]
  exact mul_pos hP₃₀ (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)

/-- Under $0 < p < 1$, $P_1 < 1$, and $P_3 < 1$, $(1 - p P_1)(1 - P_3) > 0$. -/
lemma one_sub_p_mul_one_sub_pos {p P₁ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₃₁ : P₃ < 1) : 0 < (1 - p * P₁) * (1 - P₃) :=
  mul_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) (sub_pos.mpr hP₃₁)

/-- Under $0 < p$, $0 < P_1$, and $0 < P_3 < 1$, $1 - (1 - p P_1)(1 - P_3) > 0$. -/
lemma one_sub_one_sub_p_mul_one_sub_pos {p P₁ P₃ : ℝ} (hp₀ : 0 < p) (hP₁₀ : 0 < P₁)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : 0 < 1 - (1 - p * P₁) * (1 - P₃) := by
  have h : 1 - (1 - p * P₁) * (1 - P₃) = P₃ + (1 - P₃) * (p * P₁) := by ring
  rw [h]
  exact add_pos hP₃₀ (mul_pos (sub_pos.mpr hP₃₁) (mul_pos hp₀ hP₁₀))

/-- Under $0 < p$, $0 < P_1$, and $0 < P_3 < 1$, $(1 - p P_1)(1 - P_3) < 1$. -/
lemma one_sub_p_mul_one_sub_lt_one {p P₁ P₃ : ℝ} (hp₀ : 0 < p) (hP₁₀ : 0 < P₁) (hP₃₀ : 0 < P₃)
    (hP₃₁ : P₃ < 1) : (1 - p * P₁) * (1 - P₃) < 1 :=
  sub_pos.mp (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁)

/-- Under $0 < p < 1$, $0 < P_1 < 1$, and $0 < P_3 < 1$, $|(1 - p P_1)(1 - P_3)| < 1$. -/
lemma abs_one_sub_p_mul_one_sub_lt_one {p P₁ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : |(1 - p * P₁) * (1 - P₃)| < 1 := by
  rw [abs_of_pos (one_sub_p_mul_one_sub_pos hp₀ hp₁ hP₁₁ hP₃₁)]
  exact one_sub_p_mul_one_sub_lt_one hp₀ hP₁₀ hP₃₀ hP₃₁

/-- Under $0 < p < 1$, $P_1 < 1$, and $P_2 < 1$, $\delta / (1 - p P_1) > 0$. -/
lemma delta_div_one_sub_p_mul_pos {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₁ : P₂ < 1) : 0 < delta p P₁ P₂ / (1 - p * P₁) :=
  div_pos (delta_pos hp₀ hp₁ hP₁₁ hP₂₁) (one_sub_p_mul_pos hp₀ hp₁ hP₁₁)

/-- Under $0 < p < 1$, $P_1 < 1$, and $0 < P_2$, $\delta / (1 - p P_1) < 1$. -/
lemma delta_div_one_sub_p_mul_lt_one {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) : delta p P₁ P₂ / (1 - p * P₁) < 1 := by
  rw [div_lt_one (one_sub_p_mul_pos hp₀ hp₁ hP₁₁), ← sub_pos, one_sub_p_mul_sub_delta]
  exact eta_pos hp₀ hP₁₁ hP₂₀

/-- For every $(p, P_1, P_2, P_3) \in (0, 1)^4$, the denominator `denomSBP p P₁ P₂ P₃` is strictly
positive (with no non-resonance assumption required). -/
lemma denomSBP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) :
    0 < denomSBP p P₁ P₂ P₃ := by
  have h1δ : 0 < 1 - delta p P₁ P₂ := one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀
  have hδ : 0 < delta p P₁ P₂ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have hη : 0 < eta p P₁ P₂ := eta_pos hp₀ hP₁₁ hP₂₀
  have hpP₁ : 0 < p * P₁ := mul_pos hp₀ hP₁₀
  have hfac : denomSBP p P₁ P₂ P₃ =
      (1 - delta p P₁ P₂) *
        ((P₃ * delta p P₁ P₂ - eta p P₁ P₂) ^ 2 +
          3 * (delta p P₁ P₂ * eta p P₁ P₂ * P₃) +
          delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 +
          (p * P₁) ^ 2 +
          2 * (p * P₁) * (P₃ * delta p P₁ P₂ + eta p P₁ P₂)) := by
    unfold denomSBP delta₁ delta eta; ring
  rw [hfac]
  positivity

/-! ### Microscopic Channel Outcomes and Canonical Markov State Spaces -/

/-- The joint probability of a microscopic slot outcome `(A, T_sd, T_sR, T_Rd)` of independent
Bernoulli packet-generation and channel-transmission indicators with parameters
`(p, P₁, P₂, P₃)`. -/
def channelOutcomeProb (p P₁ P₂ P₃ : ℝ) (A T_sd T_sR T_Rd : Bool) : ℝ :=
  (if A then p else 1 - p) * (if T_sd then P₁ else 1 - P₁) *
    (if T_sR then P₂ else 1 - P₂) * (if T_Rd then P₃ else 1 - P₃)

/-- Definitional unfolding of `channelOutcomeProb`. -/
lemma channelOutcomeProb_def (p P₁ P₂ P₃ : ℝ) (A T_sd T_sR T_Rd : Bool) :
    channelOutcomeProb p P₁ P₂ P₃ A T_sd T_sR T_Rd =
      (if A then p else 1 - p) * (if T_sd then P₁ else 1 - P₁) *
        (if T_sR then P₂ else 1 - P₂) * (if T_Rd then P₃ else 1 - P₃) := by rfl

/-- Bundled 4-tuple version of `channelOutcomeProb` on `Bool × Bool × Bool × Bool` for direct use
with `ProbabilityTheory.innovationKernel`. -/
def channelOutcomeWeight (p P₁ P₂ P₃ : ℝ) (x : Bool × Bool × Bool × Bool) : ℝ :=
  channelOutcomeProb p P₁ P₂ P₃ x.1 x.2.1 x.2.2.1 x.2.2.2

/-- Definitional unfolding of `channelOutcomeWeight`. -/
@[simp, grind =]
lemma channelOutcomeWeight_apply (p P₁ P₂ P₃ : ℝ) (x : Bool × Bool × Bool × Bool) :
    channelOutcomeWeight p P₁ P₂ P₃ x =
      channelOutcomeProb p P₁ P₂ P₃ x.1 x.2.1 x.2.2.1 x.2.2.2 := by rfl

/-- The microscopic channel outcome probabilities sum to $1$ over all $2^4 = 16$ Boolean
outcomes. -/
theorem sum_channelOutcomeProb (p P₁ P₂ P₃ : ℝ) :
    (∑ x : Bool × Bool × Bool × Bool, channelOutcomeProb p P₁ P₂ P₃ x.1 x.2.1 x.2.2.1 x.2.2.2) =
      1 := by
  unfold channelOutcomeProb
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Nonnegativity and normalization of `channelOutcomeWeight` on $[0, 1]^4$, discharging the weight
hypothesis of `ProbabilityTheory.innovationPMF` and `ProbabilityTheory.innovationKernel`. -/
lemma channelOutcomeWeightsValid {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) :
    (∀ x, 0 ≤ channelOutcomeWeight p P₁ P₂ P₃ x) ∧
      (∑ x, channelOutcomeWeight p P₁ P₂ P₃ x) = 1 := by
  refine ⟨fun ⟨A, T₁, T₂, T₃⟩ ↦ ?_, sum_channelOutcomeProb p P₁ P₂ P₃⟩
  rw [channelOutcomeWeight_apply, channelOutcomeProb_def]
  have hA : 0 ≤ if A then p else 1 - p := by cases A <;> simp <;> linarith
  have h1 : 0 ≤ if T₁ then P₁ else 1 - P₁ := by cases T₁ <;> simp <;> linarith
  have h2 : 0 ≤ if T₂ then P₂ else 1 - P₂ := by cases T₂ <;> simp <;> linarith
  have h3 : 0 ≤ if T₃ then P₃ else 1 - P₃ := by cases T₃ <;> simp <;> linarith
  positivity

/-- Validity predicate $n \ge 1$ for the one-dimensional destination AoI state space of the
non-relay status updating system. -/
def IsValidState1D (n : ℕ) : Prop := 1 ≤ n

/-- Characterization of `IsValidState1D`. -/
@[simp, grind =]
lemma isValidState1D_iff (n : ℕ) : IsValidState1D n ↔ 1 ≤ n := Iff.rfl

/-- Computable decidability of `IsValidState1D`. -/
instance instDecidableIsValidState1D : DecidablePred IsValidState1D :=
  fun n ↦ decidable_of_iff (1 ≤ n) (isValidState1D_iff n).symm

/-- Canonical countable state space $\{n \in \mathbb{N} : 1 \le n\}$ for the one-dimensional
non-relay AoI Markov chain. -/
abbrev State1D : Type := {n : ℕ // IsValidState1D n}

/-- Validity predicate for the two-dimensional age state space $S_1 = \{(n, m) \in \mathbb{N}^2 :
m < n\}$, where $n \ge 1$ is the destination AoI and $m < n$ is the relay AoI ($m = 0$ denoting an
empty relay). -/
def IsValidState2D (s : ℕ × ℕ) : Prop := s.2 < s.1

/-- Characterization of `IsValidState2D`. -/
@[simp, grind =]
lemma isValidState2D_iff (s : ℕ × ℕ) : IsValidState2D s ↔ s.2 < s.1 := Iff.rfl

/-- Computable decidability of `IsValidState2D`. -/
instance instDecidableIsValidState2D : DecidablePred IsValidState2D :=
  fun s ↦ decidable_of_iff (s.2 < s.1) (isValidState2D_iff s).symm

/-- Canonical countable state space $S_1 = \{(n, m) \in \mathbb{N}^2 : m < n\}$ for the bufferless
relay AoI Markov chains $AoI_{NB}^P$ and $AoI_{NB}^{NP}$. -/
abbrev State2D : Type := {s : ℕ × ℕ // IsValidState2D s}

/-- Validity predicate for the three-dimensional age state space
$S_2 = \{(n, m, l) \in \mathbb{N}^3 : 1 \le n \land m < n \land (l < m \lor (m = 0 \land l = 0))\}$
for the size-1 buffer relay AoI Markov chain $AoI_B^P$. -/
def IsValidState3D (s : ℕ × ℕ × ℕ) : Prop :=
  1 ≤ s.1 ∧ s.2.1 < s.1 ∧ (s.2.2 < s.2.1 ∨ (s.2.1 = 0 ∧ s.2.2 = 0))

/-- Characterization of `IsValidState3D`. -/
@[simp, grind =]
lemma isValidState3D_iff (s : ℕ × ℕ × ℕ) :
    IsValidState3D s ↔ 1 ≤ s.1 ∧ s.2.1 < s.1 ∧ (s.2.2 < s.2.1 ∨ (s.2.1 = 0 ∧ s.2.2 = 0)) :=
  Iff.rfl

/-- Computable decidability of `IsValidState3D`. -/
instance instDecidableIsValidState3D : DecidablePred IsValidState3D :=
  fun s ↦ decidable_of_iff _ (isValidState3D_iff s).symm

/-- Canonical countable state space $S_2$ for the three-dimensional AoI Markov chain $AoI_B^P$. -/
abbrev State3D : Type := {s : ℕ × ℕ × ℕ // IsValidState3D s}

/-! ### Canonical `PMF`, `Kernel.Invariant`, `markovChainLaw`, Expectation, and Variance Bridges -/

/-- Canonical `PMF S` constructed from nonnegative real weights summing to $1$. -/
noncomputable def pmfOfWeights {S : Type*} (π : S → ℝ) (hnonneg : ∀ s, 0 ≤ π s)
    (hsum : HasSum π 1) : PMF S :=
  ⟨fun s ↦ ENNReal.ofReal (π s),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq,
        ENNReal.ofReal_one])⟩

/-- Underlying function of `pmfOfWeights`. -/
lemma pmfOfWeights_def {S : Type*} (π : S → ℝ) (hnonneg : ∀ s, 0 ≤ π s) (hsum : HasSum π 1) :
    (pmfOfWeights π hnonneg hsum : S → ℝ≥0∞) = fun s ↦ ENNReal.ofReal (π s) := by rfl

/-- Pointwise evaluation of `pmfOfWeights`. -/
@[simp, grind =]
lemma pmfOfWeights_apply {S : Type*} (π : S → ℝ) (hnonneg : ∀ s, 0 ≤ π s) (hsum : HasSum π 1)
    (s : S) :
    pmfOfWeights π hnonneg hsum s = ENNReal.ofReal (π s) := by rfl

/-- Real singleton mass of `(pmfOfWeights π hnonneg hsum).toMeasure`. -/
@[simp, grind =]
lemma toMeasure_pmfOfWeights_real_singleton {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : S → ℝ) (hnonneg : ∀ s, 0 ≤ π s) (hsum : HasSum π 1)
    (s : S) :
    (pmfOfWeights π hnonneg hsum).toMeasure.real {s} = π s := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s),
    pmfOfWeights_apply, ENNReal.toReal_ofReal (hnonneg s)]

private lemma innovationTransition_le_one {S A : Type*} [Fintype A] {Φ : S → A → S} {w : A → ℝ}
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) (s t : S) :
    innovationTransition Φ w s t ≤ 1 := by
  have htsum := hasSum_innovationTransition Φ w s
  rw [hw.2] at htsum
  exact le_hasSum htsum t fun t' _ ↦ innovationTransition_nonneg hw.1 s t'

section ProbabilityBridges

variable {S A : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype A]

/-- A finite measure `ν` on a countable state space `S` is invariant under `innovationKernel Φ w hw`
if and only if its real singleton weights satisfy the global Markov balance equations. -/
theorem invariant_innovationKernel_iff_tsum (Φ : S → A → S) {w : A → ℝ}
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) (ν : Measure S) [IsFiniteMeasure ν] :
    (innovationKernel Φ w hw).Invariant ν ↔
      ∀ t : S, (∑' s : S, ν.real {s} * innovationTransition Φ w s t) = ν.real {t} := by
  rw [Kernel.invariant_iff_singleton]
  have hsum_ν : Summable (fun s : S ↦ ν.real {s}) := by
    have h_tsum : (∑' s : S, ν {s}) = ν Set.univ := by
      simpa using Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ
    have hlt : (∑' s : S, ν {s}) ≠ ⊤ := by rw [h_tsum]; exact measure_ne_top ν Set.univ
    exact ENNReal.summable_toReal hlt
  refine forall_congr' fun t ↦ ?_
  have hnonneg_term : ∀ s : S, 0 ≤ ν.real {s} * innovationTransition Φ w s t :=
    fun s ↦ mul_nonneg measureReal_nonneg (innovationTransition_nonneg hw.1 s t)
  have hsum_term : Summable (fun s : S ↦ ν.real {s} * innovationTransition Φ w s t) :=
    Summable.of_nonneg_of_le hnonneg_term
      (fun s ↦ mul_le_of_le_one_right measureReal_nonneg (innovationTransition_le_one hw s t))
      hsum_ν
  have hlhs : (∑' s : S, ν {s} * innovationKernel Φ w hw s {t}) =
      ENNReal.ofReal (∑' s : S, ν.real {s} * innovationTransition Φ w s t) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg_term hsum_term]
    refine tsum_congr fun s ↦ ?_
    rw [innovationKernel_apply_singleton, ENNReal.ofReal_mul measureReal_nonneg,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν {s})]
  have hrhs : ν {t} = ENNReal.ofReal (ν.real {t}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν {t})]
  rw [hlhs, hrhs]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg ENNReal.ofReal h⟩
  have h' := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hnonneg_term),
    ENNReal.toReal_ofReal measureReal_nonneg] at h'

/-- Specialization of `invariant_innovationKernel_iff_tsum` to `(pmfOfWeights π hnonneg hsum)`. -/
theorem invariant_innovationKernel_pmfOfWeights_iff (Φ : S → A → S) {w : A → ℝ}
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) {π : S → ℝ} (hnonneg : ∀ s, 0 ≤ π s)
    (hsum : HasSum π 1) :
    (innovationKernel Φ w hw).Invariant (pmfOfWeights π hnonneg hsum).toMeasure ↔
      ∀ t : S, (∑' s : S, π s * innovationTransition Φ w s t) = π t := by
  rw [invariant_innovationKernel_iff_tsum Φ hw]
  simp_rw [toMeasure_pmfOfWeights_real_singleton]

/-- Uniqueness transfer: if `π` is the unique normalized real solution of the global Markov balance
equations for `innovationTransition Φ w`, then `(pmfOfWeights π hnonneg hsum).toMeasure` is the
unique `innovationKernel Φ w hw`-invariant probability measure on `S`. -/
theorem eq_toMeasure_pmfOfWeights_of_invariant (Φ : S → A → S) {w : A → ℝ}
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) {π : S → ℝ} (hnonneg : ∀ s, 0 ≤ π s)
    (hsum : HasSum π 1)
    (huniq : ∀ f : S → ℝ, (∀ s, 0 ≤ f s) → HasSum f 1 →
      (∀ t : S, (∑' s : S, f s * innovationTransition Φ w s t) = f t) → f = π)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hinv : (innovationKernel Φ w hw).Invariant ν) :
    ν = (pmfOfWeights π hnonneg hsum).toMeasure := by
  have hbal := (invariant_innovationKernel_iff_tsum Φ hw ν).mp hinv
  have hsum_ν : HasSum (fun s : S ↦ ν.real {s}) 1 := by
    have h_tsum : (∑' s : S, ν {s}) = ν Set.univ := by
      simpa using Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ
    have hlt : (∑' s : S, ν {s}) ≠ ⊤ := by rw [h_tsum]; exact measure_ne_top ν Set.univ
    have hs : Summable (fun s : S ↦ ν.real {s}) := ENNReal.summable_toReal hlt
    have hint := integral_countable (μ := ν) (integrable_const (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
    exact hint ▸ hs.hasSum
  have heq : (fun s : S ↦ ν.real {s}) = π :=
    huniq (fun s : S ↦ ν.real {s}) (fun _ ↦ measureReal_nonneg) hsum_ν hbal
  refine Measure.ext_iff_singleton.mpr fun s ↦ ?_
  have hs := congrFun heq s
  rw [← toMeasure_pmfOfWeights_real_singleton π hnonneg hsum s] at hs
  have h1 : ν {s} = ENNReal.ofReal (ν.real {s}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν {s})]
  have h2 : (pmfOfWeights π hnonneg hsum).toMeasure {s} =
      ENNReal.ofReal ((pmfOfWeights π hnonneg hsum).toMeasure.real {s}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ {s})]
  rw [h1, h2, hs]

end ProbabilityBridges

/-! ### Discrete AoI Distributions, Mean, Second Moment, and Variance -/

/-- The discrete Age of Information mean functional $\mathbb{E}[\Delta] = \sum_{n=1}^{\infty} n \,
\mathrm{pmf}(n) = \sum_{m=0}^{\infty} (m + 1) \, \mathrm{pmf}(m + 1)$. -/
noncomputable def aoiMean (pmf : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * pmf (m + 1)

/-- Definitional unfolding of `aoiMean`. -/
lemma aoiMean_def (pmf : ℕ → ℝ) :
    aoiMean pmf = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * pmf (m + 1) := by rfl

/-- The discrete Age of Information second-moment functional $\mathbb{E}[\Delta^2] =
\sum_{n=1}^{\infty} n^2 \, \mathrm{pmf}(n) = \sum_{m=0}^{\infty} (m + 1)^2 \, \mathrm{pmf}(m + 1)$.
-/
noncomputable def aoiSecondMoment (pmf : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * pmf (m + 1)

/-- Definitional unfolding of `aoiSecondMoment`. -/
lemma aoiSecondMoment_def (pmf : ℕ → ℝ) :
    aoiSecondMoment pmf = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * pmf (m + 1) := by rfl

/-- The discrete Age of Information variance functional
$\mathrm{Var}[\Delta] = \mathbb{E}[\Delta^2] - (\mathbb{E}[\Delta])^2$. -/
noncomputable def aoiVariance (pmf : ℕ → ℝ) : ℝ :=
  aoiSecondMoment pmf - (aoiMean pmf) ^ 2

/-- Definitional unfolding of `aoiVariance`. -/
lemma aoiVariance_def (pmf : ℕ → ℝ) :
    aoiVariance pmf = aoiSecondMoment pmf - (aoiMean pmf) ^ 2 := by rfl

/-- Canonical `PMF ℕ` associated with an AoI probability mass function `pmf : ℕ → ℝ` supported on
$n \ge 1$. -/
noncomputable def aoiPMFOfSeries (pmf : ℕ → ℝ) (hzero : pmf 0 = 0)
    (hnonneg : ∀ n, 0 ≤ pmf n) (hsum : HasSum (fun m : ℕ ↦ pmf (m + 1)) 1) : PMF ℕ :=
  pmfOfWeights pmf hnonneg (by
    rw [← hasSum_nat_add_iff' 1]
    simpa [hzero] using hsum)

/-- Pointwise evaluation of `aoiPMFOfSeries`. -/
@[simp, grind =]
lemma aoiPMFOfSeries_apply (pmf : ℕ → ℝ) (hzero : pmf 0 = 0)
    (hnonneg : ∀ n, 0 ≤ pmf n) (hsum : HasSum (fun m : ℕ ↦ pmf (m + 1)) 1) (n : ℕ) :
    aoiPMFOfSeries pmf hzero hnonneg hsum n = ENNReal.ofReal (pmf n) := by rfl

/-- Real singleton mass of `(aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure`. -/
@[simp, grind =]
lemma toMeasure_aoiPMFOfSeries_real_singleton (pmf : ℕ → ℝ) (hzero : pmf 0 = 0)
    (hnonneg : ∀ n, 0 ≤ pmf n) (hsum : HasSum (fun m : ℕ ↦ pmf (m + 1)) 1) (n : ℕ) :
    (aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure.real {n} = pmf n :=
  toMeasure_pmfOfWeights_real_singleton pmf hnonneg _ n

/-- Equality between `(pmfOfWeights π hπ₀ hπ_sum).map age` (the canonical marginal `PMF ℕ` of a
stationary Markov state distribution) and `aoiPMFOfSeries pmf` whenever `pmf n` is the fiber sum of
`π` over `{s | age s = n}`. -/
theorem eq_map_pmfOfWeights_of_tsum_ite {S : Type*} (age : S → ℕ) {π : S → ℝ}
    (hπ₀ : ∀ s, 0 ≤ π s) (hπ_sum : HasSum π 1) {pmf : ℕ → ℝ} (hzero : pmf 0 = 0)
    (hnonneg : ∀ n, 0 ≤ pmf n) (hsum : HasSum (fun m : ℕ ↦ pmf (m + 1)) 1)
    (hfiber : ∀ n : ℕ, (∑' s : S, if age s = n then π s else 0) = pmf n) :
    (pmfOfWeights π hπ₀ hπ_sum).map age = aoiPMFOfSeries pmf hzero hnonneg hsum := by
  ext n
  rw [PMF.map_apply, aoiPMFOfSeries_apply, ← hfiber n]
  have hnonneg_ite : ∀ s : S, 0 ≤ (if age s = n then π s else 0) := fun s ↦ by
    split_ifs <;> [exact hπ₀ s; exact le_rfl]
  have hsum_ite : Summable (fun s : S ↦ if age s = n then π s else 0) :=
    Summable.of_nonneg_of_le hnonneg_ite
      (fun s ↦ by split_ifs <;> [exact le_rfl; exact hπ₀ s])
      hπ_sum.summable
  rw [ENNReal.ofReal_tsum_of_nonneg hnonneg_ite hsum_ite]
  refine tsum_congr fun s ↦ ?_
  by_cases h : n = age s
  · subst h; simp
  · have h' : age s ≠ n := Ne.symm h
    simp [h, h']

/-- Integrability of `fun n : ℕ ↦ (n : ℝ) ^ k` under `(aoiPMFOfSeries pmf ...).toMeasure` from
summability of the shifted moment series. -/
theorem integrable_pow_aoiPMFOfSeries {pmf : ℕ → ℝ} (hzero : pmf 0 = 0)
    (hnonneg : ∀ n, 0 ≤ pmf n) (hsum : HasSum (fun m : ℕ ↦ pmf (m + 1)) 1) (k : ℕ)
    (hmom : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ k * pmf (m + 1))) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ k)
      (aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure := by
  set μ := (aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure
  have hint_dirac : Integrable (fun n : ℕ ↦ (n : ℝ) ^ k)
      (Measure.sum fun n : ℕ ↦ μ {n} • Measure.dirac n) := by
    refine integrable_sum_dirac (fun n ↦ measure_ne_top μ {n}) ?_
    rw [← summable_nat_add_iff 1]
    refine hmom.congr fun m ↦ ?_
    rw [← measureReal_def, toMeasure_aoiPMFOfSeries_real_singleton,
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg (m + 1)) k), mul_comm]
  rwa [Measure.sum_smul_dirac μ] at hint_dirac

/-- Canonical Bochner integral characterization of the discrete AoI mean:
$\int n \, d\mu = \mathrm{aoiMean}(\mathrm{pmf})$. -/
theorem integral_aoiPMFOfSeries_eq_aoiMean {pmf : ℕ → ℝ} (hzero : pmf 0 = 0)
    (hnonneg : ∀ n, 0 ≤ pmf n) (hsum : HasSum (fun m : ℕ ↦ pmf (m + 1)) 1)
    (hmom : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * pmf (m + 1))) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure) =
      aoiMean pmf := by
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ))
      (aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure := by
    simpa only [pow_one] using integrable_pow_aoiPMFOfSeries hzero hnonneg hsum 1
      (by simpa only [pow_one] using hmom)
  rw [integral_countable hint]
  have hsum_term : Summable (fun n : ℕ ↦
      (aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure.real {n} • (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine hmom.congr fun m ↦ ?_
    rw [toMeasure_aoiPMFOfSeries_real_singleton, smul_eq_mul, mul_comm]
  rw [hsum_term.tsum_eq_zero_add]
  simp only [Nat.cast_zero, smul_zero, zero_add, aoiMean_def]
  refine tsum_congr fun m ↦ ?_
  rw [toMeasure_aoiPMFOfSeries_real_singleton, smul_eq_mul, mul_comm]

/-- Canonical Bochner integral characterization of the discrete AoI second moment:
$\int n^2 \, d\mu = \mathrm{aoiSecondMoment}(\mathrm{pmf})$. -/
theorem integral_sq_aoiPMFOfSeries_eq_aoiSecondMoment {pmf : ℕ → ℝ} (hzero : pmf 0 = 0)
    (hnonneg : ∀ n, 0 ≤ pmf n) (hsum : HasSum (fun m : ℕ ↦ pmf (m + 1)) 1)
    (hmom2 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * pmf (m + 1))) :
    (∫ n : ℕ, (n : ℝ) ^ 2 ∂(aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure) =
      aoiSecondMoment pmf := by
  have hint := integrable_pow_aoiPMFOfSeries hzero hnonneg hsum 2 hmom2
  rw [integral_countable hint]
  have hsum_term : Summable (fun n : ℕ ↦
      (aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure.real {n} • (n : ℝ) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    refine hmom2.congr fun m ↦ ?_
    rw [toMeasure_aoiPMFOfSeries_real_singleton, smul_eq_mul, mul_comm]
  rw [hsum_term.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_zero,
    zero_add, aoiSecondMoment_def]
  refine tsum_congr fun m ↦ ?_
  rw [toMeasure_aoiPMFOfSeries_real_singleton, smul_eq_mul, mul_comm]

/-- Canonical `ProbabilityTheory.variance` characterization of the discrete AoI variance:
$\mathrm{Var}[n; \mu] = \mathrm{aoiVariance}(\mathrm{pmf})$. -/
theorem variance_aoiPMFOfSeries_eq_aoiVariance {pmf : ℕ → ℝ} (hzero : pmf 0 = 0)
    (hnonneg : ∀ n, 0 ≤ pmf n) (hsum : HasSum (fun m : ℕ ↦ pmf (m + 1)) 1)
    (hmom2 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * pmf (m + 1))) :
    variance (fun n : ℕ ↦ (n : ℝ)) (aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure =
      aoiVariance pmf := by
  set μ := (aoiPMFOfSeries pmf hzero hnonneg hsum).toMeasure
  have hint2 := integrable_pow_aoiPMFOfSeries hzero hnonneg hsum 2 hmom2
  have hmem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr hint2
  have hmom1 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * pmf (m + 1)) :=
    Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (by positivity) (hnonneg (m + 1)))
      (fun m ↦ mul_le_mul_of_nonneg_right (by
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith) (hnonneg (m + 1)))
      hmom2
  rw [variance_eq_sub hmem, aoiVariance_def]
  change (∫ n : ℕ, (n : ℝ) ^ 2 ∂μ) - (∫ n : ℕ, (n : ℝ) ∂μ) ^ 2 = _
  rw [integral_sq_aoiPMFOfSeries_eq_aoiSecondMoment hzero hnonneg hsum hmom2,
    integral_aoiPMFOfSeries_eq_aoiMean hzero hnonneg hsum hmom1]

/-! ### Finite Geometric and Arithmetico-Geometric Sums -/

/-- Finite geometric sum $\sum_{m=1}^{n-1} r^{m-1} = \frac{1 - r^{n-1}}{1 - r}$ for $r \ne 1$ and
$n \ge 1$. -/
lemma sum_geom_Ico_one (r : ℝ) (hr : r ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, r ^ (m - 1)) = (1 - r ^ (n - 1)) / (1 - r) := by
  have hsub : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, Nat.add_sub_cancel]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.add_sub_cancel_left]
    rw [div_add' _ _ _ hsub]
    congr 1
    ring

/-- Homogeneous geometric convolution sum $\sum_{j=0}^{m-1} a^j b^{m-1-j} = \frac{a^m - b^m}{a - b}$
in the non-resonant case $a \ne b$. -/
lemma sum_pow_mul_pow_range (a b : ℝ) (hab : a ≠ b) (m : ℕ) :
    (∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j)) = (a ^ m - b ^ m) / (a - b) := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum : (∑ x ∈ Finset.range k, a ^ x * b ^ (k - x)) =
        b * (∑ x ∈ Finset.range k, a ^ x * b ^ (k - 1 - x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxk : x < k := Finset.mem_range.mp hx
      have h_exp : k - x = (k - 1 - x) + 1 := by omega
      rw [h_exp, pow_succ]
      ring
    rw [hsum, ih, mul_div_assoc', div_add' _ _ _ hsub]
    congr 1
    ring

/-- Resonant homogeneous convolution sum $\sum_{j=0}^{m-1} a^j a^{m-1-j} = m \, a^{m-1}$. -/
lemma sum_pow_mul_pow_range_eq (a : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, a ^ j * a ^ (m - 1 - j)) = (m : ℝ) * a ^ (m - 1) := by
  rcases m with _ | k
  · simp
  · have hcongr : (∑ j ∈ Finset.range (k + 1), a ^ j * a ^ (k + 1 - 1 - j)) =
        ∑ _j ∈ Finset.range (k + 1), a ^ k := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      rw [← pow_add]
      congr 1
      omega
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.add_sub_cancel]

/-- Arithmetico-geometric finite sum
$\sum_{m=1}^{n-1} m q^{m-1} = \frac{1 - q^{n-1} - (1 - q)(n - 1) q^{n-1}}{(1 - q)^2}$ for $q \ne 1$
and $n \ge 1$. -/
lemma sum_mul_geom_Ico_one (q : ℝ) (hq : q ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, (m : ℝ) * q ^ (m - 1)) =
      (1 - q ^ (n - 1) - (1 - q) * ((n - 1 : ℕ) : ℝ) * q ^ (n - 1)) / (1 - q) ^ 2 := by
  have hsub : (1 - q) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq.symm)
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, Nat.add_sub_cancel]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
    rw [div_add' _ _ _ hsub]
    congr 1
    ring

/-- Shifted arithmetico-geometric finite sum
$\sum_{m=2}^{n-1} (m - 1) q^{m-1} = \frac{q (1 - q^{n-2} - (1 - q)(n - 2) q^{n-2})}{(1 - q)^2}$
for $q \ne 1$ and $n \ge 2$. -/
lemma sum_sub_one_mul_geom_Ico_two (q : ℝ) (hq : q ≠ 1) {n : ℕ} (hn : 2 ≤ n) :
    (∑ m ∈ Finset.Ico 2 n, ((m - 1 : ℕ) : ℝ) * q ^ (m - 1)) =
      q * (1 - q ^ (n - 2) - (1 - q) * ((n - 2 : ℕ) : ℝ) * q ^ (n - 2)) / (1 - q) ^ 2 := by
  have hsub : (1 - q) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq.symm)
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 : 2 + d - 1 = d + 1 := by omega
    have h2 : 2 + d + 1 - 2 = d + 1 := by omega
    rw [h1, h2, Nat.add_sub_cancel_left]
    push_cast
    rw [div_add' _ _ _ hsub]
    congr 1
    ring

/-- Arithmetic progression sum $\sum_{m=1}^{n-1} m = \frac{n(n - 1)}{2}$ for $n \ge 1$. -/
lemma sum_nat_Ico_one {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, (m : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, Nat.add_sub_cancel]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
    ring

/-- Reversed arithmetic progression sum $\sum_{m=1}^{n-1} (n - m - 1) = \frac{(n - 1)(n - 2)}{2}$
for $n \ge 1$. -/
lemma sum_sub_Ico_one {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, ((n - m - 1 : ℕ) : ℝ)) =
      ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, Nat.add_sub_self_left, Nat.sub_self, Nat.cast_zero, add_zero]
    have hcongr : (∑ m ∈ Finset.Ico 1 k, ((k + 1 - m - 1 : ℕ) : ℝ)) =
        (∑ m ∈ Finset.Ico 1 k, (((k - m - 1 : ℕ) : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := (Finset.mem_Ico.mp hm).2
      have h_eq : k + 1 - m - 1 = (k - m - 1) + 1 := by omega
      rw [h_eq, Nat.cast_add, Nat.cast_one]
    rw [hcongr, Finset.sum_add_distrib, ih, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 : 1 + d + 1 - 1 = d + 1 := by omega
    have h2 : 1 + d + 1 - 2 = d := by omega
    have h3 : 1 + d - 1 = d := by omega
    rw [h1, h2, h3]
    rcases d with _ | d'
    · simp
    · have h4 : 1 + (d' + 1) - 2 = d' := by omega
      rw [h4]
      push_cast
      ring

/-! ### Infinite Power-Series Moments -/

/-- General falling-factorial power series identity
$\sum_{m=0}^{\infty} (m + 1)^{\underline{k}} x^{m + 1 - k} = \frac{k!}{(1 - x)^{k + 1}}$
for $0 \le x < 1$ and $k \ge 1$. -/
theorem hasSum_descFactorial_pow_sub {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦ ((m + 1).descFactorial k : ℝ) * x ^ (m + 1 - k))
      ((k.factorial : ℝ) / (1 - x) ^ (k + 1)) := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx₀]
    exact hx₁
  rw [← hasSum_nat_add_iff' (k - 1)]
  have hzero : (∑ i ∈ Finset.range (k - 1), ((i + 1).descFactorial k : ℝ) * x ^ (i + 1 - k)) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i + 1 < k := by
      have hi' : i < k - 1 := Finset.mem_range.mp hi
      omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hik]
  rw [hzero, sub_zero, div_eq_mul_one_div]
  have hchoose := (hasSum_choose_mul_geometric_of_norm_lt_one k hnorm).mul_left (k.factorial : ℝ)
  refine hchoose.congr_fun fun n ↦ ?_
  have hnk : n + (k - 1) + 1 = n + k := by omega
  rw [hnk, Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

/-- `tsum` version of `hasSum_descFactorial_pow_sub`:
$\sum_{m=0}^{\infty} (m + 1)^{\underline{k}} x^{m + 1 - k} = \frac{k!}{(1 - x)^{k + 1}}$
for $0 \le x < 1$ and $k \ge 1$. -/
theorem tsum_descFactorial_pow_sub {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' m : ℕ, ((m + 1).descFactorial k : ℝ) * x ^ (m + 1 - k)) =
      (k.factorial : ℝ) / (1 - x) ^ (k + 1) :=
  (hasSum_descFactorial_pow_sub hx₀ hx₁ hk).tsum_eq

/-- Geometric series $\sum_{m=0}^{\infty} x^m = \frac{1}{1 - x}$ for $|x| < 1$. -/
lemma hasSum_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ x ^ m) (1 / (1 - x)) := by
  rw [one_div]
  exact hasSum_geometric_of_abs_lt_one hx

/-- `tsum` version of `hasSum_pow_of_abs_lt_one`. -/
lemma tsum_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    (∑' m : ℕ, x ^ m) = 1 / (1 - x) :=
  (hasSum_pow_of_abs_lt_one hx).tsum_eq

/-- First-order power series $\sum_{m=0}^{\infty} (m + 1) x^m = \frac{1}{(1 - x)^2}$ for
$|x| < 1$. -/
lemma hasSum_succ_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * x ^ m) (1 / (1 - x) ^ 2) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  simpa only [Nat.choose_one_right] using hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm

/-- `tsum` version of `hasSum_succ_mul_pow`. -/
lemma tsum_succ_mul_pow {x : ℝ} (hx : |x| < 1) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * x ^ m) = 1 / (1 - x) ^ 2 :=
  (hasSum_succ_mul_pow hx).tsum_eq

private lemma descFactorial_two_add_two (n : ℕ) :
    (n + 2).descFactorial 2 = (n + 2) * (n + 1) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  have h1 : n + 2 - 1 = n + 1 := by omega
  rw [h1, mul_one, mul_comm]

private lemma descFactorial_three_add_three (n : ℕ) :
    (n + 3).descFactorial 3 = (n + 3) * (n + 2) * (n + 1) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero]
  have h1 : n + 3 - 1 = n + 2 := by omega
  have h2 : n + 3 - 2 = n + 1 := by omega
  rw [h1, h2, mul_one]
  ring

/-- Second-order falling-factorial power series
$\sum_{m=0}^{\infty} (m + 1) m x^{m - 1} = \frac{2}{(1 - x)^3}$ for $|x| < 1$. -/
lemma hasSum_succ_mul_nat_mul_pow_sub_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (m : ℝ) * x ^ (m - 1)) (2 / (1 - x) ^ 3) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  have h2 : (2 : ℝ) / (1 - x) ^ 3 = ((2 : ℕ).factorial : ℝ) * (1 / (1 - x) ^ (2 + 1)) := by
    norm_num; ring
  rw [h2]
  refine ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hnorm).mul_left
    ((2 : ℕ).factorial : ℝ)).congr_fun fun n ↦ ?_
  have hd : ((2 : ℕ).factorial : ℝ) * (((n + 2).choose 2 : ℝ) * x ^ n) =
      (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * x ^ n := by
    rw [← mul_assoc, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2,
      descFactorial_two_add_two, Nat.cast_mul]
  rw [hd, Nat.add_sub_cancel]

/-- `tsum` version of `hasSum_succ_mul_nat_mul_pow_sub_one`. -/
lemma tsum_succ_mul_nat_mul_pow_sub_one {x : ℝ} (hx : |x| < 1) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (m : ℝ) * x ^ (m - 1)) = 2 / (1 - x) ^ 3 :=
  (hasSum_succ_mul_nat_mul_pow_sub_one hx).tsum_eq

/-- Second-order power series $\sum_{m=0}^{\infty} (m + 1)^2 x^m = \frac{1 + x}{(1 - x)^3}$ for
$|x| < 1$. -/
lemma hasSum_succ_sq_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * x ^ m) ((1 + x) / (1 - x) ^ 3) := by
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hx).2)
  have hsum := (hasSum_succ_mul_pow hx).add
    ((hasSum_succ_mul_nat_mul_pow_sub_one hx).mul_left x)
  have hval : 1 / (1 - x) ^ 2 + x * (2 / (1 - x) ^ 3) = (1 + x) / (1 - x) ^ 3 := by
    field_simp
    ring
  rw [← hval]
  refine hsum.congr_fun fun m ↦ ?_
  rcases m with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ' x n, Nat.cast_add, Nat.cast_one]
    ring

/-- `tsum` version of `hasSum_succ_sq_mul_pow`. -/
lemma tsum_succ_sq_mul_pow {x : ℝ} (hx : |x| < 1) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * x ^ m) = (1 + x) / (1 - x) ^ 3 :=
  (hasSum_succ_sq_mul_pow hx).tsum_eq

/-- Mixed third-order power series
$\sum_{m=0}^{\infty} (m + 1)^2 m x^{m - 1} = \frac{4 + 2 x}{(1 - x)^4}$ for $|x| < 1$. -/
lemma hasSum_succ_sq_mul_nat_mul_pow_sub_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) * x ^ (m - 1))
      ((4 + 2 * x) / (1 - x) ^ 4) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hx).2)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  have h3 := (hasSum_choose_mul_geometric_of_norm_lt_one 3 hnorm).mul_left
    ((3 : ℕ).factorial : ℝ)
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hnorm).mul_left
    ((2 : ℕ).factorial : ℝ)
  have hval : ((3 : ℕ).factorial : ℝ) * (1 / (1 - x) ^ (3 + 1)) -
      ((2 : ℕ).factorial : ℝ) * (1 / (1 - x) ^ (2 + 1)) = (4 + 2 * x) / (1 - x) ^ 4 := by
    simp only [Nat.factorial, Nat.mul_one]
    push_cast
    field_simp
    ring
  rw [← hval]
  refine (h3.sub h2).congr_fun fun n ↦ ?_
  have hd3 : ((3 : ℕ).factorial : ℝ) * (((n + 3).choose 3 : ℝ) * x ^ n) =
      (((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * x ^ n := by
    rw [← mul_assoc, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3,
      descFactorial_three_add_three, Nat.cast_mul, Nat.cast_mul]
  have hd2 : ((2 : ℕ).factorial : ℝ) * (((n + 2).choose 2 : ℝ) * x ^ n) =
      (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * x ^ n := by
    rw [← mul_assoc, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2,
      descFactorial_two_add_two, Nat.cast_mul]
  rw [hd3, hd2, Nat.add_sub_cancel]
  push_cast
  ring

/-- `tsum` version of `hasSum_succ_sq_mul_nat_mul_pow_sub_one`. -/
lemma tsum_succ_sq_mul_nat_mul_pow_sub_one {x : ℝ} (hx : |x| < 1) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) * x ^ (m - 1)) =
      (4 + 2 * x) / (1 - x) ^ 4 :=
  (hasSum_succ_sq_mul_nat_mul_pow_sub_one hx).tsum_eq

/-- Third-order power series
$\sum_{m=0}^{\infty} (m + 1)^3 x^m = \frac{1 + 4 x + x^2}{(1 - x)^4}$ for $|x| < 1$. -/
lemma hasSum_succ_cube_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 3 * x ^ m)
      ((1 + 4 * x + x ^ 2) / (1 - x) ^ 4) := by
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hx).2)
  have hsum := (hasSum_succ_sq_mul_pow hx).add
    ((hasSum_succ_sq_mul_nat_mul_pow_sub_one hx).mul_left x)
  have hval : (1 + x) / (1 - x) ^ 3 + x * ((4 + 2 * x) / (1 - x) ^ 4) =
      (1 + 4 * x + x ^ 2) / (1 - x) ^ 4 := by
    field_simp
    ring
  rw [← hval]
  refine hsum.congr_fun fun m ↦ ?_
  rcases m with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ' x n, Nat.cast_add, Nat.cast_one]
    ring

/-- `tsum` version of `hasSum_succ_cube_mul_pow`. -/
lemma tsum_succ_cube_mul_pow {x : ℝ} (hx : |x| < 1) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 3 * x ^ m) = (1 + 4 * x + x ^ 2) / (1 - x) ^ 4 :=
  (hasSum_succ_cube_mul_pow hx).tsum_eq

end Papers.arxiv_2107_01833

end
